//! Helper of `scripts/cfg_expanded_gate.py`. Two subcommands, so CI builds one binary:
//!
//! `cfg-expanded items FILE`: parses a macro-expanded crate (`rustc -Zunpretty=expanded` output) with syn, which follows
//! rustc's grammar, and prints one JSON line per leaf item: `{"path": "...", "text": "..."}`. `text` is the item's
//! canonical token string (proc-macro2 spacing, so layout and comments do not matter) with every `#[doc]` attribute
//! removed: doc comments are not code, and after expansion a doc comment that a macro consumed has already become
//! whatever the macro produced. Leaves are functions (free ones, and each associated item of an `impl` on its own) and
//! every other item whole; a `mod` and an `impl` also get a header entry (attributes, visibility, generics, self type and
//! trait, without their items). A repeated path gets a `#2`, `#3`, ... suffix in file order. Exits 1 if the file does not
//! parse.
//!
//! `cfg-expanded lex`: reads NUL-separated Rust sources on stdin and tokenizes each with rustc's own lexer
//! (`ra-ap-rustc_lexer`, the `rustc_lexer` crate of rust-lang/rust). Writes one line per source: a JSON array whose first
//! element is the shebang length (0 if none; rustc skips it before tokenizing), followed by one `[start, end, kind, flag]`
//! per token, offsets in Unicode code points (what Python's `str` indexes), whitespace omitted, with
//!   kind = "comment"        line or block comment (doc comments included); flag = 1 if unterminated
//!          "lit"            string, byte string, C string, raw string or char/byte literal, from the first quote (or the
//!                           `r`/`br`/`cr` of a raw string) to the end of the closing quote, suffix excluded; flag = 1 if
//!                           unterminated
//!          "num"            integer or float literal
//!          "ident:<name>"   identifier (flag 0), raw identifier with `r#` stripped (flag 1), forced keyword (flag 2)
//!          "lifetime", "rawlifetime", "unknownprefix", "guardedstr", "invalid", "unknown", "frontmatter", "punct"
use quote::ToTokens;
use ra_ap_rustc_lexer::{FrontmatterAllowed, LiteralKind, TokenKind, strip_shebang, tokenize};
use std::io::{Read, Write};
use syn::visit_mut::VisitMut;

fn esc(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o
}

// ---------------------------------------------------------------------------------------------------------------------
// items

struct StripDoc;
impl VisitMut for StripDoc {
    fn visit_attributes_mut(&mut self, attrs: &mut Vec<syn::Attribute>) {
        attrs.retain(|a| !a.path().is_ident("doc"));
        for a in attrs.iter_mut() {
            self.visit_attribute_mut(a);
        }
    }
}

struct Out {
    seen: std::collections::HashMap<String, usize>,
    lines: Vec<String>,
}

impl Out {
    fn emit(&mut self, path: String, tokens: &dyn ToTokens) {
        let n = self.seen.entry(path.clone()).or_insert(0);
        *n += 1;
        let path = if *n > 1 { format!("{path}#{n}") } else { path };
        let text = tokens.to_token_stream().to_string();
        self.lines.push(format!("{{\"path\":\"{}\",\"text\":\"{}\"}}", esc(&path), esc(&text)));
    }
}

fn ts(t: &dyn ToTokens) -> String {
    t.to_token_stream().to_string()
}

fn walk(items: &[syn::Item], prefix: &str, out: &mut Out) {
    for item in items {
        match item {
            syn::Item::Mod(m) => {
                let p = format!("{prefix}mod {}", m.ident);
                let mut head = m.clone();
                head.content = None;
                out.emit(format!("{p} (header)"), &head);
                if let Some((_, inner)) = &m.content {
                    walk(inner, &format!("{p}::"), out);
                }
            }
            syn::Item::Impl(i) => {
                let tr = i
                    .trait_
                    .as_ref()
                    .map(|(b, p, _)| format!("{}{} for ", if b.is_some() { "!" } else { "" }, ts(p)));
                let p = format!("{prefix}impl{} {}{}", ts(&i.generics), tr.unwrap_or_default(), ts(&i.self_ty));
                let mut head = i.clone();
                head.items.clear();
                out.emit(format!("{p} (header)"), &head);
                for ii in &i.items {
                    let name = match ii {
                        syn::ImplItem::Fn(f) => format!("fn {}", f.sig.ident),
                        syn::ImplItem::Const(c) => format!("const {}", c.ident),
                        syn::ImplItem::Type(t) => format!("type {}", t.ident),
                        _ => "item".to_string(),
                    };
                    out.emit(format!("{p}::{name}"), ii);
                }
            }
            syn::Item::Fn(f) => out.emit(format!("{prefix}fn {}", f.sig.ident), f),
            syn::Item::Struct(s) => out.emit(format!("{prefix}struct {}", s.ident), s),
            syn::Item::Enum(e) => out.emit(format!("{prefix}enum {}", e.ident), e),
            syn::Item::Union(u) => out.emit(format!("{prefix}union {}", u.ident), u),
            syn::Item::Trait(t) => out.emit(format!("{prefix}trait {}", t.ident), t),
            syn::Item::Const(c) => out.emit(format!("{prefix}const {}", c.ident), c),
            syn::Item::Static(s) => out.emit(format!("{prefix}static {}", s.ident), s),
            syn::Item::Type(t) => out.emit(format!("{prefix}type {}", t.ident), t),
            syn::Item::Use(u) => out.emit(format!("{prefix}use {}", ts(&u.tree)), u),
            syn::Item::ExternCrate(e) => out.emit(format!("{prefix}extern crate {}", e.ident), e),
            syn::Item::Macro(m) => {
                let name = m.ident.as_ref().map(|i| i.to_string()).unwrap_or_else(|| ts(&m.mac.path));
                out.emit(format!("{prefix}macro {name}"), m)
            }
            other => out.emit(format!("{prefix}item"), other),
        }
    }
}

fn items(path: &str) -> i32 {
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("cfg-expanded items: cannot read {path}: {e}");
            return 1;
        }
    };
    let mut file = match syn::parse_file(&src) {
        Ok(f) => f,
        Err(e) => {
            let at = e.span().start();
            eprintln!("cfg-expanded items: {path}:{}:{}: {e}", at.line, at.column + 1);
            return 1;
        }
    };
    StripDoc.visit_file_mut(&mut file);
    let mut out = Out { seen: Default::default(), lines: Vec::new() };
    let attrs = &file.attrs;
    out.emit("crate attributes".to_string(), &quote::quote! { #(#attrs)* });
    walk(&file.items, "", &mut out);
    println!("{}", out.lines.join("\n"));
    0
}

// ---------------------------------------------------------------------------------------------------------------------
// lex

fn lex_one(src: &str) -> String {
    // byte offset -> code point offset
    let mut cp = vec![0usize; src.len() + 1];
    let mut n = 0;
    for (b, _) in src.char_indices() {
        cp[b] = n;
        n += 1;
    }
    cp[src.len()] = n;
    let fix = |b: usize| cp[b];
    let shebang = strip_shebang(src).unwrap_or(0);
    let mut out: Vec<String> = vec![format!("{}", fix(shebang))];
    let mut pos = shebang;
    for t in tokenize(&src[shebang..], FrontmatterAllowed::No) {
        let (a, b) = (pos, pos + t.len as usize);
        let text = &src[a..b];
        pos = b;
        let (kind, s, e, flag): (String, usize, usize, u8) = match t.kind {
            TokenKind::LineComment { .. } => ("comment".into(), a, b, 0),
            TokenKind::BlockComment { terminated, .. } => ("comment".into(), a, b, (!terminated) as u8),
            TokenKind::Whitespace => continue,
            TokenKind::Literal { kind, suffix_start } => {
                let e = a + suffix_start as usize;
                let (k, s, unterminated) = match kind {
                    LiteralKind::Int { .. } | LiteralKind::Float { .. } => ("num", a, false),
                    LiteralKind::Char { terminated }
                    | LiteralKind::Byte { terminated }
                    | LiteralKind::Str { terminated }
                    | LiteralKind::ByteStr { terminated }
                    | LiteralKind::CStr { terminated } => {
                        let q = text.find(['"', '\'']).unwrap_or(0);
                        ("lit", a + q, !terminated)
                    }
                    LiteralKind::RawStr { n_hashes }
                    | LiteralKind::RawByteStr { n_hashes }
                    | LiteralKind::RawCStr { n_hashes } => ("lit", a, n_hashes.is_none()),
                };
                (k.into(), s, e, unterminated as u8)
            }
            TokenKind::Ident => (format!("ident:{}", esc(text)), a, b, 0),
            TokenKind::RawIdent => (format!("ident:{}", esc(&text[2..])), a, b, 1),
            TokenKind::ForcedKeywordIdent => (format!("ident:{}", esc(text)), a, b, 2),
            TokenKind::Lifetime { .. } => ("lifetime".into(), a, b, 0),
            TokenKind::RawLifetime => ("rawlifetime".into(), a, b, 0),
            TokenKind::UnknownPrefix | TokenKind::UnknownPrefixLifetime => ("unknownprefix".into(), a, b, 0),
            TokenKind::GuardedStrPrefix => ("guardedstr".into(), a, b, 0),
            TokenKind::InvalidIdent => ("invalid".into(), a, b, 0),
            TokenKind::Unknown => ("unknown".into(), a, b, 0),
            TokenKind::Frontmatter { .. } => ("frontmatter".into(), a, b, 0),
            TokenKind::Eof => break,
            _ => ("punct".into(), a, b, 0),
        };
        out.push(format!("[{},{},\"{}\",{}]", fix(s), fix(e), kind, flag));
    }
    format!("[{}]", out.join(","))
}

fn lex() -> i32 {
    let mut buf = Vec::new();
    if let Err(e) = std::io::stdin().read_to_end(&mut buf) {
        eprintln!("cfg-expanded lex: cannot read stdin: {e}");
        return 1;
    }
    let stdout = std::io::stdout();
    let mut w = std::io::BufWriter::new(stdout.lock());
    for chunk in buf.split(|&c| c == 0) {
        let Ok(s) = std::str::from_utf8(chunk) else {
            eprintln!("cfg-expanded lex: a source is not UTF-8");
            return 1;
        };
        writeln!(w, "{}", lex_one(s)).unwrap();
    }
    0
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = match args.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
        ["items", file] => items(file),
        ["lex"] => lex(),
        _ => {
            eprintln!("usage: cfg-expanded items FILE | cfg-expanded lex < NUL-separated sources");
            2
        }
    };
    std::process::exit(code);
}
