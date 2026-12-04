#!/usr/bin/env python3
"""API-theorem gate: every public function of src/api.rs is named, as its extracted Impl constant, in the kernel type of at
least one theorem of the default build's pinned theorem lists (lean/headline-theorems.txt, keccak4-theorems.txt,
fast-verify-theorems.txt), and every public function of the zeroize build's api (src/api_cleared.rs), as its extracted
ImplZ constant, in the kernel type of a theorem of lean/headline-theorems-zeroize.txt.

Why. scripts/extract.py requires every `pub fn` of src/api.rs to be an extraction root, so each one has a Lean model; nothing
required a theorem about that model. A new entry point (or one whose theorem was dropped from the lists) would ship with the
same green gates.

How. scripts/statement-pin.sh dumps, for each listed theorem, the constants its kernel type names (the `uses` field of the
dump's R lines, from `Expr.getUsedConstants`: a string literal or a comment that spells a name does not count), and the
extracted constants directly under `Impl.api`, `ImplZ.api` and `ImplZ.api_raw` (I lines). This gate reads that dump only
together with the stamp statement-pin.sh writes after a passing check (the sha256 of the dump), so the dump is the one of
the last passing pin run, never an older one; scripts/lean-check.sh runs it right after the pin. The Rust side is read
from src/api.rs with a small lexer (comments, strings and character literals removed): every `pub fn` at the top level
(also `pub const fn`, `pub unsafe fn`, ...), and every `pub fn` of an inherent `impl` block (constant
`Impl.api.<Type>.<method>`). Anything in src/api.rs that could make a public function this reading does not see fails: `pub use`, `pub mod`, `pub trait`, a macro
invoked at item level, a method of a trait `impl` (needs an exception), a `derive` other than `Clone`, an unrecognized
`pub` item.

A function that cannot have such a theorem (for example one under a `cfg` the extraction does not enable) is listed in
scripts/api-theorems-exceptions.txt, one `<name> <TAB> <reason>` per line. An exception for a function that does not exist,
one for a function that now has a theorem (stale), and one without a reason each fail.

Only the theorems of the default build's lists count for src/api.rs: the zeroize list's equalities `ZEq.api.f :
@ImplZ.api.f = @Impl.api.f` name `Impl.api.f` too, and must not stand in for a dropped default theorem.

The zeroize build (`--features zeroize`, extracted to lean/ImplZ). Its public api is src/api_cleared.rs in front of
src/api.rs (compiled as the private module `api_raw`): the functions of its `cleared_api!` table are `#[inline(always)]`
wrappers (constant `ImplZ.api.f`; under the extraction's `--cfg miri` each is the call of its shim `ImplZ.api.shims.f`),
the functions of its `pub use crate::api_raw::{..}` lists are re-exported as they are (constant `ImplZ.api_raw.f`), and
with the feature `internals` `pub mod uncleared` re-exports the shims. src/api_cleared.rs is read strictly in that shape (one
`macro_rules! cleared_api` whose public items are the clearing-size module, the shim in a private `mod shims` and the
wrapper; one invocation; the re-export lists; `uncleared`); anything else that could make a public function fails, and the
rest of the file goes through the reading above. Then:
  * the wrapped and the re-exported functions are together exactly the public functions of src/api.rs, never both, and the
    re-exported ones are exactly those tools/stack/clear/inventory.py classifies as public-only (PUBLIC_ONLY, read with
    `ast`);
  * the extracted constants directly under `ImplZ.api` are exactly the wrappers, and those directly under `ImplZ.api_raw`
    are those directly under `Impl.api`, by name, except the types of src/api.rs (the zeroize build extracts src/api.rs
    whole and shares the default build's types);
  * each wrapper, re-exported function and (with `uncleared`) shim, as its constant, is named in the kernel type of at
    least one theorem of lean/headline-theorems-zeroize.txt (only those theorems count). An exception of src/api.rs
    excuses the same function here. `--inventory` shows, per function, how many of those theorems are not `ZEq.*`
    equalities with the default build.

Usage: python3 -I scripts/check-api-theorems.py [--inventory]   (after scripts/statement-pin.sh)
       python3 -I scripts/check-api-theorems.py --self-test     (no Lean needed: synthetic dumps and api.rs texts)
Prints `API THEOREMS OK: ...` as the last line and exits 0 only on success.
"""
import ast
import contextlib
import hashlib
import io
import re
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
API_RS = REPO / 'src/api.rs'
DUMP = REPO / 'lean/.lake/statement-pin/dump.tsv'
STAMP = REPO / 'lean/.lake/statement-pin/dump.sha256'
EXCEPTIONS = REPO / 'scripts/api-theorems-exceptions.txt'
PREFIX = 'Impl.api.'
# The zeroize build: its public api (src/api_cleared.rs, in front of src/api.rs, which it compiles as the private module
# api_raw), the classification of the functions it re-exports without clearing, and the lists whose theorems count.
API_CLEARED_RS = REPO / 'src/api_cleared.rs'
INVENTORY_PY = REPO / 'tools/stack/clear/inventory.py'
DEFAULT_LISTS = [REPO / 'lean/headline-theorems.txt', REPO / 'lean/keccak4-theorems.txt', REPO / 'lean/fast-verify-theorems.txt']
ZEROIZE_LIST = REPO / 'lean/headline-theorems-zeroize.txt'
ZPREFIX = 'ImplZ.api.'
ZRAW = 'ImplZ.api_raw.'
ZSHIMS = 'ImplZ.api.shims.'
DERIVES_OK = {'Clone'}


class Fail(Exception):
    pass


def rel(p):
    try:
        return str(p.relative_to(REPO))
    except ValueError:
        return str(p)


def strip_rust(text, label='src/api.rs'):
    """TEXT with comments removed and the contents of string and character literals blanked (same length, newlines kept), so
    that positions map back to TEXT. Lifetimes (`'a`) are kept. An unclosed comment or string fails."""
    out = list(text)
    i, n = 0, len(text)

    def blank(a, b):
        for k in range(a, b):
            if out[k] != '\n':
                out[k] = ' '

    while i < n:
        c = text[i]
        if text.startswith('//', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif text.startswith('/*', i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith('/*', j):
                    depth, j = depth + 1, j + 2
                elif text.startswith('*/', j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if depth:
                raise Fail(f'{label}: unclosed block comment')
            blank(i, j)
            i = j
        elif re.match(r'b?r#*"', text[i:i + 300]) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == '_')):
            m = re.match(r'b?r(#*)"', text[i:])
            end = text.find('"' + m.group(1), i + m.end())
            if end < 0:
                raise Fail(f'{label}: unclosed raw string')
            blank(i + m.end(), end)
            i = end + 1 + len(m.group(1))
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            if j >= n:
                raise Fail(f'{label}: unclosed string literal')
            blank(i + 1, j)
            i = j + 1
        elif c == "'":
            m = re.match(r"'(\\(x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]{1,6}\}|.)|[^\\'\n])'", text[i:])
            if m:
                blank(i + 1, i + m.end() - 1)
                i += m.end()
            else:
                i += 1  # a lifetime or label
        else:
            i += 1
    return ''.join(out)


PUB = re.compile(r'\bpub\b(\s*\([^)]*\))?')
FN = re.compile(r'\s+(?:(?:const|async|unsafe|safe|default|extern\s*(?:"[^"]*")?)\s+)*fn\s+([A-Za-z_]\w*)')
DATA = re.compile(r'\s+(?:struct|enum|union|type|static|const(?!\s+fn\b)(?!\s+unsafe\b))\b')
FIELD = re.compile(r'\s+[A-Za-z_]\w*\s*:(?!:)')
BAD = re.compile(r'\s+(use|mod|trait|macro|extern\s+crate|impl)\b')
CFG = re.compile(r'#\[\s*cfg(?:_attr)?\s*\((.*?)\)\s*\]', re.S)


def api_functions(text, prefix=PREFIX, label='src/api.rs'):
    """List of (rust name, Impl constant or None, cfg note) for the public functions of TEXT (src/api.rs; LABEL names the file
    in messages, PREFIX is the namespace of its extracted constants). Fails (Fail) on anything that could define a public
    function the reading does not see."""
    code = strip_rust(text, label)
    events = sorted([(m.start(), 'brace', m.group(0)) for m in re.finditer(r'[{};]', code)] +
                    [(m.start(), 'pub', m) for m in PUB.finditer(code)], key=lambda e: e[0])
    stack, seg, fns, errs = [], 0, [], []

    def line(pos):
        return code.count('\n', 0, pos) + 1

    def context():
        return stack[-1] if stack else ('top',)

    for pos, kind, x in events:
        if kind == 'brace':
            header = code[seg:pos]
            ctx = context()
            if x == '{':
                h = re.sub(r'#\[[^\]]*\]', ' ', header).strip()
                if ctx[0] in ('top', 'impl') and re.match(r'(?:[A-Za-z_][\w:]*)\s*!', h):
                    errs.append(f'{label}:{line(seg)}: macro invoked at item level ({h[:40]!r}): functions it defines are not seen')
                m = re.match(r'(?:unsafe\s+)?impl\b\s*(<.*?>)?\s*(.*)$', h, re.S) if ctx[0] == 'top' else None
                if m:
                    target = m.group(2)
                    if re.search(r'\bfor\b', target):
                        stack.append(('trait-impl', re.sub(r'\s+', ' ', target).strip()))
                    else:
                        tm = re.match(r'([A-Za-z_]\w*)', target.strip())
                        stack.append(('impl', tm.group(1) if tm else '?'))
                else:
                    stack.append(('other',))
            elif x == '}':
                if not stack:
                    errs.append(f'{label}:{line(pos)}: unbalanced closing brace')
                else:
                    stack.pop()
            else:
                h = re.sub(r'#\[[^\]]*\]', ' ', header).strip()
                if ctx[0] in ('top', 'impl') and re.match(r'(?:[A-Za-z_][\w:]*)\s*!', h):
                    errs.append(f'{label}:{line(seg)}: macro invoked at item level ({h[:40]!r}): functions it defines are not seen')
            seg = pos + 1
            continue
        m = x
        rest = code[m.end():m.end() + 200]
        ctx = context()
        if m.group(1):  # pub(crate), pub(super), pub(in ...): not public
            continue
        if ctx[0] == 'other':
            # Inside a function body or a struct body: a nested `pub fn` is not reachable from outside; a field is data.
            continue
        f = FN.match(rest)
        attrs = text[seg:m.start()]
        cfgs = [re.sub(r'\s+', ' ', c) for c in CFG.findall(attrs)]
        note = f' (cfg: {"; ".join(cfgs)})' if cfgs else ''
        if f:
            name = f.group(1)
            if ctx[0] == 'top':
                fns.append((name, prefix + name, note))
            elif ctx[0] == 'impl':
                fns.append((f'{ctx[1]}::{name}', f'{prefix}{ctx[1]}.{name}', note))
            else:
                fns.append((f'<{ctx[1]}>::{name}', None, note))
        elif ctx[0] == 'trait-impl':
            continue
        elif BAD.match(rest):
            errs.append(f'{label}:{line(m.start())}: `pub {BAD.match(rest).group(1)}` can make a public function this gate '
                        'does not see')
        elif DATA.match(rest) or FIELD.match(rest):
            continue
        else:
            errs.append(f'{label}:{line(m.start())}: unrecognized public item {rest.strip()[:40]!r}')
    # A derived trait adds public methods with no source text. `Clone` on the public key types copies a value whose only
    # constructor is a proved function; any other derive is a new decision.
    for m in re.finditer(r'#\[\s*derive\s*\(([^)]*)\)\s*\]', code):
        for t in (x.strip() for x in m.group(1).split(',')):
            if t and t not in DERIVES_OK:
                errs.append(f'{label}:{line(m.start())}: derive({t}) adds public methods this gate does not check '
                            f'(reviewed: {", ".join(sorted(DERIVES_OK))})')
    if stack:
        errs.append(f'{label}: unbalanced braces')
    if errs:
        raise Fail('\n'.join(errs))
    return fns


def trait_impl_methods(text):
    """`fn` items directly inside a trait `impl ... for ...` block of TEXT (they are public through the trait)."""
    code = strip_rust(text)
    out, stack, seg = [], [], 0
    for m in re.finditer(r'[{};]|\bfn\s+([A-Za-z_]\w*)', code):
        t = m.group(0)
        if t == '{':
            h = re.sub(r'#\[[^\]]*\]', ' ', code[seg:m.start()]).strip()
            im = re.match(r'(?:unsafe\s+)?impl\b\s*(<.*?>)?\s*(.*)$', h, re.S) if not stack else None
            stack.append(('trait', re.sub(r'\s+', ' ', im.group(2)).strip()) if im and re.search(r'\bfor\b', im.group(2)) else ('x',))
            seg = m.end()
        elif t == '}':
            if stack:
                stack.pop()
            seg = m.end()
        elif t == ';':
            seg = m.end()
        elif len(stack) == 1 and stack[0][0] == 'trait':
            out.append(f'<{stack[0][1]}>::{m.group(1)}')
    return out


def read_dump(dump, stamp):
    """(theorems, extracted): theorems maps theorem name -> (constants its type names, constants its conclusion names);
    extracted is the set of Impl.api constants."""
    if not dump.is_file():
        raise Fail(f'{rel(dump)} does not exist: run scripts/statement-pin.sh first')
    if not stamp.is_file():
        raise Fail(f'{rel(stamp)} does not exist: the last scripts/statement-pin.sh run did not pass, so its dump is not used')
    data = dump.read_bytes()
    if stamp.read_text(encoding='utf-8').strip() != hashlib.sha256(data).hexdigest():
        raise Fail(f'{rel(dump)} is not the dump of the last passing scripts/statement-pin.sh run (its sha256 differs from {rel(stamp)})')
    thms, extracted, trailer = {}, set(), None
    for line in data.decode('utf-8').splitlines():
        fs = line.split('\t')
        if fs[0] == 'R' and len(fs) == 8:
            thms[fs[1]] = ({c for c in fs[6].split(',') if c}, {c for c in fs[7].split(',') if c})
        elif fs[0] == 'I' and len(fs) == 2:
            extracted.add(fs[1])
        elif fs[0] == 'Z' and len(fs) == 3:
            trailer = int(fs[1])
        elif fs[0] != 'K':
            raise Fail(f'malformed dump line {line[:100]!r}')
    if trailer is None or trailer != len(thms) or not thms:
        raise Fail(f'the dump is truncated or empty ({len(thms)} theorems, trailer {trailer})')
    if not any(c.startswith(PREFIX) for c in extracted):
        raise Fail('the dump names no extracted Impl.api constant')
    return thms, extracted


def read_exceptions(path):
    out, errs = {}, []
    if not path.is_file():
        raise Fail(f'{rel(path)} does not exist (it may hold no entry, but it must exist)')
    for i, l in enumerate(path.read_text(encoding='utf-8').splitlines()):
        if not l.strip() or l.startswith('#'):
            continue
        name, _, reason = l.partition('\t')
        if not reason.strip():
            errs.append(f'{path.name}:{i + 1}: exception {name.strip()!r} has no reason (`<name> <TAB> <reason>`)')
        elif name.strip() in out:
            errs.append(f'{path.name}:{i + 1}: exception {name.strip()!r} listed twice')
        out[name.strip()] = reason.strip()
    if errs:
        raise Fail('\n'.join(errs))
    return out


def list_names(path):
    """The theorem names of the list PATH (as scripts/statement-pin.sh reads them)."""
    if not path.is_file():
        raise Fail(f'{rel(path)} does not exist')
    return [l.split()[0] for l in path.read_text(encoding='utf-8').splitlines()
            if l.strip() and not re.match(r'(import |#)', l)]


def restrict(thms, names, what):
    """The theorems of THMS named in NAMES (one list's theorems); fails if one of NAMES is not in the dump."""
    missing = sorted(set(names) - set(thms))
    if missing:
        raise Fail(f'{len(missing)} theorem(s) of {what} are not in the dump (the pin run did not use that list?): '
                   f'{", ".join(missing[:5])}')
    return {t: thms[t] for t in names}


def public_only_patterns(path):
    """PUBLIC_ONLY of tools/stack/clear/inventory.py (regex -> reason), read with `ast` (the script runs when imported)."""
    tree = ast.parse(path.read_text(encoding='utf-8'), str(path))
    found = [n.value for n in tree.body if isinstance(n, ast.Assign) and any(
        isinstance(t, ast.Name) and t.id == 'PUBLIC_ONLY' for t in n.targets)]
    if len(found) != 1:
        raise Fail(f'{rel(path)}: expected one assignment of PUBLIC_ONLY, found {len(found)}')
    try:
        d = ast.literal_eval(found[0])
    except ValueError as e:
        raise Fail(f'{rel(path)}: PUBLIC_ONLY is not a literal dict ({e})')
    if not isinstance(d, dict) or not d or not all(isinstance(k, str) and isinstance(v, str) and v.strip()
                                                   for k, v in d.items()):
        raise Fail(f'{rel(path)}: PUBLIC_ONLY must be a non-empty dict of pattern -> reason')
    return d


def _block(code, start, label):
    """(open, close) positions of the brace block whose `{` is the first one at or after START in CODE."""
    i = code.index('{', start)
    depth = 0
    for j in range(i, len(code)):
        if code[j] == '{':
            depth += 1
        elif code[j] == '}':
            depth -= 1
            if depth == 0:
                return i, j
    raise Fail(f'{label}: unbalanced braces')


CLEARED = 'src/api_cleared.rs'
UNCLEARED = re.compile(r'#\[\s*cfg\s*\(\s*feature\s*=\s*"internals"\s*\)\s*\]\s*pub\s+mod\s+uncleared\s*'
                       r'\{\s*pub\s+use\s+super\s*::\s*shims\s*::\s*\*\s*;\s*\}')
# One row of the table: `name(arguments) -> return type = bound;` (the types may contain `;`, as in `[u8; 32]`).
ROW = re.compile(r'\s*([A-Za-z_]\w*)\s*\(([^()]*)\)\s*->\s*(.+?)\s*=\s*([0-9][0-9_]*)\s*;', re.S)
REEXPORT = re.compile(r'\bpub\s+use\s+crate\s*::\s*api_raw\s*::\s*\{([^{}]*)\}\s*;')
# The public items the macro of src/api_cleared.rs may declare: the module of clearing sizes and its constants, the shim
# (in the private module `shims`) and the wrapper. tools/stack/clear/inventory.py checks the shim and wrapper bodies.
MACRO_PUB = sorted(['pub mod stack_clear_bytes', 'pub const $name', 'pub fn $name', 'pub fn $name'])


def cleared_api(text):
    """(wrapped, reexported, uncleared, other) of src/api_cleared.rs: the functions of the `cleared_api!` table (wrapped
    behind a stack clearing), the names of its `pub use crate::api_raw::{..}` lists, whether `pub mod uncleared`
    re-exports the shims (feature `internals`), and api_functions() of the rest of the file (any public function there is
    one this gate does not expect). Anything else that could make a public function fails."""
    code = strip_rust(text, CLEARED)
    errs = []
    spans = []   # (start, end) of the parts read here, blanked before the rest goes through api_functions()
    defs = [m for m in re.finditer(r'\bmacro_rules\s*!\s*([A-Za-z_]\w*)', code)]
    if [m.group(1) for m in defs] != ['cleared_api']:
        raise Fail(f'{CLEARED}: expected exactly one macro, `macro_rules! cleared_api`, found {[m.group(1) for m in defs]}')
    o, c = _block(code, defs[0].end(), CLEARED)
    body = code[o + 1:c]
    spans.append((defs[0].start(), c + 1))
    pubs = sorted(re.sub(r'\s+', ' ', m.group(0)) for m in re.finditer(r'\bpub\b(\s*\([^)]*\))?\s+(?:\w+|\$\w+)\s+(?:\$?\w+)', body))
    if pubs != MACRO_PUB:
        errs.append(f'{CLEARED}: the public items of `cleared_api!` are {pubs}, expected {MACRO_PUB}')
    if len(re.findall(r'(?<!pub )\bmod\s+shims\b', body)) != 1 or re.search(r'\bpub\s*(\([^)]*\))?\s*mod\s+shims\b', body):
        errs.append(f'{CLEARED}: `cleared_api!` must declare the shims in one private `mod shims`')
    calls = [m for m in re.finditer(r'\b([A-Za-z_]\w*)\s*!(?!=)', code) if m.start() > c]
    if [m.group(1) for m in calls] != ['cleared_api']:
        raise Fail(f'{CLEARED}: expected exactly one macro invocation at item level, `cleared_api! {{ .. }}`, found '
                   f'{[m.group(1) for m in calls]}')
    o2, c2 = _block(code, calls[0].end(), CLEARED)
    spans.append((calls[0].start(), c2 + 1))
    wrapped, table, pos = [], code[o2 + 1:c2], 0
    while table[pos:].strip():
        m = ROW.match(table, pos)
        if not m:
            errs.append(f'{CLEARED}: unrecognized row of the `cleared_api!` table: {table[pos:].strip()[:60]!r}')
            break
        wrapped.append(m.group(1))
        pos = m.end()
    reexported = []
    for m in REEXPORT.finditer(code):
        reexported += [x.strip() for x in m.group(1).split(',') if x.strip()]
        spans.append((m.start(), m.end()))
    # On TEXT (the feature name is a string literal, blanked in CODE); a match must be code, not a comment.
    um = [m for m in UNCLEARED.finditer(text) if code[m.start():m.end()].startswith('#[')]
    if len(um) > 1:
        errs.append(f'{CLEARED}: `pub mod uncleared` twice')
    for m in um:
        spans.append((m.start(), m.end()))
    rest = list(text)
    for a, b in spans:
        for k in range(a, b):
            if rest[k] != '\n':
                rest[k] = ' '
    try:
        other = api_functions(''.join(rest), ZPREFIX, CLEARED)
    except Fail as e:
        errs += str(e).split('\n')
        other = []
    if errs:
        raise Fail('\n'.join(errs))
    return wrapped, reexported, bool(um), other


def check_zeroize(api_text, fns, exc, thms, extracted, cleared_text, public_only, inventory=False):
    """Failure strings of the zeroize build's api, and a summary. FNS are the public functions of API_TEXT (src/api.rs,
    the default build), EXC its exceptions, THMS the theorems of lean/headline-theorems-zeroize.txt (name -> (uses, conclusion)),
    EXTRACTED the dump's I lines."""
    errs = []
    wrapped, reexported, uncleared, other = cleared_api(cleared_text)
    re_fns = [x for x in reexported if x[:1].islower()]
    names = [f[0] for f in fns]
    top = {f[0] for f in fns if '::' not in f[0]}
    for n in sorted({x for x in wrapped if wrapped.count(x) > 1} | {x for x in re_fns if re_fns.count(x) > 1}):
        errs.append(f'zeroize api: {n} is listed twice in {CLEARED}')
    for n in sorted(set(wrapped) & set(re_fns)):
        errs.append(f'zeroize api: {n} is both wrapped (stack clearing) and re-exported without clearing')
    for n, _, note in other:
        errs.append(f'zeroize api: {n}{note}: a public function of {CLEARED} outside the `cleared_api!` table and the '
                    're-exports (not a function of src/api.rs)')
    for n in sorted((set(wrapped) | set(re_fns)) - top):
        errs.append(f'zeroize api: {n} is in {CLEARED} but is not a public function of src/api.rs')
    for n in sorted(top - set(wrapped) - set(re_fns)):
        errs.append(f'zeroize api: {n} (src/api.rs) is neither wrapped nor re-exported in {CLEARED}')
    for n in sorted(top):
        pub = [p for p in public_only if re.fullmatch(p, n)]
        if pub and n in wrapped:
            errs.append(f'zeroize api: {n} is wrapped, but tools/stack/clear/inventory.py classifies it public-only')
        elif not pub and n in re_fns:
            errs.append(f'zeroize api: {n} is re-exported without clearing, but tools/stack/clear/inventory.py does not '
                        'classify it public-only')
    # The extracted wrappers (constants directly under ImplZ.api) are exactly the table; ImplZ.api_raw is src/api.rs.
    zapi = {c[len(ZPREFIX):] for c in extracted if c.startswith(ZPREFIX) and '.' not in c[len(ZPREFIX):]}
    for n in sorted(zapi - set(wrapped)):
        errs.append(f'zeroize api: {ZPREFIX}{n} is extracted but is not a function of the `cleared_api!` table')
    # The types of src/api.rs (`Impl.api.SigningKey44`, ...) are shared: the zeroize build extracts no types of its own.
    types = set(re.findall(r'\b(?:struct|enum|union|type)\s+([A-Za-z_]\w*)', strip_rust(api_text)))
    raw = {c[len(ZRAW):] for c in extracted if c.startswith(ZRAW)}
    dflt = {c[len(PREFIX):] for c in extracted if c.startswith(PREFIX)} - types
    if raw != dflt:
        errs.append(f'zeroize api: {ZRAW}* is not {PREFIX}* by name (only in {ZRAW}: {sorted(raw - dflt)[:5]}, only in '
                    f'{PREFIX}: {sorted(dflt - raw)[:5]})')
    # Each public function of the zeroize build, as its extracted constant, in the kernel type of a zeroize-list theorem.
    want = [(n, ZPREFIX + n, 'wrapper') for n in wrapped] + \
           [(n, ZRAW + n.replace('::', '.'), 're-exported') for n in names if n in re_fns or ('::' in n and n.split('::')[0] in reexported)]
    if uncleared:
        want += [(f'uncleared::{n}', ZSHIMS + n, 'shim, public with feature internals') for n in wrapped]
    covered = 0
    for n, const, kind in want:
        stating = sorted(t for t, (uses, _) in thms.items() if const in uses)
        if inventory:
            noneq = [t for t in stating if not t.startswith('ZEq.')]
            print(f'inventory zeroize {n} ({kind}, {const}): {len(stating)} theorem(s), {len(noneq)} other than the ZEq '
                  f'equalities: {", ".join((noneq or stating)[:4])}{" ..." if len(stating) > 4 else ""}')
        if stating:
            covered += 1
        elif n.removeprefix('uncleared::') in exc:
            continue  # excused for the default build (scripts/api-theorems-exceptions.txt), and so for this one
        elif const not in extracted and not const.startswith(ZSHIMS):
            errs.append(f'zeroize api: {n} ({kind}): not extracted ({const} is not a constant of the Lean model)')
        else:
            errs.append(f'zeroize api: {n} ({kind}): no theorem of {rel(ZEROIZE_LIST)} states it ({const} appears in no '
                        'such theorem\'s kernel type)')
    summary = (f'{covered} of {len(want)} public functions of the zeroize build ({len(wrapped)} wrappers, {len(re_fns)} '
               f're-exported{f", {len(wrapped)} shims" if uncleared else ""}) appear in the kernel type of a theorem of '
               f'{ZEROIZE_LIST.name} ({len(thms)} theorems)')
    return errs, summary


def check(api_text, dump, stamp, exc_path, inventory=False, default_names=None, zeroize=None):
    """List of failure strings; prints the inventory with INVENTORY. DEFAULT_NAMES (the default build's lists; None: every
    theorem of the dump) are the theorems that may state a function of src/api.rs. ZEROIZE (None: not checked) is
    (src/api_cleared.rs text, names of lean/headline-theorems-zeroize.txt, PUBLIC_ONLY)."""
    fns = api_functions(api_text) + [(n, None, ' (a trait impl method)') for n in trait_impl_methods(api_text)]
    if not fns:
        return ['src/api.rs has no public function: the gate would pass vacuously']
    thms_all, extracted = read_dump(dump, stamp)
    thms = thms_all if default_names is None else restrict(thms_all, default_names, 'the default lists')
    exc = read_exceptions(exc_path)
    errs, names = [], {f[0] for f in fns}
    for e in sorted(set(exc) - names):
        errs.append(f'exception {e}: no such public function in src/api.rs')
    covered = 0
    for name, const, note in fns:
        stating = sorted(t for t, (uses, _) in thms.items() if const and const in uses)
        concl = [t for t in stating if const in thms[t][1]]
        if inventory:
            hyp = len(stating) - len(concl)
            print(f'inventory {name}: {len(stating)} theorem(s) ({len(concl)} in the conclusion, {hyp} only in hypotheses)'
                  f'{note}: {", ".join(stating[:6])}{" ..." if len(stating) > 6 else ""}')
        if stating:
            if name in exc:
                errs.append(f'{name}: stale exception ({exc[name]!r}): {stating[0]} now states it')
            covered += 1
            continue
        if name in exc:
            continue
        if const is None:
            errs.append(f'{name}{note}: no Impl constant is known for it; it needs a theorem or an exception with a reason')
        elif const not in extracted:
            errs.append(f'{name}{note}: not extracted ({const} is not a constant of the Lean model); add an exception with a '
                        'reason or extract it')
        else:
            errs.append(f'{name}{note}: no listed theorem states it ({const} appears in no listed theorem\'s kernel type)')
    zsummary = ''
    if zeroize is not None:
        cleared_text, znames, public_only = zeroize
        zerrs, zsummary = check_zeroize(api_text, fns, exc, restrict(thms_all, znames, rel(ZEROIZE_LIST)), extracted, cleared_text,
                                        public_only, inventory)
        errs += zerrs
        zsummary = f'; {zsummary}'
    if not errs:
        print(f'API THEOREMS OK: {covered} of {len(fns)} public functions of src/api.rs appear in the kernel type of a listed '
              f'theorem ({len(thms)} theorems), {len(fns) - covered} excused in {exc_path.name}{zsummary}')
    return errs


def self_test():
    """Synthetic api.rs texts and dumps; each case must fail with its own message, the clean case must pass."""
    api = ('//! pub fn not_a_function() in a comment\n'
           'use crate::x;\n'
           '/// A key.\npub struct VerifyingKey44 {\n    inner: u8,\n}\n'
           'pub fn verify_44(pk: &[u8; 4], m: &[u8]) -> bool {\n    let s = "pub fn hidden() {";\n    let c = \'{\';\n'
           '    pub fn nested() {}\n    true\n}\n'
           'pub(crate) fn helper<\'a>(x: &\'a u8) -> u8 { *x }\n'
           'pub const fn keygen_44() -> u8 { 1 }\n'
           'pub const N: usize = 4;\n')
    thms = {'Proofs.verify_44_exact': (['Impl.api.verify_44', 'Spec.Verify'], ['Impl.api.verify_44']),
            'Proofs.keygen_44_exact': (['Impl.api.keygen_44'], ['Impl.api.keygen_44'])}
    extracted = ['Impl.api.verify_44', 'Impl.api.keygen_44', 'Impl.api.helper']

    def dump_text(thms, extracted, ser_extra=''):
        lines = [f'R\t{t}\tthm\t[]\tCFoo[]{ser_extra}#0\t\t{",".join(u)}\t{",".join(c)}' for t, (u, c) in thms.items()]
        lines += [f'I\t{c}' for c in extracted] + [f'Z\t{len(thms)}\t0']
        return '\n'.join(lines) + '\n'

    def drop(d, const):
        return {t: ([c for c in u if c != const], [c for c in k if c != const]) for t, (u, k) in d.items()}

    cases = [
        # name, api text, theorems, extracted, exceptions text, stamp mode, needle (None: must pass)
        ('clean', api, thms, extracted, '', 'ok', None),
        ('a function no theorem states', api, drop(thms, 'Impl.api.keygen_44'), extracted, '', 'ok',
         'keygen_44: no listed theorem states it'),
        ('a function named only in a string literal of a type', api, drop(thms, 'Impl.api.keygen_44'), extracted, '', 'ok',
         'keygen_44: no listed theorem states it'),
        ('a function not extracted', api, drop(thms, 'Impl.api.keygen_44'), ['Impl.api.verify_44'], '', 'ok',
         'keygen_44: not extracted'),
        ('a cfg-gated function', api.replace('pub const fn keygen_44', '#[cfg(feature = "zeroize")]\npub const fn keygen_44'),
         drop(thms, 'Impl.api.keygen_44'), ['Impl.api.verify_44'], '', 'ok', 'keygen_44 (cfg: feature = "zeroize"): not extracted'),
        ('an excused function', api, drop(thms, 'Impl.api.keygen_44'), ['Impl.api.verify_44'],
         'keygen_44\tbehind a feature the extraction does not enable\n', 'ok', None),
        ('a stale exception', api, thms, extracted, 'keygen_44\twas not extracted\n', 'ok', 'keygen_44: stale exception'),
        ('an exception for no function', api, thms, extracted, 'zz_gone\tremoved\n', 'ok',
         'exception zz_gone: no such public function'),
        ('an exception without a reason', api, thms, extracted, 'keygen_44\n', 'ok', 'has no reason'),
        ('pub use', api + 'pub use crate::sign::sign_internal;\n', thms, extracted, '', 'ok', '`pub use` can make'),
        ('pub mod', api + 'pub mod more {\n    pub fn f() {}\n}\n', thms, extracted, '', 'ok', '`pub mod` can make'),
        ('a macro at item level', api + 'macro_rules! mk { () => { pub fn made() {} } }\nmk!();\n', thms, extracted, '', 'ok',
         'macro invoked at item level'),
        ('an inherent method', api + 'impl VerifyingKey44 {\n    pub fn check(&self) -> bool { true }\n    fn private(&self) {}\n}\n',
         thms, extracted, '', 'ok', 'VerifyingKey44::check: not extracted (Impl.api.VerifyingKey44.check'),
        ('a trait impl method', api + 'impl Default for VerifyingKey44 {\n    fn default() -> Self { todo!() }\n}\n', thms,
         extracted, '', 'ok', '<Default for VerifyingKey44>::default (a trait impl method): no Impl constant is known'),
        ('pub unsafe fn', api + 'pub unsafe extern "C" fn raw_44() {}\n', thms, extracted, '', 'ok', 'raw_44: not extracted'),
        ('no public function', 'fn private() {}\n', thms, extracted, '', 'ok', 'has no public function'),
        ('a missing stamp', api, thms, extracted, '', 'none', 'did not pass, so its dump is not used'),
        ('a stale dump', api, thms, extracted, '', 'stale', 'is not the dump of the last passing'),
        ('a new derive', api.replace('pub struct VerifyingKey44', '#[derive(Clone, Default)]\npub struct VerifyingKey44'),
         thms, extracted, '', 'ok', 'derive(Default) adds public methods'),
        ('an unclosed comment', api + '/* never closed\npub fn x() {}\n', thms, extracted, '', 'ok', 'unclosed block comment'),
    ]
    errs = []
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        for i, (name, text, th, ex, exc, stamp_mode, needle) in enumerate(cases):
            dump, stamp, excf = root / f'd{i}.tsv', root / f'd{i}.sha256', root / f'e{i}.txt'
            extra = '|TCImpl.api.keygen_44[]' if 'string literal' in name else ''
            dump.write_text(dump_text(th, ex, extra), encoding='utf-8')
            if stamp_mode == 'ok':
                stamp.write_text(hashlib.sha256(dump.read_bytes()).hexdigest() + '\n', encoding='utf-8')
            elif stamp_mode == 'stale':
                stamp.write_text(hashlib.sha256(dump.read_bytes()).hexdigest() + '\n', encoding='utf-8')
                dump.write_text(dump_text(th, ex).replace('CFoo', 'CBar'), encoding='utf-8')  # rewritten after the stamp
            excf.write_text('# reviewed exceptions\n' + exc, encoding='utf-8')
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    got = check(text, dump, stamp, excf)
            except Fail as e:
                got = [str(e)]
            if needle is None and got:
                errs.append(f'{name}: expected success, got {got}')
            elif needle is not None and not any(needle in g for g in got):
                errs.append(f'{name}: expected a failure containing {needle!r}, got {got}')
    zerrs, zn = self_test_zeroize(api, thms, extracted, dump_text)
    return errs + zerrs, len(cases) + zn


def self_test_zeroize(api, thms, extracted, dump_text):
    """The zeroize build's rule, on a synthetic src/api_cleared.rs in front of the synthetic src/api.rs of self_test()."""
    cleared = ('//! The zeroize api. pub fn in_a_comment() {}\n'
               'use crate::api_raw as raw;\n'
               'pub use crate::api_raw::{VerifyingKey44};\n'
               'pub use crate::api_raw::{verify_44};\n'
               'pub const MARGIN: usize = 16;\n'
               'const fn clear_bytes(b: usize) -> usize { b + MARGIN }\n'
               'macro_rules! cleared_api {\n'
               '    ($($name:ident($($a:ident: $t:ty),*) -> $r:ty = $bound:expr;)*) => {\n'
               '        pub mod stack_clear_bytes { $(pub const $name: usize = super::clear_bytes($bound);)* }\n'
               '        mod shims {\n            use super::*;\n'
               '            $( #[inline(never)] pub fn $name($($a: $t),*) -> $r { raw::$name($($a),*) } )*\n        }\n'
               '        $( #[doc = concat!("`", stringify!($name), "`")] #[inline(always)]\n'
               '           pub fn $name($($a: $t),*) -> $r { let r = shims::$name($($a),*); r } )*\n'
               '    };\n}\n'
               'cleared_api! {\n    keygen_44(xi: &[u8; 32]) -> u8 = 4096;\n}\n'
               '#[cfg(feature = "internals")]\npub mod uncleared {\n    pub use super::shims::*;\n}\n')
    public_only = {r'verify_\d\d': 'public data only'}
    zthms = {'ProofsZ.keygen_44_exact': (['ImplZ.api.keygen_44', 'Spec.KeyGen'], ['ImplZ.api.keygen_44']),
             'ProofsZ.verify_44_exact': (['ImplZ.api_raw.verify_44'], ['ImplZ.api_raw.verify_44']),
             'ZEq.api.keygen_44': (['ImplZ.api.keygen_44', 'Impl.api.keygen_44'], ['ImplZ.api.keygen_44', 'Impl.api.keygen_44']),
             'ZEq.api.shims.keygen_44': (['ImplZ.api.shims.keygen_44', 'Impl.api.keygen_44'],
                                         ['ImplZ.api.shims.keygen_44', 'Impl.api.keygen_44'])}
    # (Impl.api.VerifyingKey44: a type of src/api.rs, shared by the two builds, so with no ImplZ.api_raw counterpart.)
    zext = ['ImplZ.api.keygen_44', 'Impl.api.VerifyingKey44', 'ImplZ.api_raw.verify_44', 'ImplZ.api_raw.keygen_44',
            'ImplZ.api_raw.helper']

    def drop(d, const):
        return {t: ([c for c in u if c != const], [c for c in k if c != const]) for t, (u, k) in d.items()}

    cases = [
        # name, cleared text, default theorems, zeroize theorems, extra zeroize list names, extracted, PUBLIC_ONLY, needle
        ('zeroize clean', cleared, thms, zthms, [], extracted + zext, public_only, None),
        ('a default function named only by a zeroize-list theorem', cleared, drop(thms, 'Impl.api.keygen_44'), zthms, [],
         extracted + zext, public_only, 'keygen_44: no listed theorem states it'),
        ('a wrapper no zeroize theorem states', cleared, thms, drop(zthms, 'ImplZ.api.keygen_44'), [], extracted + zext,
         public_only, 'zeroize api: keygen_44 (wrapper): no theorem of lean/headline-theorems-zeroize.txt states it'),
        ('a re-exported function no zeroize theorem states', cleared, thms, drop(zthms, 'ImplZ.api_raw.verify_44'), [],
         extracted + zext, public_only, 'zeroize api: verify_44 (re-exported): no theorem'),
        ('a shim no zeroize theorem states', cleared, thms, drop(zthms, 'ImplZ.api.shims.keygen_44'), [], extracted + zext,
         public_only, 'zeroize api: uncleared::keygen_44 (shim, public with feature internals): no theorem'),
        ('a wrapper not extracted', cleared, thms, drop(zthms, 'ImplZ.api.keygen_44'), [], extracted + zext[1:], public_only,
         'zeroize api: keygen_44 (wrapper): not extracted'),
        ('an extra ImplZ api function', cleared, thms, zthms, [], extracted + zext + ['ImplZ.api.sneaky_44'], public_only,
         'ImplZ.api.sneaky_44 is extracted but is not a function of the `cleared_api!` table'),
        ('api_raw is not src/api.rs', cleared, thms, zthms, [], extracted + zext[:-1], public_only,
         'ImplZ.api_raw.* is not Impl.api.* by name'),
        ('a public function outside the table', cleared + 'pub fn sneaky_44() {}\n', thms, zthms, [], extracted + zext,
         public_only, 'sneaky_44: a public function of src/api_cleared.rs outside'),
        ('a function neither wrapped nor re-exported', cleared.replace('pub use crate::api_raw::{verify_44};\n', ''), thms,
         zthms, [], extracted + zext, public_only, 'verify_44 (src/api.rs) is neither wrapped nor re-exported'),
        ('a wrapped public-only function', cleared, thms, zthms, [], extracted + zext, {r'(verify|keygen)_\d\d': 'x'},
         'keygen_44 is wrapped, but tools/stack/clear/inventory.py classifies it public-only'),
        ('a re-exported function not public-only', cleared, thms, zthms, [], extracted + zext, {r'sign_\d\d': 'x'},
         'verify_44 is re-exported without clearing, but tools/stack/clear/inventory.py does not classify'),
        ('a second macro', cleared + 'macro_rules! more { () => {} }\n', thms, zthms, [], extracted + zext, public_only,
         'expected exactly one macro'),
        ('a second macro invocation', cleared + 'more! {}\n', thms, zthms, [], extracted + zext, public_only,
         'expected exactly one macro invocation'),
        ('a public shim module', cleared.replace('        mod shims {', '        pub mod shims {'), thms, zthms, [],
         extracted + zext, public_only, 'the public items of `cleared_api!`'),
        ('a pub use of something else', cleared + 'pub use crate::sign::sign_internal;\n', thms, zthms, [],
         extracted + zext, public_only, '`pub use` can make'),
        ('a zeroize-list theorem missing from the dump', cleared, thms, zthms, ['ProofsZ.gone'], extracted + zext,
         public_only, 'theorem(s) of lean/headline-theorems-zeroize.txt are not in the dump'),
    ]
    errs = []
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        for i, (name, text, th, zth, zextra, ex, po, needle) in enumerate(cases):
            dump, stamp, excf = root / f'z{i}.tsv', root / f'z{i}.sha256', root / f'ze{i}.txt'
            dump.write_text(dump_text({**th, **zth}, ex), encoding='utf-8')
            stamp.write_text(hashlib.sha256(dump.read_bytes()).hexdigest() + '\n', encoding='utf-8')
            excf.write_text('# reviewed exceptions\n', encoding='utf-8')
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    got = check(api, dump, stamp, excf, default_names=list(th),
                                zeroize=(text, list(zth) + zextra, po))
            except Fail as e:
                got = str(e).split('\n')
            if needle is None and got:
                errs.append(f'{name}: expected success, got {got}')
            elif needle is not None and not any(needle in g for g in got):
                errs.append(f'{name}: expected a failure containing {needle!r}, got {got}')
    return errs, len(cases)


def main(argv):
    if argv[1:] == ['--self-test']:
        errs, n = self_test()
        for e in errs:
            print(f'API THEOREMS SELF-TEST FAIL: {e}')
        if errs:
            return 1
        print(f'API THEOREMS SELF-TEST OK: {n} cases (the clean and the excused case pass, every other case fails for its own reason)')
        return 0
    if argv[1:] not in ([], ['--inventory']):
        print(__doc__, file=sys.stderr)
        return 2
    try:
        default_names = [n for lst in DEFAULT_LISTS for n in list_names(lst)]
        zeroize = (API_CLEARED_RS.read_text(encoding='utf-8'), list_names(ZEROIZE_LIST), public_only_patterns(INVENTORY_PY))
        errs = check(API_RS.read_text(encoding='utf-8'), DUMP, STAMP, EXCEPTIONS, inventory=argv[1:] == ['--inventory'],
                     default_names=default_names, zeroize=zeroize)
    except Fail as e:
        errs = str(e).split('\n')
    for e in errs:
        print(f'API THEOREMS FAIL: {e}')
    if errs:
        print(f'API THEOREMS FAIL: {len(errs)} problem(s)')
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
