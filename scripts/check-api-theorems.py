#!/usr/bin/env python3
"""API-theorem gate: every public function of src/api.rs is named, as its extracted Impl constant, in the kernel type of at
least one theorem of the pinned theorem lists (lean/headline-theorems.txt, keccak4-theorems.txt, fast-verify-theorems.txt).

Why. scripts/extract.py requires every `pub fn` of src/api.rs to be an extraction root, so each one has a Lean model; nothing
required a theorem about that model. A new entry point (or one whose theorem was dropped from the lists) would ship with the
same green gates.

How. scripts/statement-pin.sh dumps, for each listed theorem, the constants its kernel type names (the `uses` field of the
dump's R lines, from `Expr.getUsedConstants`: a string literal or a comment that spells a name does not count), and the
extracted constants directly under `Impl.api` (I lines). This gate reads that dump only together with the stamp
statement-pin.sh writes after a passing check (the sha256 of the dump), so the dump is the one of the last passing pin run,
never an older one; scripts/lean-check.sh runs it right after the pin. The Rust side is read from src/api.rs with a small
lexer (comments, strings and character literals removed): every `pub fn` at the top level (also `pub const fn`,
`pub unsafe fn`, ...), and every `pub fn` of an inherent `impl` block (constant `Impl.api.<Type>.<method>`). Anything in
src/api.rs that could make a public function this reading does not see fails: `pub use`, `pub mod`, `pub trait`, a macro
invoked at item level, a method of a trait `impl` (needs an exception), a `derive` other than `Clone`, an unrecognized
`pub` item.

A function that cannot have such a theorem (for example one under a `cfg` the extraction does not enable) is listed in
scripts/api-theorems-exceptions.txt, one `<name> <TAB> <reason>` per line. An exception for a function that does not exist,
one for a function that now has a theorem (stale), and one without a reason each fail.

Usage: python3 -I scripts/check-api-theorems.py [--inventory]   (after scripts/statement-pin.sh)
       python3 -I scripts/check-api-theorems.py --self-test     (no Lean needed: synthetic dumps and api.rs texts)
Prints `API THEOREMS OK: ...` as the last line and exits 0 only on success.
"""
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
DERIVES_OK = {'Clone'}


class Fail(Exception):
    pass


def rel(p):
    try:
        return str(p.relative_to(REPO))
    except ValueError:
        return str(p)


def strip_rust(text):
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
                raise Fail('src/api.rs: unclosed block comment')
            blank(i, j)
            i = j
        elif re.match(r'b?r#*"', text[i:i + 300]) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == '_')):
            m = re.match(r'b?r(#*)"', text[i:])
            end = text.find('"' + m.group(1), i + m.end())
            if end < 0:
                raise Fail('src/api.rs: unclosed raw string')
            blank(i + m.end(), end)
            i = end + 1 + len(m.group(1))
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            if j >= n:
                raise Fail('src/api.rs: unclosed string literal')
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


def api_functions(text):
    """List of (rust name, Impl constant or None, cfg note) for the public functions of TEXT (src/api.rs). Fails (Fail) on
    anything that could define a public function the reading does not see."""
    code = strip_rust(text)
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
                    errs.append(f'src/api.rs:{line(seg)}: macro invoked at item level ({h[:40]!r}): functions it defines are not seen')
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
                    errs.append(f'src/api.rs:{line(pos)}: unbalanced closing brace')
                else:
                    stack.pop()
            else:
                h = re.sub(r'#\[[^\]]*\]', ' ', header).strip()
                if ctx[0] in ('top', 'impl') and re.match(r'(?:[A-Za-z_][\w:]*)\s*!', h):
                    errs.append(f'src/api.rs:{line(seg)}: macro invoked at item level ({h[:40]!r}): functions it defines are not seen')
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
                fns.append((name, PREFIX + name, note))
            elif ctx[0] == 'impl':
                fns.append((f'{ctx[1]}::{name}', f'{PREFIX}{ctx[1]}.{name}', note))
            else:
                fns.append((f'<{ctx[1]}>::{name}', None, note))
        elif ctx[0] == 'trait-impl':
            continue
        elif BAD.match(rest):
            errs.append(f'src/api.rs:{line(m.start())}: `pub {BAD.match(rest).group(1)}` can make a public function this gate '
                        'does not see')
        elif DATA.match(rest) or FIELD.match(rest):
            continue
        else:
            errs.append(f'src/api.rs:{line(m.start())}: unrecognized public item {rest.strip()[:40]!r}')
    # A derived trait adds public methods with no source text. `Clone` on the public key types copies a value whose only
    # constructor is a proved function; any other derive is a new decision.
    for m in re.finditer(r'#\[\s*derive\s*\(([^)]*)\)\s*\]', code):
        for t in (x.strip() for x in m.group(1).split(',')):
            if t and t not in DERIVES_OK:
                errs.append(f'src/api.rs:{line(m.start())}: derive({t}) adds public methods this gate does not check '
                            f'(reviewed: {", ".join(sorted(DERIVES_OK))})')
    if stack:
        errs.append('src/api.rs: unbalanced braces')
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
    if not extracted:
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


def check(api_text, dump, stamp, exc_path, inventory=False):
    """List of failure strings; prints the inventory with INVENTORY."""
    fns = api_functions(api_text) + [(n, None, ' (a trait impl method)') for n in trait_impl_methods(api_text)]
    if not fns:
        return ['src/api.rs has no public function: the gate would pass vacuously']
    thms, extracted = read_dump(dump, stamp)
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
    if not errs:
        print(f'API THEOREMS OK: {covered} of {len(fns)} public functions of src/api.rs appear in the kernel type of a listed '
              f'theorem ({len(thms)} theorems), {len(fns) - covered} excused in {exc_path.name}')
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
        errs = check(API_RS.read_text(encoding='utf-8'), DUMP, STAMP, EXCEPTIONS, inventory=argv[1:] == ['--inventory'])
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
