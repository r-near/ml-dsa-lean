#!/usr/bin/env python3
"""Text half of scripts/check-no-decls.sh: scan the Lean sources under lean/Impl, lean/Spec, lean/Proofs, lean/ImplZ and
lean/ProofsZ for the constructs the project's axiom policy forbids, ignoring comments and string literals (a doc comment may
say "no sorry").

Forbidden: a declaration `axiom` or `opaque` (with modifiers), the terms/tactics `sorry`, `admit` and `native_decide`
(also `decide +native`, `Lean.ofReduceBool`), the attributes `implemented_by`, `extern` and `export`, and the syntax that
makes an opaque or unsafe declaration or adds one while elaborating: `partial` (a `partial def` becomes an `opaque`
constant, which the environment scan also finds, but only in a module that was built), `unsafe`, `initialize`,
`builtin_initialize`, `run_cmd`, `run_elab`, `run_meta`, `addDecl`, `addAndCompile`. The existing sources use none of them
outside comments; a proof that needs one is a conversation, not a gate exception.

Each argument is a directory (every .lean file under it, recursively) or a single .lean file; the gate passes the five
directories and their root modules (Impl.lean, Spec.lean, Proofs.lean, ImplZ.lean, ProofsZ.lean), which no directory scan
sees.

`--also a,b` forbids further bare tokens in code (scripts/xspec/check-axioms.sh adds `macro,elab,syntax`).

Usage: python3 -I scripts/no_decls_text.py [--self-test] [--also TOKEN,...] PATH...   exit 0 if clean, 1 on a finding, 2 on usage error
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from extract_hash import _strip_lean  # noqa: E402

# `axiom` / `opaque` as a keyword anywhere (not only at the start of a line: `namespace X axiom y : False` is one line), but not
# inside a longer name (`opaque_u32`, `no_axiom`, `Classical.axiom`, `#print axioms`).
KEYWORD_DECL = re.compile(r"(?<![\w.'!?#])(axiom|opaque)(?![\w'!?])")
TOKENS = re.compile(r'(?<![\w.\'!?])(sorry|admit|native_decide|ofReduceBool)(?![\w\'!?])')
DECIDE_NATIVE = re.compile(r'\bdecide\s*\+\s*native\b')
# Attributes: `@[...]` on a declaration, and the `attribute [...] name` command, which adds one afterwards.
ATTR = re.compile(r'@\[([^\]]*)\]|(?<![\w.])attribute\s*\[([^\]]*)\]')
ATTR_BAD = re.compile(r'(?<![\w.])(implemented_by|extern|export)(?![\w])')
# Syntax that produces an opaque or unsafe constant, or declares one while elaborating.
OPAQUE_SYNTAX = re.compile(r"(?<![\w.'!?])(partial|unsafe|initialize|builtin_initialize|run_cmd|run_elab|run_meta)(?![\w'!?])|"
                           r"(?<![\w'!?])(?:[\w]+\.)*(addDecl|addAndCompile)(?![\w'!?])")


def strip_lean(text):
    """TEXT with comments, string literals (also raw strings) and character literals blanked (newlines kept). The lexer is
    scripts/extract_hash.py's `_strip_lean`, one copy for both gates: a character literal such as '"' does not open a string,
    a raw string closes only at its own delimiter, and an unclosed comment or string is kept as code (the conservative
    direction: it can only add findings)."""
    return _strip_lean(text)


def findings(text, also=()):
    """List of (line number, what) for the forbidden constructs in the Lean source TEXT (plus the bare tokens ALSO)."""
    s = strip_lean(text)
    res = []
    def add(m, what):
        res.append((s.count('\n', 0, m.start()) + 1, what))
    if also:
        alt = '|'.join(re.escape(t) for t in also)
        for m in re.finditer(rf"(?<![\w.'!?])({alt})(?![\w'!?])", s):
            add(m, m.group(1))
    for m in KEYWORD_DECL.finditer(s):
        add(m, f'{m.group(1)} declaration')
    for m in TOKENS.finditer(s):
        add(m, m.group(1))
    for m in OPAQUE_SYNTAX.finditer(s):
        add(m, f'{m.group(1) or m.group(2)} (makes or adds an opaque/unsafe declaration)')
    for m in DECIDE_NATIVE.finditer(s):
        add(m, 'decide +native')
    for m in ATTR.finditer(s):
        for a in ATTR_BAD.finditer(m.group(1) or m.group(2) or ''):
            add(m, f'attribute {a.group(1)}')
    return sorted(set(res))


SELF_CASES = {
    'axiom': 'axiom foo : False\n', 'private axiom': 'private axiom foo : False\n',
    'attributed axiom': '@[trait_default] axiom foo : False\n', 'opaque': 'opaque foo : Nat\n',
    'sorry': 'theorem t : 1 = 2 := by\n  sorry\n', 'admit': 'theorem t : 1 = 2 := by admit\n',
    'native_decide': 'example : 1 + 1 = 2 := by native_decide\n', 'decide +native': 'example : 1 + 1 = 2 := by decide +native\n',
    'implemented_by': '@[implemented_by g] def f := 1\n', 'extern': '@[extern "c"] opaque f : Nat\n',
    'partial def': 'partial def f (n : Nat) : Nat := f n\n', 'private partial def': 'private partial def f (n : Nat) : Nat := f n\n',
    'attributed partial def': '@[inline] partial def f (n : Nat) : Nat := f n\n', 'unsafe def': 'unsafe def f : Nat := 1\n',
    'initialize': 'initialize r : IO.Ref Nat <- IO.mkRef 0\n', 'run_cmd': 'run_cmd Lean.logInfo "x"\n',
    'addDecl': 'def f : Lean.CoreM Unit := Lean.addDecl d\n',
    # Lexer and syntax traps: each hid a declaration from an earlier version of this scan.
    'axiom after a char literal quote': "def q : Char := '\"'\naxiom evil : False\n",
    'axiom after an escaped char literal': "def q : Char := '\\\\'\naxiom evil : False\n",
    'axiom after a raw string with a quote': 'def s : String := r#"a " b"#\naxiom evil : False\n',
    'axiom after an unclosed string': 'def s : String := "never closed\naxiom evil : False\n',
    'axiom after an unclosed comment': '/- never closed\naxiom evil : False\n',
    'axiom mid-line': 'namespace Hidden axiom evil : False\nend Hidden\n',
    'opaque mid-line': 'section opaque evil : Nat\nend\n',
    'attribute command implemented_by': 'def fast (x : Nat) := x\ndef slow (x : Nat) := x\nattribute [implemented_by fast] slow\n',
    'attribute command extern': 'attribute [extern "c_f"] f\n',
}
SELF_CLEAN = [
    '/-- No sorry, no axiom, no native_decide here. -/\ntheorem t : True := trivial\n',
    '-- axiom opaque sorry\ndef opaque_u32 := 1\ndef x := "an axiom and a sorry"\n',
    '/- nested /- sorry -/ axiom -/\ndef f := core.extern.go\n',
    '/-- A partial proof, partial correctness; an unsafe-looking `unsafeCast` is not used. -/\ntheorem partial_correct : True := trivial\n',
    'def isPartial := 1\ndef partial_sum := 2\n',
    "def q : Char := '\"'\ndef s : String := r#\"axiom \" sorry\"#\ndef t := \"x\"\n",
    'theorem no_axiom_used : True := trivial\n#print axioms no_axiom_used\ndef f := Classical.axiom_of_choice\n',
    "def h' := 1\ndef g := h' + 1\nattribute [simp] g\n",
]


def self_test():
    import tempfile
    errs = []
    for name, src in SELF_CASES.items():
        if not findings(src):
            errs.append(f'self-test: missed {name}')
    for src in SELF_CLEAN:
        if findings(src):
            errs.append(f'self-test: false positive on {src!r}: {findings(src)}')
    if not findings('macro "x" : term => `(1)\n', ('macro', 'elab', 'syntax')) or findings('-- a macro\ndef macros := 1\n', ('macro',)):
        errs.append('self-test: --also tokens')
    # Scan paths: a root module given as a file is scanned, and so is a module nobody imports (the scan is textual).
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / 'Proofs').mkdir()
        (root / 'Proofs.lean').write_text('axiom zzRootAxiom : False\n')
        (root / 'Proofs' / 'Unbuilt.lean').write_text('partial def zzUnbuilt (n : Nat) : Nat := zzUnbuilt n\n')
        (root / 'Ok.lean').write_text('theorem t : True := trivial\n')
        for name, args, want in (('a root module given as a file', [str(root / 'Proofs.lean')], 1),
                                 ('an unbuilt module with a partial def, found by directory', [str(root / 'Proofs')], 1),
                                 ('a clean file', [str(root / 'Ok.lean')], 0)):
            if scan_paths(args)[0] != want:
                errs.append(f'self-test: {name}: wrong verdict')
    return errs


def main(argv):
    args = argv[1:]
    errs = []
    if args and args[0] == '--self-test':
        args = args[1:]
        errs = self_test()
        if errs:
            print('\n'.join(errs), file=sys.stderr)
            return 1
        if not args:
            print('no_decls_text self-test OK')
            return 0
    also = ()
    if args and args[0] == '--also':
        if len(args) < 2:
            print(__doc__, file=sys.stderr)
            return 2
        also = tuple(t for t in args[1].split(',') if t)
        args = args[2:]
    if not args:
        print(__doc__, file=sys.stderr)
        return 2
    rc, lines, nfiles = scan_paths(args, also)
    for l in lines:
        print(l)
    if rc == 0:
        print(f'no-decls text scan: {nfiles} files, 0 forbidden constructs')
    return rc


def scan_paths(paths, also=()):
    """(exit code, output lines, files scanned) for the files and directories PATHS."""
    bad, nfiles = [], 0
    for d in paths:
        root = Path(d)
        if root.is_file():
            files = [root]
        elif root.is_dir():
            files = sorted(root.rglob('*.lean'))
        else:
            return 1, [f'NODECLS FAIL: {d} is not a directory or a file'], 0
        for p in files:
            nfiles += 1
            for line, what in findings(p.read_text(encoding='utf-8'), also):
                bad.append(f'{p}:{line}: {what}')
    if nfiles == 0:
        return 1, ['NODECLS FAIL: no .lean files found'], 0
    if bad:
        return 1, [f'NODECLS FAIL (text): {b}' for b in bad[:50]], nfiles
    return 0, [], nfiles


if __name__ == '__main__':
    sys.exit(main(sys.argv))
