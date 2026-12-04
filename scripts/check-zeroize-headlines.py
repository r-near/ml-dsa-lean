#!/usr/bin/env python3
"""Check that the zeroize build's headline list covers the default build's.

lean/headline-theorems.txt lists the headline theorems about the default build (lean/Impl). lean/ProofsZ/Headline.lean
gives each of them a counterpart about the zeroize build (lean/ImplZ), in one of three forms:

    theorem ProofsZ.T : zeroize_stmt% Proofs.T := zeroize_pf% Proofs.T   transferred (same statement, zeroize functions)
    zeroize_shared ... Proofs.T ...                                        about the specification only: holds as it stands
    zeroize_excluded Proofs.T "reason"                                     does not transfer, for the reason given; the
                                                                           reason names its hand-written counterpart ProofsZ.U

Lean checks each form when it builds Headline.lean (a transfer is a kernel-checked theorem; `zeroize_shared` fails on a
statement that mentions a function of either build; `zeroize_excluded` fails on a theorem that would transfer). This
script checks the bookkeeping Lean does not:

  * every name of lean/headline-theorems.txt has exactly one form in Headline.lean, and Headline.lean names nothing else;
  * a transfer declares `ProofsZ.T` for `Proofs.T` (same suffix, the same name on both sides of the line);
  * Headline.lean imports every module that lean/headline-theorems.txt imports, and declares nothing but the three forms;
  * lean/headline-theorems-zeroize.txt (the list scripts/check-axioms.sh checks for the zeroize build) imports ProofsZ,
    names every transferred `ProofsZ.T`, every shared `Proofs.T` and the counterpart `ProofsZ.U` that the reason of each
    excluded theorem names, names no excluded theorem, and names nothing else but the zeroize build's own theorems
    (ProofsZ.*, ZEq.*, ZInto.*, ZDef.*), each once.

Usage: python3 -I scripts/check-zeroize-headlines.py [--self-test]   exit 0 if consistent, 1 otherwise
"""
import re
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / 'lean'
EXTRA_PREFIXES = ('ProofsZ.', 'ZEq.', 'ZInto.', 'ZDef.')


def read_list(text):
    """(imports, names) of a headline list."""
    imports, names = [], []
    for line in text.splitlines():
        s = line.strip()
        if not s or s.startswith('#'):
            continue
        if s.startswith('import '):
            imports.append(s.split()[1])
        else:
            names.append(s.split()[0])
    return imports, names


def strip_comments(text):
    """TEXT without Lean comments (line and nested block comments); string literals are kept."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if depth == 0 and text.startswith('--', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
        elif text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth > 0:
            if text[i] == '\n':
                out.append('\n')
            i += 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


THM = re.compile(r'theorem\s+(\S+)\s*:\s*zeroize_stmt%\s+(\S+)\s*:=\s*zeroize_pf%\s+(\S+)')
EXCL = re.compile(r'zeroize_excluded\s+(\S+)\s+"((?:[^"\\]|\\.)*)"')
SHARED = re.compile(r'zeroize_shared((?:\s+[A-Za-z_][\w.\']*)+)')


def parse_headline(text):
    """(imports, transferred [(ProofsZ.T, Proofs.T)], shared, excluded, leftover) of Headline.lean."""
    s = strip_comments(text)
    imports = re.findall(r'^import\s+(\S+)', s, re.M)
    s = re.sub(r'^import\s+\S+', '', s, flags=re.M)
    transferred, shared, excluded, errs = [], [], [], []
    counterparts = {}
    for m in THM.finditer(s):
        if m.group(2) != m.group(3):
            errs.append(f'{m.group(1)}: the statement is of {m.group(2)} but the proof is from {m.group(3)}')
        transferred.append((m.group(1), m.group(2)))
    s = THM.sub('', s)
    for m in EXCL.finditer(s):
        if not m.group(2).strip():
            errs.append(f'{m.group(1)}: excluded without a reason')
        excluded.append(m.group(1))
        counterparts[m.group(1)] = re.findall(r'\bProofsZ\.[\w.]*\w', m.group(2))
    s = EXCL.sub('', s)
    # A shared block ends at the next command keyword; names are identifiers that do not start a command.
    for m in SHARED.finditer(s):
        shared += m.group(1).split()
    s = SHARED.sub('', s)
    leftover = s.split()
    return imports, transferred, shared, excluded, counterparts, leftover, errs


def check(default_list, headline, zeroize_list):
    errs = []
    d_imports, d_names = read_list(default_list)
    h_imports, transferred, shared, excluded, counterparts, leftover, perrs = parse_headline(headline)
    errs += perrs
    if leftover:
        errs.append(f'Headline.lean has text outside the three forms: {" ".join(leftover[:10])}')
    for t, src in transferred:
        if not src.startswith('Proofs.') or t != 'ProofsZ.' + src[len('Proofs.'):]:
            errs.append(f'transfer of {src} declares {t}, not ProofsZ.{src[len("Proofs."):]}')
    named = [src for _, src in transferred] + shared + excluded
    counts = {}
    for n in named:
        counts[n] = counts.get(n, 0) + 1
    for n, c in counts.items():
        if c > 1:
            errs.append(f'{n} has {c} forms in Headline.lean')
    if len(set(d_names)) != len(d_names):
        errs.append('lean/headline-theorems.txt names a theorem twice')
    for n in d_names:
        if n not in counts:
            errs.append(f'{n} (lean/headline-theorems.txt) has no zeroize form in Headline.lean')
    for n in counts:
        if n not in d_names:
            errs.append(f'{n} is in Headline.lean but not in lean/headline-theorems.txt')
    for m in d_imports:
        if m not in h_imports:
            errs.append(f'Headline.lean does not import {m}')
    z_imports, z_names = read_list(zeroize_list)
    if 'ProofsZ' not in z_imports:
        errs.append('lean/headline-theorems-zeroize.txt does not import ProofsZ')
    if len(set(z_names)) != len(z_names):
        errs.append('lean/headline-theorems-zeroize.txt names a theorem twice')
    zs = set(z_names)
    for t, _ in transferred:
        if t not in zs:
            errs.append(f'{t} is transferred but not in lean/headline-theorems-zeroize.txt')
    for n in shared:
        if n not in zs:
            errs.append(f'{n} is shared but not in lean/headline-theorems-zeroize.txt')
    for n in excluded:
        if n in zs:
            errs.append(f'{n} is excluded but in lean/headline-theorems-zeroize.txt')
        if not counterparts.get(n):
            errs.append(f'the reason {n} is excluded names no counterpart ProofsZ.U')
        for c in counterparts.get(n, []):
            if c not in zs:
                errs.append(f'{c}, the counterpart of the excluded {n}, is not in lean/headline-theorems-zeroize.txt')
    allowed = {t for t, _ in transferred} | set(shared)
    for n in z_names:
        if n not in allowed and not n.startswith(EXTRA_PREFIXES):
            errs.append(f'{n} in lean/headline-theorems-zeroize.txt is neither a counterpart nor a zeroize-build theorem')
    stats = (len(d_names), len(transferred), len(shared), len(excluded), len(z_names))
    return errs, stats


def self_test():
    d = 'import Proofs.A\nProofs.a\nProofs.b\nProofs.c\n'
    h = ('import ProofsZ.Defs\nimport Proofs.A\n/-! doc: theorem x -/\n'
         'theorem ProofsZ.a : zeroize_stmt% Proofs.a := zeroize_pf% Proofs.a\n'
         'zeroize_shared\n  Proofs.b\n\nzeroize_excluded Proofs.c\n  "why: see ProofsZ.c_into"\n')
    z = 'import ProofsZ\nProofsZ.a\nProofs.b\nZEq.f\nProofsZ.c_into\n'
    errs, _ = check(d, h, z)
    bad = [] if not errs else [f'self-test: false positive: {errs}']
    cases = {
        'missing form': (d + 'Proofs.e\n', h, z),
        'duplicate form': (d, h + 'zeroize_shared Proofs.a\n', z),
        'mismatched transfer': (d, h.replace('zeroize_pf% Proofs.a', 'zeroize_pf% Proofs.b'), z),
        'wrong target name': (d, h.replace('theorem ProofsZ.a', 'theorem ProofsZ.x'), z),
        'missing import': (d + 'import Proofs.B\n', h, z),
        'stray text': (d, h + 'theorem ProofsZ.q : True := trivial\n', z),
        'empty reason': (d, h.replace('"why: see ProofsZ.c_into"', '""'), z),
        'reason without a counterpart': (d, h.replace(': see ProofsZ.c_into', ''), z),
        'counterpart not in list': (d, h, z.replace('ProofsZ.c_into\n', '')),
        'transfer not in list': (d, h, z.replace('ProofsZ.a\n', '')),
        'shared not in list': (d, h, z.replace('Proofs.b\n', '')),
        'excluded in list': (d, h, z + 'Proofs.c\n'),
        'foreign name in list': (d, h, z + 'Proofs.zz\n'),
        'list without import': (d, h, z.replace('import ProofsZ\n', '')),
    }
    for name, args in cases.items():
        if not check(*args)[0]:
            bad.append(f'self-test: missed {name}')
    for b in bad:
        print(b)
    if bad:
        print('ZEROIZE HEADLINES SELF-TEST FAIL')
        return 1
    print(f'zeroize headlines self-test OK: {len(cases)} defects caught, no false positive')
    return 0


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    if sys.argv[1:]:
        print(__doc__.strip().splitlines()[-1])
        return 2
    errs, (nd, nt, ns, ne, nz) = check((LEAN / 'headline-theorems.txt').read_text(),
                                       (LEAN / 'ProofsZ' / 'Headline.lean').read_text(),
                                       (LEAN / 'headline-theorems-zeroize.txt').read_text())
    for e in errs:
        print('ZEROIZE HEADLINES FAIL:', e)
    if errs:
        return 1
    print(f'zeroize headlines: {nd} default headline theorems = {nt} transferred + {ns} shared + {ne} excluded; '
          f'lean/headline-theorems-zeroize.txt names {nz}')
    print('ZEROIZE HEADLINES OK')
    return 0


if __name__ == '__main__':
    sys.exit(main())
