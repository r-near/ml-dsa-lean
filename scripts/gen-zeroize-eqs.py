#!/usr/bin/env python3
"""Generate the congruence half of the proof that the `zeroize` build computes what the default build computes.

Usage: python3 -I scripts/gen-zeroize-eqs.py [--check] [--list]

Reads lean/Impl/Funs.lean (default build) and lean/ImplZ/Funs.lean (`zeroize` build) and pairs every definition of ImplZ
with the definition of Impl it stands for: the same name, except that the functions of src/api.rs live in `api_raw` in the
zeroize build (`ImplZ.api_raw.f` stands for `Impl.api.f`), and that the wrappers and shims of src/api_cleared.rs
(`ImplZ.api.f`, `ImplZ.api.shims.f`) stand for `Impl.api.f` too. For each pair it writes one theorem

    theorem ZEq.<name> : @ImplZ.<name> = @Impl.<counterpart>

into lean/ProofsZ/Eq/Gen<k>.lean when the two bodies are the same text up to layout, the namespace of the types and the
`api_raw` names (the proof unfolds both, rewrites every ImplZ function the body calls by its own ZEq theorem, and closes
by `rfl`), or for a wrapper or shim (unfold the ImplZ side only). Every other definition of ImplZ, the ones the
`zeroize` feature changes or adds, needs a theorem written by hand, in lean/ProofsZ/Eq/Man<k>.lean: this script lists
them (--list) with the level k their file must have, and --check fails if one is missing or in the wrong file.

Levels: a definition's theorem can only be proved after those of the functions it calls, and the generated and the
hand-written theorems call each other, so they are layered: Gen0, Man1, Gen1, Man2, ... Gen<k> imports Man<k> (k >= 1) or
nothing but the two extractions (k = 0); Man<k> imports Gen<k-1>. A generated theorem goes into the Gen file of the largest
level of its callees; a hand-written one into the first Man file after the Gen files of its generated callees (a
hand-written callee may be in the same Man file, above it). lean/ProofsZ/Eq.lean imports the last layer. The definitions
the zeroize build adds (the wipes, the `_into` variants) have no Impl counterpart; their theorems (`wipe x = ok 0`, the
`_into` equalities) go into the Man file of their level like the others.

Lean checks every theorem; this script only decides which proof to try, so a wrong guess fails the build, never the claim.
"""
import argparse
import re
import sys
from pathlib import Path

repo = Path(__file__).resolve().parent.parent
LEAN = repo / 'lean'
OUT = LEAN / 'ProofsZ' / 'Eq'

_DECL = re.compile(r'(?m)^(?:@\[[^\n]*\]\s*)?(?:divergent )?def ([\w.]+)')
_IDENT = re.compile(r"[A-Za-z_][\w.']*")


def blocks(path):
    """{name: (body without doc comments, normalized for comparison)} in file order."""
    text = path.read_text(encoding='utf-8')
    out = {}
    for part in re.split(r'(?m)^(?=/-- )', text):
        m = _DECL.search(part)
        if not m:
            continue
        body = part[m.start():]
        body = re.sub(r'(?m)^end (Impl|ImplZ)\s*$', '', body)
        out[m.group(1)] = body
    return out


def normal(body, z):
    if z:
        body = body.replace('api_raw.', 'api.')
        body = re.sub(r'\bImpl\.', '', body)  # the zeroize build names the shared types Impl.<type>
    return ' '.join(body.split())


def counterpart(name, impl):
    """(Impl name, kind) for an ImplZ definition: kind 'same' (same body expected), 'alias' (wrapper or shim), or None."""
    if name.startswith('api_raw.'):
        m = 'api.' + name[len('api_raw.'):]
        return (m, 'same') if m in impl else (None, None)
    if name.startswith('api.shims.'):
        m = 'api.' + name[len('api.shims.'):]
        return (m, 'alias') if m in impl else (None, None)
    if name.startswith('api.'):
        return (name, 'alias') if name in impl else (None, None)
    return (name, 'same') if name in impl else (None, None)


def analyze():
    impl = blocks(LEAN / 'Impl/Funs.lean')
    z = blocks(LEAN / 'ImplZ/Funs.lean')
    names = list(z)
    info = {}
    for n in names:
        body = z[n]
        head_end = body.find(':=')
        deps = []
        for tok in _IDENT.findall(body[head_end:] if head_end >= 0 else body):
            tok = tok.rstrip('.')
            if tok in z and tok != n and tok not in deps:
                deps.append(tok)
        m, kind = counterpart(n, impl)
        if kind == 'same' and normal(body, True) != normal(impl[m], False):
            kind = 'manual'
        elif kind is None:
            kind = 'manual'
        info[n] = dict(impl=m, kind=kind, deps=deps)
    level = {}
    for n in names:  # Aeneas writes definitions in dependency order
        deps = info[n]['deps']
        if info[n]['kind'] == 'manual':
            # After the generated theorems of its callees (Gen<j> comes before Man<j+1>); a hand-written callee may be in the
            # same Man file, above it.
            level[n] = max([level[d] + (info[d]['kind'] != 'manual') for d in deps] + [1])
        else:
            level[n] = max([level[d] for d in deps], default=0)
    return names, info, level


def theorem(n, i):
    zq, iq = f'ImplZ.{n}', f'Impl.{i["impl"]}'
    lines = [f'theorem ZEq.{n} : @{zq} = @{iq} := by']
    if i['kind'] == 'same':
        lines.append(f'  delta {zq} {iq}')
    else:
        lines.append(f'  delta {zq}')
    if i['deps']:
        lines.append('  rw [' + ', '.join(f'ZEq.{d}' for d in i['deps']) + ']')
    lines.append('  all_goals rfl')  # `rw` closes most goals itself (by `rfl`)
    return '\n'.join(lines) + '\n'


HEADER = '''-- THIS FILE IS GENERATED by scripts/gen-zeroize-eqs.py; do not edit by hand.
{imports}
/-! Congruence layer {k} of the zeroize build: each definition of ImplZ whose body is the text of its Impl counterpart (or
that only calls it: the wrappers and shims of `src/api_cleared.rs`), proved equal to it. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
-- `rw` usually closes the goal itself; the `all_goals rfl` after it is for the goals it leaves.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

'''


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true', help='fail if the generated files are not up to date')
    ap.add_argument('--list', action='store_true', help='list the definitions that need a hand-written theorem')
    ap.add_argument('--only', help='development aid: only the definitions NAME (an ImplZ name) depends on')
    a = ap.parse_args()
    names, info, level = analyze()
    if a.only:
        keep, todo = set(), [a.only]
        while todo:
            n = todo.pop()
            if n not in keep:
                keep.add(n)
                todo += info[n]['deps']
        names = [n for n in names if n in keep]
    manual = [n for n in names if info[n]['kind'] == 'manual']
    # The hand-written theorems the generated proofs rewrite with: `ZEq.<n> : @ImplZ.<n> = @Impl.<counterpart>` for every
    # hand-written definition that a generated one calls. The other hand-written definitions (the loops whose shape the
    # feature changes, the wipes, the `_into` variants) get whatever theorems their callers' proofs need.
    required = [n for n in manual if any(n in info[g]['deps'] for g in names if info[g]['kind'] != 'manual')]
    if a.only and info[a.only]['kind'] == 'manual' and a.only not in required:
        required.append(a.only)
    top = max([level[n] for n in names], default=0)
    if a.list:
        for n in manual:
            print(f'Man{level[n]}  {n}  (Impl: {info[n]["impl"]}){"  REQUIRED" if n in required else ""}')
        return 0
    files = {}
    for k in range(top + 1):
        imports = ['import ImplZ', 'import Impl'] if k == 0 else [f'import ProofsZ.Eq.Man{k}']
        files[f'Gen{k}.lean'] = HEADER.format(imports='\n'.join(imports), k=k) + ''.join(
            theorem(n, info[n]) + '\n' for n in names if info[n]['kind'] != 'manual' and level[n] == k)
    files['../Eq.lean'] = (f'-- THIS FILE IS GENERATED by scripts/gen-zeroize-eqs.py; do not edit by hand.\n'
                           f'import ProofsZ.Eq.Gen{top}\n')
    problems = []
    # Every hand-written theorem must be in the Man file of its level.
    for n in required:
        want = OUT / f'Man{level[n]}.lean'
        pat = re.compile(r'(?m)^(?:@\[[^\]]*\]\s*)?theorem ZEq\.' + re.escape(n) + r'\b')
        if not want.exists() or not pat.search(want.read_text(encoding='utf-8')):
            problems.append(f'no theorem ZEq.{n} in {want.relative_to(repo)}')
    for k in range(1, top + 1):
        f = OUT / f'Man{k}.lean'
        if f.exists() and f'import ProofsZ.Eq.Gen{k - 1}' not in f.read_text(encoding='utf-8'):
            problems.append(f'{f.relative_to(repo)} must import ProofsZ.Eq.Gen{k - 1}')
    for name, text in files.items():
        path = (OUT / name).resolve()
        if a.check:
            if not path.exists() or path.read_text(encoding='utf-8') != text:
                problems.append(f'{path.relative_to(repo)} is not up to date: run scripts/gen-zeroize-eqs.py')
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding='utf-8')
    for p in problems:
        print('ZEROIZE EQS:', p, file=sys.stderr)
    print(f'{len(names)} definitions: {len(names) - len(manual)} generated, {len(manual)} hand-written, levels 0..{top}')
    return 1 if (problems and a.check) else 0


if __name__ == '__main__':
    sys.exit(main())
