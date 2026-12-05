#!/usr/bin/env python3
"""Which probes reach code that differs between two trees' drivers (build-compare.sh runs it for main against new).

    LLVM_OBJDUMP=... python3 -I probe-reach.py OUT_DIR A B [CELLDIR ...]

OUT_DIR holds A/CELLDIR/TARGET.driver and B/CELLDIR/TARGET.driver. For each cell present on both sides, every function is
disassembled (`llvm-objdump -d`) and compared with checkct/compare_code.py's masking (its parse_disassembly, loaded from the
checkct/ directory next to this file's repository root or from COMPARE_CODE_PY). The call graph is read from the symbol
annotations of the unmasked listing: an edge from F to G for every `<G>` or `<G+off>` operand annotation in F's body (direct
calls, tail jumps, and address loads of a function that llvm-objdump symbolizes). A probe is a function named
`driver::MODULE::NAME` with MODULE one of the driver's probe modules (or `driver::keygen::zeroize_probes::NAME`, the
module of the whole_pk_from_sk_* probes). For each probe on either side, its reachable set is the
closure from it on that side. The probe is

  SAME     if the two reachable sets have the same names and every function in them has the same masked code, or
  CHANGED  otherwise, with the functions that differ, or are reachable on one side only.

Only the probes that are CHANGED have to be rerun for a verdict on B's code; the others analyze the same masked instruction
streams (BINSEC starts at the probe and follows calls). Limits: an indirect call whose target llvm-objdump does not annotate
is not followed (the driver has no function pointers on the probe paths it checks: a probe whose reach changes without one
is still caught when its own body changes), and the masked comparison is not a constant-time verdict (compare_code.py's
docstring). Lines starting `CELL REACH` summarize each cell.

Guards against a silent SAME (each is a `REACH ERROR`, exit 2): a cell with fewer than MIN_PROBES probe functions (the
demangling or the name pattern failed), a call graph with fewer than MIN_EDGES edges (the annotations were not parsed), and
a probe that reaches nothing beyond itself in a side where it has calls. A function with no instructions on both sides (an
alias whose body is under another label) counts as CHANGED, not SAME.
"""
import os
import re
import subprocess
import sys

out_dir, A, B = sys.argv[1:4]
only = sys.argv[4:]
here = os.path.dirname(os.path.abspath(__file__))
cc_path = os.environ.get('COMPARE_CODE_PY') or os.path.join(here, '..', '..', 'compare_code.py')
src = open(cc_path, encoding='utf-8').read()
assert src.rstrip().endswith('main()'), 'compare_code.py no longer ends with main()'
cc = {'__name__': 'compare_code', '__file__': cc_path}
exec(compile(src.rstrip()[:-len('main()')], cc_path, 'exec'), cc)
errs = cc['self_test']()
if errs:
    print('REACH ERROR: compare_code self-test failed:', errs)
    sys.exit(2)
OD = cc['OBJDUMP']
# The demangler: llvm-cxxfilt next to the disassembler if the toolchain has it, else binutils' c++filt (Rust v0 since 2.36).
CXXFILT = os.path.join(os.path.dirname(OD), 'llvm-cxxfilt')
if not os.path.isfile(CXXFILT):
    CXXFILT = 'c++filt'
HASH, LABEL = cc['HASH'], cc['LABEL']
REF = re.compile(r'<([^<>+]+)(?:\+0x[0-9a-f]+)?>')
PROBE_MODULES = ('probes', 'extra', 'signing', 'prepared', 'split', 'zeroize_probes')
CELLS = [('x86_64-default', 'default', 'x86_64-unknown-linux-gnu'), ('thumbv7em', 'default', 'thumbv7em-none-eabihf'),
         ('riscv32imac', 'default', 'riscv32imac-unknown-none-elf')] + [
    (f'x86_64-{d}', d, 'x86_64-unknown-linux-gnu') for d in (
        'nearcore', 'nearcore-novec', 'nearcore-exact', 'nearcore-exact-novec', 'avx2', 'nearcore-avx2', 'default-zeroize',
        'nearcore-exact-novec-zeroize')] + [('aarch64-noneon', 'aarch64-noneon', 'aarch64-unknown-linux-gnu')]


def demangle_all(names):
    names = sorted(names)
    r = subprocess.run([CXXFILT], input='\n'.join(names) + '\n', capture_output=True, text=True, check=True).stdout.split('\n')
    return {n: re.sub(r'\[[0-9a-f]+\]', '', d.strip()) for n, d in zip(names, r)}


def load(path):
    out = subprocess.run([OD, '-d', '--no-show-raw-insn', path], capture_output=True, text=True, check=True).stdout
    fns = cc['parse_disassembly'](out, path)
    cc['validate'](fns, path)
    edges, cur = {}, None
    for line in out.split('\n'):
        m = LABEL.match(line)
        if m:
            cur = HASH.sub('', m.group(2))
            edges.setdefault(cur, set())
            continue
        if cur is not None and re.match(r'^\s*[0-9a-f]+:', line):
            for g in REF.findall(line):
                g = HASH.sub('', g)
                if g != cur:
                    edges[cur].add(g)
    edges = {f: {g for g in gs if g in fns} for f, gs in edges.items()}
    return fns, edges


def reach(edges, root):
    seen, todo = {root}, [root]
    while todo:
        for g in edges.get(todo.pop(), ()):
            if g not in seen:
                seen.add(g)
                todo.append(g)
    return seen


MIN_PROBES, MIN_EDGES = 100, 300
total_changed = 0
fatal = 0
for cell, d, t in CELLS:
    if only and d not in only:
        continue
    pa, pb = f'{out_dir}/{A}/{d}/{t}.driver', f'{out_dir}/{B}/{d}/{t}.driver'
    if not (os.path.isfile(pa) and os.path.isfile(pb)):
        continue
    fa, ea = load(pa)
    fb, eb = load(pb)
    dm = demangle_all(set(fa) | set(fb))
    probes = sorted({n for n in set(fa) | set(fb)
                     if re.fullmatch(r'driver::(?:keygen::)?(%s)::\w+' % '|'.join(PROBE_MODULES), dm[n])}, key=lambda n: dm[n])
    na, nb = sum(map(len, ea.values())), sum(map(len, eb.values()))
    print(f'== {cell} ({t}, build {d}): {len(probes)} probe functions; call-graph edges {na} ({A}) / {nb} ({B})')
    if len(probes) < MIN_PROBES or min(na, nb) < MIN_EDGES:
        print(f'REACH ERROR {cell}: too few probe functions or call-graph edges')
        fatal += 1
        continue
    changed = []
    for p in probes:
        ra = reach(ea, p) if p in fa else set()
        rb = reach(eb, p) if p in fb else set()
        why = []
        if not ra or not rb:
            why.append(f'probe only in {A if ra else B}')
        else:
            why += [f'differs: {dm[n]}' for n in sorted(ra & rb, key=lambda n: dm[n]) if fa[n] != fb[n]]
            why += [f'no instructions under this label (alias?): {dm[n]}' for n in sorted(ra & rb, key=lambda n: dm[n])
                    if not fa[n] and not fb[n]]
            why += [f'reached only in {A}: {dm[n]}' for n in sorted(ra - rb, key=lambda n: dm[n])]
            why += [f'reached only in {B}: {dm[n]}' for n in sorted(rb - ra, key=lambda n: dm[n])]
        name = dm[p].split('::', 1)[1].replace('keygen::zeroize_probes', 'zeroize_probes')
        for side, fns, ed, r in ((A, fa, ea, ra), (B, fb, eb, rb)):
            if r == {p} and any(re.match(r'(callq?|blx?|jal)\b', i) for i in fns.get(p, [])):
                print(f'REACH ERROR {cell}: {name} has calls in {side} but no edges')
                fatal += 1
        if why:
            changed.append(name)
            print(f'   CHANGED {name} (reaches {len(ra)} / {len(rb)} functions)')
            for w in why:
                print(f'      {w}')
        else:
            print(f'   SAME    {name} (reaches {len(ra)} functions, all identical after masking)')
    total_changed += len(changed)
    print(f'CELL REACH {cell}: {len(probes)} probe functions, {len(probes) - len(changed)} SAME, {len(changed)} CHANGED: '
          + ' '.join(n.split('::')[-1] for n in changed))
print(f'REACH DONE: {total_changed} changed probe functions in all; {fatal} errors')
sys.exit(2 if fatal else 0)
