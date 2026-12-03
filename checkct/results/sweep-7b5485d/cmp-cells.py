#!/usr/bin/env python3
"""Per-cell comparison of the checkct drivers of two trees (here 1d8b5c5 and 7b5485d), for every cell of the 1d8b5c5 sweep.

    python3 -I cmp-cells.py OUT_DIR RECORDED_SHA256 COMPARE_CODE_PY

OUT_DIR holds old/CELLDIR/TARGET.driver and new/CELLDIR/TARGET.driver (the `OUT=` copies of run-select.sh and aarch64.sh).
RECORDED_SHA256 is checkct/results/sweep-1d8b5c5/driver-sha256.txt, the SHA-256 of the ELFs that sweep analyzed. For each cell
this prints whether the rebuilt 1d8b5c5 driver and the 7b5485d driver have the recorded hash, whether the two are byte-identical,
and otherwise the function-by-function comparison of checkct/compare_code.py (llvm-objdump -d, addresses, long immediates,
symbol annotations and symbol hashes masked; set LLVM_OBJDUMP), with every function that differs or exists on one side only.
That comparison is not a constant-time verdict. compare_code.py is loaded without running its main(); its self-test runs first.
"""
import hashlib
import os
import sys

out_dir, recorded_path, cc_path = sys.argv[1:4]
src = open(cc_path, encoding='utf-8').read()
assert src.rstrip().endswith('main()'), 'compare_code.py no longer ends with main()'
cc = {'__name__': 'compare_code', '__file__': cc_path}
exec(compile(src.rstrip()[:-len('main()')], cc_path, 'exec'), cc)
errs = cc['self_test']()
if errs:
    print('CELLS ERROR: compare_code self-test failed:', errs)
    sys.exit(2)

X86, THUMB, RISCV, A64 = ('x86_64-unknown-linux-gnu', 'thumbv7em-none-eabihf', 'riscv32imac-unknown-none-elf',
                         'aarch64-unknown-linux-gnu')
# (sweep cell as named in driver-sha256.txt, OUT directory of the build, target)
CELLS = [
    ('x86_64-default', 'default', X86), ('thumbv7em', 'default', THUMB), ('riscv32imac', 'default', RISCV),
    ('x86_64-nearcore', 'nearcore', X86), ('x86_64-nearcore-novec', 'nearcore-novec', X86),
    ('x86_64-nearcore-exact', 'nearcore-exact', X86), ('x86_64-nearcore-exact-novec', 'nearcore-exact-novec', X86),
    ('x86_64-avx2', 'avx2', X86), ('x86_64-nearcore-avx2', 'nearcore-avx2', X86),
    ('aarch64-noneon', 'aarch64-noneon', A64),
    ('x86_64-default-zeroize', 'default-zeroize', X86),
    ('x86_64-nearcore-exact-novec-zeroize', 'nearcore-exact-novec-zeroize', X86),
]
recorded = {}
for line in open(recorded_path, encoding='utf-8'):
    f = line.split()
    if len(f) == 2:
        recorded[f[1]] = f[0]


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.isfile(p) else None


bad = 0
for cell, d, t in CELLS:
    old, new = f'{out_dir}/old/{d}/{t}.driver', f'{out_dir}/new/{d}/{t}.driver'
    rec = recorded.get(f'{cell}/{t}.driver')
    so, sn = sha(old), sha(new)
    print(f'== {cell} ({t}, build {d})')
    print(f'   recorded 1d8b5c5 sweep ELF {rec}')
    print(f'   rebuilt 1d8b5c5            {so}  {"= recorded" if so and so == rec else "!= recorded"}')
    print(f'   7b5485d                    {sn}  {"= recorded" if sn and sn == rec else "!= recorded"}')
    if not so or not sn:
        print('   CELL ERROR: a driver is missing')
        bad += 1
        continue
    if so == sn:
        print('   CELL IDENTICAL: the 1d8b5c5 and 7b5485d drivers are byte-identical')
        continue
    try:
        fa, fb = cc['functions'](old), cc['functions'](new)
    except cc['BadDisassembly'] as e:
        print(f'   CELL ERROR: {e}')
        bad += 1
        continue
    nbad, only_a, only_b, diff = cc['compare_maps'](fa, fb)
    print(f'   functions {len(fa)} / {len(fb)}: identical {len(set(fa) & set(fb)) - len(diff)}, differ {len(diff)}, '
          f'only in 1d8b5c5 {len(only_a)}, only in 7b5485d {len(only_b)}')
    for n in diff:
        print(f'     differs: {n}')
    for n in only_a:
        print(f'     only in 1d8b5c5: {n}')
    for n in only_b:
        print(f'     only in 7b5485d: {n}')
    print('   CELL CODE SAME: every function identical after masking (the bytes differ elsewhere: debug info, data)'
          if not nbad else f'   CELL CODE DIFFERS: {nbad}')
    bad += 1 if nbad else 0
print(f'CELLS DONE: {len(CELLS)} cells, {bad} with a code difference or an error')
