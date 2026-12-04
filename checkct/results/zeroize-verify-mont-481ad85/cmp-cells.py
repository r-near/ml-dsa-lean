#!/usr/bin/env python3
"""Per-cell comparison of the checkct drivers of two trees (here c53ee71's src/ and 481ad85's), for every cell of the 1d8b5c5 sweep.

    python3 -I cmp-cells.py OUT_DIR COMPARE_CODE_PY

A copy of ../verify-mont-fa5df5c/cmp-cells.py (itself a copy of ../sweep-7b5485d/cmp-cells.py) without the check against the 1d8b5c5 hashes (the two trees here have the driver of
c53ee71, with the zeroize probes of ../zeroize-probes-40a875f/, so no driver can have a hash that sweep recorded) and with
the labels changed. OUT_DIR holds old/CELLDIR/TARGET.driver and new/CELLDIR/TARGET.driver (the `OUT=` copies of
run-select.sh and aarch64.sh). For each cell this prints whether the two drivers are byte-identical, and otherwise the
function-by-function comparison of checkct/compare_code.py (llvm-objdump -d, addresses, long immediates, symbol annotations
and symbol hashes masked; set LLVM_OBJDUMP), with every function that differs or exists on one side only. That comparison is
not a constant-time verdict. compare_code.py is loaded without running its main(); its self-test runs first.
"""
import hashlib
import os
import sys

out_dir, cc_path = sys.argv[1:3]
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
# (sweep cell, OUT directory of the build, target)
CELLS = [
    ('x86_64-default', 'default', X86), ('thumbv7em', 'default', THUMB), ('riscv32imac', 'default', RISCV),
    ('x86_64-nearcore', 'nearcore', X86), ('x86_64-nearcore-novec', 'nearcore-novec', X86),
    ('x86_64-nearcore-exact', 'nearcore-exact', X86), ('x86_64-nearcore-exact-novec', 'nearcore-exact-novec', X86),
    ('x86_64-avx2', 'avx2', X86), ('x86_64-nearcore-avx2', 'nearcore-avx2', X86),
    ('aarch64-noneon', 'aarch64-noneon', A64),
    ('x86_64-default-zeroize', 'default-zeroize', X86),
    ('x86_64-nearcore-exact-novec-zeroize', 'nearcore-exact-novec-zeroize', X86),
]


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.isfile(p) else None


bad = 0
for cell, d, t in CELLS:
    old, new = f'{out_dir}/old/{d}/{t}.driver', f'{out_dir}/new/{d}/{t}.driver'
    so, sn = sha(old), sha(new)
    print(f'== {cell} ({t}, build {d})')
    print(f'   c53ee71 {so}')
    print(f'   481ad85 {sn}')
    if not so or not sn:
        print('   CELL ERROR: a driver is missing')
        bad += 1
        continue
    if so == sn:
        print('   CELL IDENTICAL: the c53ee71 and 481ad85 drivers are byte-identical')
        continue
    try:
        fa, fb = cc['functions'](old), cc['functions'](new)
    except cc['BadDisassembly'] as e:
        print(f'   CELL ERROR: {e}')
        bad += 1
        continue
    nbad, only_a, only_b, diff = cc['compare_maps'](fa, fb)
    print(f'   functions {len(fa)} / {len(fb)}: identical {len(set(fa) & set(fb)) - len(diff)}, differ {len(diff)}, '
          f'only in c53ee71 {len(only_a)}, only in 481ad85 {len(only_b)}')
    for n in diff:
        print(f'     differs: {n}')
    for n in only_a:
        print(f'     only in c53ee71: {n}')
    for n in only_b:
        print(f'     only in 481ad85: {n}')
    print('   CELL CODE SAME: every function identical after masking (the bytes differ elsewhere: debug info, data)'
          if not nbad else f'   CELL CODE DIFFERS: {nbad}')
    bad += 1 if nbad else 0
print(f'CELLS DONE: {len(CELLS)} cells, {bad} with a code difference or an error')
