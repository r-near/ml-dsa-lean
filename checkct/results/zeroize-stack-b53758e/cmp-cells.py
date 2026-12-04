#!/usr/bin/env python3
"""Per-cell comparison of the checkct drivers of the 7b5485d tree (made from this one with to-7b5485d.patch and checked
against ../sweep-7b5485d/inputs-7b5485d.sha256) and of this tree (src/ of b53758e, the driver of HEAD plus the driver change
of this directory), for every cell of the 1d8b5c5 sweep. Adapted from ../zeroize-probes-40a875f/cmp-cells.py: "HEAD" there
is the 7b5485d tree here, and the labels say so.

    python3 -I cmp-cells.py OUT_DIR RECORDED_SHA256 COMPARE_CODE_PY

OUT_DIR holds old/CELLDIR/TARGET.driver (7b5485d) and new/CELLDIR/TARGET.driver (this tree), the `OUT=` copies of
run-select.sh and aarch64.sh. RECORDED_SHA256 is ../sweep-7b5485d/rebuilt-driver-sha256.txt, the SHA-256 of the 7b5485d
drivers that the 7b5485d job built (its `new/CELLDIR/TARGET.driver` lines). For each cell this prints whether the 7b5485d
driver and this tree's driver have the recorded hash, whether the two are byte-identical, and otherwise the
function-by-function comparison of checkct/compare_code.py (llvm-objdump -d, addresses, long immediates, symbol annotations
and symbol hashes masked; set LLVM_OBJDUMP), with every function that differs or exists on one side only. That comparison is
not a constant-time verdict. compare_code.py is loaded without running its main(); its self-test runs first.

A default-build cell passes when every function is identical. A zeroize cell is listed for the record only: src/ changed
under `cfg(feature = "zeroize")` and the driver gained probes, so its code is expected to differ, and those cells are rerun.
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
# (sweep cell, OUT directory of the build, target, zeroize cell?)
CELLS = [
    ('x86_64-default', 'default', X86, False), ('thumbv7em', 'default', THUMB, False),
    ('riscv32imac', 'default', RISCV, False), ('x86_64-nearcore', 'nearcore', X86, False),
    ('x86_64-nearcore-novec', 'nearcore-novec', X86, False), ('x86_64-nearcore-exact', 'nearcore-exact', X86, False),
    ('x86_64-nearcore-exact-novec', 'nearcore-exact-novec', X86, False), ('x86_64-avx2', 'avx2', X86, False),
    ('x86_64-nearcore-avx2', 'nearcore-avx2', X86, False), ('aarch64-noneon', 'aarch64-noneon', A64, False),
    ('x86_64-default-zeroize', 'default-zeroize', X86, True),
    ('x86_64-nearcore-exact-novec-zeroize', 'nearcore-exact-novec-zeroize', X86, True),
]
recorded = {}
for line in open(recorded_path, encoding='utf-8'):
    f = line.split()
    if len(f) == 2 and f[1].startswith('new/'):
        recorded[f[1][len('new/'):]] = f[0]


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.isfile(p) else None


bad = 0
for cell, d, t, zeroize in CELLS:
    old, new = f'{out_dir}/old/{d}/{t}.driver', f'{out_dir}/new/{d}/{t}.driver'
    rec = recorded.get(f'{d}/{t}.driver')
    so, sn = sha(old), sha(new)
    print(f'== {cell} ({t}, build {d}{", zeroize" if zeroize else ""})')
    print(f'   recorded 7b5485d driver    {rec}')
    print(f'   7b5485d tree               {so}  {"= recorded" if so and so == rec else "!= recorded"}')
    print(f'   this tree                  {sn}  {"= recorded" if sn and sn == rec else "!= recorded"}')
    if not so or not sn:
        print('   CELL ERROR: a driver is missing')
        bad += 1
        continue
    if so != rec:
        print('   CELL ERROR: the 7b5485d tree\'s driver is not the recorded 7b5485d driver')
        bad += 1
    if so == sn:
        print('   CELL IDENTICAL: the 7b5485d and this tree\'s drivers are byte-identical')
        continue
    try:
        fa, fb = cc['functions'](old), cc['functions'](new)
    except cc['BadDisassembly'] as e:
        print(f'   CELL ERROR: {e}')
        bad += 1
        continue
    nbad, only_a, only_b, diff = cc['compare_maps'](fa, fb)
    print(f'   functions {len(fa)} / {len(fb)}: identical {len(set(fa) & set(fb)) - len(diff)}, differ {len(diff)}, '
          f'only in 7b5485d {len(only_a)}, only in this tree {len(only_b)}')
    for n in diff:
        print(f'     differs: {n}')
    for n in only_a:
        print(f'     only in 7b5485d: {n}')
    for n in only_b:
        print(f'     only in this tree: {n}')
    if zeroize:
        ok = not diff and not only_a
        print('   CELL COMMON CODE SAME: every function of the 7b5485d driver is in this tree\'s, identical after masking; '
              f'{len(only_b)} added' if ok else f'   CELL COMMON CODE DIFFERS: {len(diff)} differ, {len(only_a)} gone')
    else:
        ok = not nbad
        print('   CELL CODE SAME: every function identical after masking (the bytes differ elsewhere: debug info, data)'
              if ok else f'   CELL CODE DIFFERS: {nbad}')
    bad += 0 if ok else 1
print(f'CELLS DONE: {len(CELLS)} cells, {bad} with a code difference or an error')
