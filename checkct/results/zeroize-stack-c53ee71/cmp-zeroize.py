#!/usr/bin/env python3
"""Function-by-function comparison of the zeroize drivers of b53758e and of this tree (c53ee71: the optimization barrier in
every wipe of src/wipe.rs and in Shake::wipe), for the three x86_64 zeroize builds.

    python3 -I cmp-zeroize.py OUT_DIR COMPARE_CODE_PY

OUT_DIR holds bz/CELLDIR/TARGET.driver (src/ of b53758e, made with to-b53758e.patch) and new/CELLDIR/TARGET.driver (this
tree), the `OUT=` copies of run-select.sh. For each build this prints whether the b53758e driver has the hash recorded in
../zeroize-stack-b53758e (the cells' and sib-cause.log's ELFs), and the comparison of checkct/compare_code.py (llvm-objdump
-d, addresses, long immediates, symbol annotations and symbol hashes masked; set LLVM_OBJDUMP) with every function that
differs or exists on one side only. That comparison is not a constant-time verdict. compare_code.py is loaded without
running its main(); its self-test runs first.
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
    print('ZEROIZE ERROR: compare_code self-test failed:', errs)
    sys.exit(2)

X86 = 'x86_64-unknown-linux-gnu'
# (build, the b53758e ELF recorded in ../zeroize-stack-b53758e and where)
BUILDS = [
    ('default-zeroize', 'f43432860723d7175d966052effd33f2d11a43dd1906490d6f2800d7b9b36705', 'driver-sha256.txt (the cell)'),
    ('nearcore-exact-zeroize', '6844054ef68c97e25e79fa226be0b053ec129aaa49f97dd7843b3cc27eb48f23', 'sib-cause.log, section 2'),
    ('nearcore-exact-novec-zeroize', '600940e121a613bf0e6aa7a248d63802cad636952ead58f6ea3b97013642d7fe',
     'driver-sha256.txt (the cell)'),
]


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.isfile(p) else None


bad = 0
for d, rec, where in BUILDS:
    old, new = f'{out_dir}/bz/{d}/{X86}.driver', f'{out_dir}/new/{d}/{X86}.driver'
    so, sn = sha(old), sha(new)
    print(f'== {d}')
    print(f'   b53758e driver   {so}  {"= recorded (" + where + ")" if so == rec else "!= recorded " + rec}')
    print(f'   this tree        {sn}')
    if not so or not sn:
        print('   ZEROIZE ERROR: a driver is missing')
        bad += 1
        continue
    if so != rec:
        bad += 1
    try:
        fa, fb = cc['functions'](old), cc['functions'](new)
    except cc['BadDisassembly'] as e:
        print(f'   ZEROIZE ERROR: {e}')
        bad += 1
        continue
    nbad, only_a, only_b, diff = cc['compare_maps'](fa, fb)
    print(f'   functions {len(fa)} / {len(fb)}: identical {len(set(fa) & set(fb)) - len(diff)}, differ {len(diff)}, '
          f'only in b53758e {len(only_a)}, only in this tree {len(only_b)}')
    for n in diff:
        print(f'     differs: {n}')
    for n in only_a:
        print(f'     only in b53758e: {n}')
    for n in only_b:
        print(f'     only in this tree: {n}')
print(f'ZEROIZE DONE: {len(BUILDS)} builds, {bad} with a b53758e driver that is not the recorded one or an error')
