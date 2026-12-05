#!/usr/bin/env python3
"""Per-cell comparison of the checkct drivers of two trees, for the cells of the 1d8b5c5 sweep present in OUT_DIR. A copy of
the earlier branch's checkct/results/expanda-x4/cmp-cells.py (for d6e352d against fa95c8f), as build-compare.sh runs it here:
`main` is b3a6444 (src/ of 481ad85, main's constant-time record), `new` is this tree (the 4-way ExpandA and
small_reduce_barrier), `nob` is this tree without small_reduce_barrier (no-barrier.patch reversed).

    CMP_A=main CMP_B=new python3 -I cmp-cells.py OUT_DIR RECORDED_SHA256 COMPARE_CODE_PY

OUT_DIR holds CMP_A/CELLDIR/TARGET.driver and CMP_B/CELLDIR/TARGET.driver (the `OUT=` copies of run-select.sh and aarch64.sh);
a cell with neither driver is skipped. RECORDED_SHA256 (may be an empty string: no check) lists earlier drivers under
`new/CELLDIR/TARGET.driver` (build-compare.sh passes ../zeroize-verify-mont-481ad85/rebuilt-driver-sha256.txt, the drivers
of 481ad85); for each cell this prints whether the two drivers have that hash. Then it compares CMP_A's and CMP_B's drivers:
byte-identical, or function by function with checkct/compare_code.py (llvm-objdump -d, addresses, long immediates, symbol
annotations and symbol hashes masked; set LLVM_OBJDUMP), listing every function that differs or exists on one side only
(demangled, with the raw Rust v0 name in brackets).

Each differing function is also compared after a second, coarser mask (DISP below: PC- and RIP-relative displacements of
fewer than five hex digits, which compare_code.py leaves unmasked, the `# 0x..` and `@ imm = #..` annotations, and every
immediate of a branch or call); a function equal under it is listed as `differs (displacement only)`, the others as
`differs (code)`. Neither is a constant-time verdict. compare_code.py is loaded without running its main(); its self-test
runs first.
"""
import hashlib
import os
import re
import subprocess
import sys

out_dir, recorded_path, cc_path = sys.argv[1:4]
# CMP_A / CMP_B: the two subdirectories of OUT_DIR to compare, and their labels.
A, B = os.environ.get('CMP_A', 'main'), os.environ.get('CMP_B', 'new')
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
CELLS = [
    ('x86_64-default', 'default', X86), ('thumbv7em', 'default', THUMB), ('riscv32imac', 'default', RISCV),
    ('x86_64-nearcore', 'nearcore', X86), ('x86_64-nearcore-novec', 'nearcore-novec', X86),
    ('x86_64-nearcore-exact', 'nearcore-exact', X86), ('x86_64-nearcore-exact-novec', 'nearcore-exact-novec', X86),
    ('x86_64-avx2', 'avx2', X86), ('x86_64-nearcore-avx2', 'nearcore-avx2', X86),
    ('aarch64-noneon', 'aarch64-noneon', A64),
    ('x86_64-default-zeroize', 'default-zeroize', X86),
    ('x86_64-nearcore-exact-novec-zeroize', 'nearcore-exact-novec-zeroize', X86),
]
PROBE_MODULES = ('probes', 'extra', 'signing', 'prepared', 'split')
recorded = {}
for line in (open(recorded_path, encoding='utf-8') if recorded_path else []):
    f = line.split()
    if len(f) == 2:
        recorded[f[1]] = f[0]

CXXFILT = os.path.join(os.path.dirname(cc['OBJDUMP']), 'llvm-cxxfilt')
if not os.path.isfile(CXXFILT):
    CXXFILT = 'c++filt'  # binutils (Rust v0 since 2.36): the toolchain on the box has no llvm-cxxfilt
_dm = {}


def demangle(name):
    """Readable name (llvm-cxxfilt next to the disassembler, which reads Rust v0 names), with the raw name if that fails."""
    if name not in _dm:
        try:
            r = subprocess.run([CXXFILT, name], capture_output=True, text=True, check=True).stdout.strip()
        except (OSError, subprocess.CalledProcessError):
            r = ''
        _dm[name] = f'{r}  [{name}]' if r and r != name else name
    return _dm[name]


DISP = [
    (re.compile(r'-?0x[0-9a-fA-F]+\(%rip\)'), 'DISP(%rip)'),
    (re.compile(r'\s*#\s*(?:0x[0-9a-fA-F]+|0xADDR)\b.*$'), ''),
    (re.compile(r'\s*@ imm = #-?(?:0x[0-9a-fA-F]+|0xADDR|\d+)'), ''),
]
BRANCH = re.compile(r'^(?:j\w*|call\w*|b|bl|blx|b\.\w+|b[a-z]{2}(?:\.w)?|b\.w|bl\.w|cbn?z|tb[nz]z|jal|jalr|c\.j\w*|beqz|bnez|'
                    r'bgez|bltz|blez|bgtz|bne|beq|blt|bge|bltu|bgeu|auipc)\b')


def coarse(lines):
    out = []
    for t in lines:
        for rx, rep in DISP:
            t = rx.sub(rep, t)
        if BRANCH.match(t):
            t = re.sub(r'#?-?(?:0x[0-9a-fA-F]+|\b\d+\b)', 'IMM', t)
        out.append(t)
    return out


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.isfile(p) else None


bad = ncells = 0
for cell, d, t in CELLS:
    old, new = f'{out_dir}/{A}/{d}/{t}.driver', f'{out_dir}/{B}/{d}/{t}.driver'
    rec = recorded.get(f'new/{d}/{t}.driver')
    so, sn = sha(old), sha(new)
    if not so and not sn:
        continue
    ncells += 1
    print(f'== {cell} ({t}, build {d})')
    if recorded:
        print(f'   recorded driver (481ad85) {rec}')
    print(f'   {A:<25} {so}  {("= recorded" if so and so == rec else "!= recorded") if recorded else ""}')
    print(f'   {B:<25} {sn}  {("= recorded" if sn and sn == rec else "!= recorded") if recorded else ""}')
    if not so or not sn:
        print('   CELL ERROR: a driver is missing')
        bad += 1
        continue
    if so == sn:
        print(f'   CELL IDENTICAL: the {A} and {B} drivers are byte-identical')
        continue
    try:
        fa, fb = cc['functions'](old), cc['functions'](new)
    except cc['BadDisassembly'] as e:
        print(f'   CELL ERROR: {e}')
        bad += 1
        continue
    nbad, only_a, only_b, diff = cc['compare_maps'](fa, fb)
    print(f'   functions {len(fa)} / {len(fb)}: identical {len(set(fa) & set(fb)) - len(diff)}, differ {len(diff)}, '
          f'only in {A} {len(only_a)}, only in {B} {len(only_b)}')
    disp = [n for n in diff if coarse(fa[n]) == coarse(fb[n])]
    code = [n for n in diff if n not in disp]
    print(f'   of the {len(diff)} that differ: {len(disp)} in displacements only, {len(code)} in code')
    for n in code:
        print(f'     differs (code): {demangle(n)}')
    for n in disp:
        print(f'     differs (displacement only): {demangle(n)}')
    for n in only_a:
        print(f'     only in {A}: {demangle(n)}')
    for n in only_b:
        print(f'     only in {B}: {demangle(n)}')
    print('   CELL CODE SAME: every function identical after masking (the bytes differ elsewhere: debug info, data)'
          if not nbad else f'   CELL CODE DIFFERS: {nbad}')
    bad += 1 if nbad else 0
print(f'CELLS DONE ({A} vs {B}): {ncells} cells, {bad} with a code difference or an error')
