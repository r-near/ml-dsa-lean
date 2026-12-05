#!/usr/bin/env python3
"""Conditional branches in the functions of a RISC-V driver whose names match REGEX (a reading aid for selects that LLVM
lowered to branches; not a verdict). For each function: the number of conditional branches, how many skip exactly one
instruction or have the shape `add X, v, c1; bltu X, y, L; add X, v, c2` (both shapes of a select that LLVM lowered to a
branch; counted as `select`), and with -v every conditional branch with the
instruction before it and after it.

    python3 -I skip-branches.py OBJDUMP DRIVER REGEX [-v]
"""
import re, subprocess, sys
od, drv, rx = sys.argv[1], sys.argv[2], re.compile(sys.argv[3])
verbose = '-v' in sys.argv[4:]
out = subprocess.run([od, '-d', '--no-show-raw-insn', drv], capture_output=True, text=True, check=True).stdout
fn, insns, res = None, [], {}
def flush():
    if fn and rx.search(fn):
        n = c = 0
        lines = []
        for i, (a, t) in enumerate(insns):
            m = re.match(r'(b(?:ltu|geu|lt|ge|eq|ne)z?)\s+.*0x([0-9a-f]+)\s*<', t)
            if not m:
                continue
            c += 1
            skip = i + 2 < len(insns) and int(m.group(2), 16) == insns[i + 2][0]
            # The shape of small_reduce's select lowered to a branch: `add X, v, c1; bltu X, y, L; add X, v, c2`.
            pa = re.match(r'add\s+(\w+),\s*(\w+),', insns[i - 1][1]) if i else None
            na = re.match(r'add\s+(\w+),\s*(\w+),', insns[i + 1][1]) if i + 1 < len(insns) else None
            reg = re.match(r'b\w+\s+(\w+),', t)
            sel = bool(pa and na and reg and pa.group(1) == na.group(1) == reg.group(1) and pa.group(2) == na.group(2))
            skip = skip or sel
            n += skip
            prev = insns[i - 1][1] if i else ''
            nxt = insns[i + 1][1] if i + 1 < len(insns) else ''
            lines.append(f'      {a:#08x} {re.sub(r" <.*", "", t):<28} after: {prev:<24} next: {nxt}{"  [select]" if skip else ""}')
        res[fn] = (n, c, len(insns), lines)
for line in out.splitlines():
    m = re.match(r'^([0-9a-f]+) <(.*)>:$', line)
    if m:
        flush(); fn, insns = m.group(2), []
        continue
    m = re.match(r'^\s*([0-9a-f]+):\s+(.*)$', line)
    if m and fn:
        insns.append((int(m.group(1), 16), m.group(2).strip()))
flush()
for f, (n, c, l, lines) in sorted(res.items()):
    print(f'{c:3d} conditional branches, {n} select, in {l:5d} instructions: {re.sub(r"Cs[0-9A-Za-z]+_", "C", f)}')
    if verbose:
        print('\n'.join(lines))
