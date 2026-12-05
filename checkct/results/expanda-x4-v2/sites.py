#!/usr/bin/env python3
"""Compare where the non-secure probes of two verdict tables stop (checkct/verdicts-tsv.py format: probe, verdict, leaks,
instructions, checks, sites). checkct/sweep-compare.py compares verdicts and counts only; a probe can keep its verdict while
its leak or cut moves. For every probe that is not `secure` in either table, this prints both verdicts and the site lists
with the addresses and the build-directory hashes taken out (kind, instruction, source line, function), and SAME, LINES
(the same kinds, instructions, files and functions; only source line numbers differ, as when lines were added above) or
MOVED.

    python3 -I sites.py BASE.verdicts.tsv NEW.verdicts.tsv [MORE_NEW.verdicts.tsv ...]

Later NEW tables override earlier ones per probe (a rerun's rows replace the cell's). Tables of the other targets
(thumbv7em, riscv32imac, AArch64) have no site column: for them this compares verdicts only.
"""
import re
import sys


def load(path):
    rows = {}
    for line in open(path, encoding='utf-8'):
        f = line.rstrip('\n').split('\t')
        if len(f) >= 2 and f[0]:
            # x86_64 tables end with the sites; the others (verdicts-tsv.py without unknowns.py) end with the memory
            # check counts instead, and have no sites to compare.
            site = f[5] if len(f) > 5 and not re.fullmatch(r'\d+/\d+', f[5]) else ''
            rows[f[0]] = (f[1], site)
    return rows


def norm(sites):
    out = []
    for s in sites.split(';'):
        s = s.strip()
        if not s:
            continue
        s = re.sub(r'\b0x[0-9a-f]+\b', '', s)
        s = re.sub(r'\S*/out/(\S+)', r'<build>/\1', s)
        s = re.sub(r'::<([^>]*)>', r'<\1>', s)
        out.append(' '.join(s.split()))
    return sorted(set(out))


base = load(sys.argv[1])
new = {}
for p in sys.argv[2:]:
    new.update(load(p))
n = moved = 0
for probe in sorted(set(base) | set(new)):
    bv, bs = base.get(probe, ('-', ''))
    nv, ns = new.get(probe, ('-', ''))
    if bv == 'secure' and nv == 'secure':
        continue
    n += 1
    a, b = norm(bs), norm(ns)
    same = a == b and bv == nv
    lines = not same and bv == nv and [re.sub(r':\d+', ':N', x) for x in a] == [re.sub(r':\d+', ':N', x) for x in b]
    moved += not same and not lines
    print(f'{"SAME " if same else "LINES" if lines else "MOVED"}  {probe}: {bv} -> {nv}')
    if not same or a:
        print(f'        base: {" | ".join(a) or "(none)"}')
        if not same:
            print(f'        new:  {" | ".join(b) or "(none)"}')
print(f'SITES: {n} probes not secure in one of the tables, {moved} MOVED (a different verdict, or sites beyond line numbers)')
