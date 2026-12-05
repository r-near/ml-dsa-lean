#!/usr/bin/env python3
"""Which ELF sections differ between two drivers (a copy of ../zeroize-verify-mont-481ad85/sections.py; here new against nob,
the tree with and without small_reduce_barrier, for the cells whose drivers have the same code in every function).

    python3 -I sections.py OLD.driver NEW.driver

Prints the file sizes, then each section (readelf -SW) whose address, size or SHA-256 of its file bytes differs, then the
number of sections that are the same. Run on the box with the two drivers of
$S/out/{new,nob}/CELL/; the output is in compare/sections-nob.txt.
"""
import hashlib
import subprocess
import sys


def sections(path):
    data = open(path, 'rb').read()
    out = subprocess.run(['readelf', '-SW', path], capture_output=True, text=True, check=True).stdout
    found = {}
    for line in out.splitlines():
        line = line.replace('[ ', '[')
        if not (line.strip().startswith('[') and ']' in line):
            continue
        f = line.split(']')[1].split()
        if len(f) < 6 or f[0] == 'Name':
            continue
        name, typ, addr, off, size = f[0], f[1], f[2], int(f[3], 16), int(f[4], 16)
        digest = None if typ == 'NOBITS' else hashlib.sha256(data[off:off + size]).hexdigest()[:12]
        found[name] = (addr, size, digest)
    return found, len(data)


(a, la), (b, lb) = sections(sys.argv[1]), sections(sys.argv[2])
print('sizes', la, lb)
for n in sorted(set(a) | set(b)):
    if a.get(n) != b.get(n):
        print('DIFF', n, a.get(n), b.get(n))
print('same sections:', sum(1 for n in a if a.get(n) == b.get(n)))
