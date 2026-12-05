#!/usr/bin/env python3
"""Unified diff of the masked code of selected functions between two driver binaries (a look at what differs; not a verdict).

    python3 -I fn-diff.py COMPARE_CODE_PY A.driver B.driver REGEX [MAXLINES]

Every function whose hash-free name matches REGEX is printed with its instruction counts on both sides and the unified diff of
its masked instruction stream (checkct/compare_code.py masking), at most MAXLINES (default 40) lines per function.
"""
import difflib
import re
import sys

cc_path, a, b, rx = sys.argv[1:5]
maxl = int(sys.argv[5]) if len(sys.argv) > 5 else 40
src = open(cc_path, encoding='utf-8').read()
cc = {'__name__': 'compare_code', '__file__': cc_path}
exec(compile(src.rstrip()[:-len('main()')], cc_path, 'exec'), cc)
fa, fb = cc['functions'](a), cc['functions'](b)
for n in sorted(set(fa) | set(fb)):
    if not re.search(rx, n):
        continue
    la, lb = fa.get(n, []), fb.get(n, [])
    d = list(difflib.unified_diff(la, lb, lineterm='', n=1))
    changed = sum(1 for x in d if x[:1] in '+-' and not x.startswith(('+++', '---')))
    print(f'== {n}: {len(la)} / {len(lb)} instructions, {changed} diff lines')
    for x in d[2:2 + maxl]:
        print('   ' + x)
