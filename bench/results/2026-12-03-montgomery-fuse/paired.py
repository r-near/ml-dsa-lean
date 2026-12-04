#!/usr/bin/env python3
"""Paired per-pass ratios of an A/B pair pooled over several TAGs (paddings, runs), from the TSVs of mfab.sh run.

Usage: paired.py DIR TAG[,TAG...] PAIR...   (PAIR as in zab_table.py: A:B, or a variant v for old-v:new-v)

zab_table.py's verdict needs |change| > spread at every TAG, so one pass slowed as a whole (a busy hyper-thread sibling on
a shared machine: the pass's own rounds agree, so the 3% filter keeps it, but every cell of it is 20 to 50% slow) hides a
change in that TAG. This is a second view of the same data: for each cell, every pass where both binaries were clean (the
3% filter of zab_table.py) gives one ratio B/A − 1; over all TAGs it prints the number of pairs, how many are negative,
the median and the 10th to 90th percentile range. It changes no verdict of zab_table.py; README.md reports both.
"""
import statistics
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import zab_table as z  # noqa: E402


def pct(xs, q):
    xs = sorted(xs)
    k = (len(xs) - 1) * q
    lo, hi = int(k), min(int(k) + 1, len(xs) - 1)
    return xs[lo] + (xs[hi] - xs[lo]) * (k - lo)


d, tags = sys.argv[1], sys.argv[2].split(",")
for pair in sys.argv[3:]:
    a, b = pair.split(":") if ":" in pair else (f"old-{pair}", f"new-{pair}")
    ratios = {}
    for t in tags:
        old, new = z.load(d, t, a)[0], z.load(d, t, b)[0]
        for key in set(old) & set(new):
            for p in set(old[key]) & set(new[key]):
                ratios.setdefault(key, []).append(new[key][p] / old[key][p] - 1)
    print(f"\n#### {a} (A) vs {b} (B), paired clean passes pooled over {', '.join(tags)}\n")
    print("| set | operation | impl | pairs | B faster in | median | p10 .. p90 |")
    print("|---|---|---|---|---|---|---|")
    for key in sorted(ratios, key=lambda k: (k[0], [c for c in z.CELLS].index((k[1], k[2])) if (k[1], k[2]) in z.CELLS else 99)):
        r = ratios[key]
        neg = sum(1 for x in r if x < 0)
        print(f"| {key[0]} | {z.NAMES.get((key[1], key[2]), key[1])} | {key[2]} | {len(r)} | {neg} | "
              f"{statistics.median(r) * 100:+.1f}% | {pct(r, 0.1) * 100:+.1f}% .. {pct(r, 0.9) * 100:+.1f}% |")
