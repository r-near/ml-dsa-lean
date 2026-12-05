#!/usr/bin/env python3
"""Table of bench/results/2026-12-05-build-flags/research/micro.sh output: MICRO (building blocks), API and STEP (ML-DSA-65 sign-det and verify) lines,
mean of the repetitions per variant, with each variant's ratio to base. Usage: mtable.py DIR [VAR...]"""
import collections, statistics, sys
from pathlib import Path
d = Path(sys.argv[1]); vs = sys.argv[2:] or ["base", "sse41", "sse42", "avx", "avx2"]
val = collections.defaultdict(lambda: collections.defaultdict(list)); order = []
for v in vs:
    for f in sorted(d.glob(f"micro-{v}-*.txt")):
        for line in open(f):
            x = line.rstrip("\n").split("\t")
            if x[0] == "MICRO":
                k, t = ("MICRO", x[2]), float(x[3])
            elif x[0] == "API" or (x[0] == "STEP" and x[1] == "65" and x[2] in ("sign-det", "verify")):
                k = (x[0], " ".join(x[1:3]) + ("" if x[0] == "API" else " " + x[3])); t = float(x[4] if x[0] == "STEP" else x[3])
            else:
                continue
            if k not in order:
                order.append(k)
            val[k][v].append(t)
print("| kind | item | " + " | ".join(vs) + " |"); print("|---" * (len(vs) + 2) + "|")
for k in order:
    b = statistics.mean(val[k]["base"]) if val[k]["base"] else None
    cells = []
    for v in vs:
        if not val[k][v]:
            cells.append("–"); continue
        m = statistics.mean(val[k][v]); sp = (max(val[k][v]) - min(val[k][v])) / m * 100
        cells.append(f"{m:.0f}" + ("" if v == "base" or not b else f" ({m / b:.2f})") + (f" ±{sp:.0f}%" if sp > 3 else ""))
    print(f"| {k[0]} | {k[1]} | " + " | ".join(cells) + " |")
