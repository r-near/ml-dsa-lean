#!/usr/bin/env python3
"""The condensed tables of README.md: per cell, the three comparisons of one variant side by side.

Usage: condense.py DIR_OF_zab_table.py TSV_DIR TAG[,TAG...] VARIANT TITLE   (e.g. . linux pad0,pad672,pad2752 nc "x86_64")
Each comparison cell is "min..max of the change over the TAGs (± the largest spread)"; "**real**" marks the verdict of
zab_table.py (beyond spread and control at every TAG, every paired pass of one sign). Rows for aws-lc-rs are the control.
"""
import sys
sys.path.insert(0, sys.argv[1])
import zab_table as z
d, tags, variant, plat = sys.argv[2], sys.argv[3].split(","), sys.argv[4], sys.argv[5]
v = variant
comps = [("default v0.2.1 → HEAD", f"old-{v}:new-{v}"), ("zeroize v0.2.1 → HEAD", f"old-{v}-z:new-{v}-z"), ("zeroize cost at HEAD", f"new-{v}:new-{v}-z")]
res = {}
for label, pair in comps:
    a, b = pair.split(":")
    res[label] = {t: z.compare(d, t, a, b) for t in tags}
ops = [("keygen", "ours"), ("pk-from-sk", "ours"), ("sign-det", "ours"), ("sign-hedged", "ours"), ("verify", "ours"),
       ("verify", "ours+prepared-vk"), ("verifying-key", "ours+verifying-key"), ("keygen", "aws-lc-rs"), ("verify", "aws-lc-rs")]
print(f"| {plat} | HEAD default µs | HEAD zeroize µs | " + " | ".join(l for l, _ in comps) + " |")
print("|---|---|---|" + "---|" * len(comps))
for st in (44, 65, 87):
    for op, imp in ops:
        key = (st, op, imp)
        name = z.NAMES.get((op, imp), op) + ("" if imp.startswith("ours") else " (aws-lc-rs)")
        cells = []
        r0 = res[comps[0][0]][tags[0]][0].get(key)
        r2 = res[comps[2][0]][tags[0]][0].get(key)
        for label, _ in comps:
            rs = [res[label][t][0].get(key) for t in tags]
            if any(r is None for r in rs):
                cells.append("n/a"); continue
            chs = [r["ch"] * 100 for r in rs]
            real = all(z.ok(r, res[label][t][1]) for r, t in zip(rs, tags)) and len({c > 0 for c in chs}) == 1
            spread = max(r["spread"] for r in rs) * 100
            rng = f"{min(chs):+.1f}..{max(chs):+.1f}%" if len(chs) > 1 else f"{chs[0]:+.1f}%"
            mark = "" if not imp.startswith("ours") else (" **real**" if real else "")
            cells.append(f"{rng} (±{spread:.1f}){mark}")
        hd = f"{r0['b']:.1f}" if r0 else "n/a"
        hz = f"{r2['b']:.1f}" if r2 else "n/a"
        print(f"| {st} {name} | {hd} | {hz} | " + " | ".join(cells) + " |")
ctl = "; ".join(f"{l}: " + "/".join(f"{res[l][t][1] * 100:.1f}%" for t in tags) for l, _ in comps)
print(f"\ncontrol (largest aws-lc-rs |change| per comparison, per {'/'.join(tags)}): {ctl}")
