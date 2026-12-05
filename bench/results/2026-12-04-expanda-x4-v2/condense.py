#!/usr/bin/env python3
"""The README tables: one row per cell, from the per-pass TSVs, with xab_table.py's statistic.

Usage: condense.py   (run from this directory; prints the macOS table and the three Linux tables)
The Linux runs (box.sh run2, tags f-pad0 / f-pad672 / f-pad2752) use the invocation filter (sibling busy <= 0.05,
CPU/wall >= 0.97) as a pre-filter; the "dropped" column counts, per padding, the invocations of the cell's binary and set
(old and new, one per pass each) that it removed, out of 2 x passes. Verdict "real" = the rule of
xab_table.py (|change| > spread and > control, all paired passes of one sign, >= 3 paired passes, at every padding,
same sign at every padding); "real (n<3)" = all of that except that some padding had only 1 or 2 clean paired passes.
"""
from pathlib import Path

import xab_table as X

CELLS = [("keygen", "ours"), ("pk-from-sk", "ours"), ("signing-key", "ours"), ("sign-det", "ours"),
         ("sign-hedged", "ours"), ("verify", "ours"), ("verifying-key", "ours+verifying-key"), ("verify", "ours+prepared-vk")]


def npasses(d, tag, name):
    return len(list(Path(d).glob(f"out-{tag}-{name}-*.tsv")))


def dropped(d, tags, a, b, op, imp, st):
    if X.FLAGGED is None:
        return ""
    out = []
    for t in tags:
        n = npasses(d, t, a)
        k = sum((t, p, nm, X.binary(op, imp), st) in X.FLAGGED for p in range(1, n + 1) for nm in (a, b))
        out.append(str(k))
    return " / ".join(out) + f" of {2 * n}"


def table(d, tags, a, b):
    res = {t: X.compare(d, t, a, b) for t in tags}
    ctl = max(max(v for v in res[t][1].values()) for t in tags)
    print(f"\n| cell | b3a6444 µs | new µs | change{' at ' + ' / '.join(t.split('-')[-1] for t in tags) if len(tags) > 1 else ''} (± largest spread) | min paired n | verdict |{' dropped |' if X.FLAGGED is not None else ''}")
    print("|---|---|---|---|---|---|" + ("---|" if X.FLAGGED is not None else ""))
    for st in (44, 65, 87):
        for op, imp in CELLS:
            key = (st, op, imp)
            rs = [res[t][0].get(key) for t in tags]
            name = f"{st} {X.NAMES.get((op, imp), op)}"
            dr = f" {dropped(d, tags, a, b, op, imp, st)} |" if X.FLAGGED is not None else ""
            if any(r is None for r in rs):
                print(f"| {name} | | | too few clean passes | | not resolved |{dr}")
                continue
            signs = {r["ch"] > 0 for r in rs}
            verdict = "not resolved"
            for mp, label in ((3, "real"), (1, "real (n<3)")):
                X.MIN_PAIRS = mp
                if all(X.ok(r, res[t][1][X.binary(op, imp)]) for r, t in zip(rs, tags)) and len(signs) == 1:
                    verdict = f"**{label}**"
                    break
            X.MIN_PAIRS = 3
            chs = [r["ch"] * 100 for r in rs]
            ch = f"{min(chs):+.1f}%" if len(rs) == 1 else (f"{min(chs):+.1f}..{max(chs):+.1f}%" if max(chs) - min(chs) >= 0.05 else f"{chs[0]:+.1f}%")
            print(f"| {name} | {rs[0]['a']:.1f} | {rs[0]['b']:.1f} | {ch} (±{max(r['spread'] for r in rs) * 100:.1f}) | "
                  f"{min(len(r['paired']) for r in rs)} | {verdict} |{dr}")
    print(f"\ncontrol (largest aws-lc-rs |change|, both binaries, all paddings): {ctl * 100:.1f}%")


if Path("macos").is_dir() and npasses("macos", "mac", "old-mac"):
    print(f"## macOS, {npasses('macos', 'mac', 'old-mac')} passes")
    table("macos", ["mac"], "old-mac", "new-mac")
logs = [f"linux/run2-pad{p}.log" for p in (0, 672, 2752)]
X.FLAGGED, n = X.read_inv(logs, 0.05, 0.97)
print(f"\n(Linux: the invocation filter drops {len(X.FLAGGED)} of {n} invocations)")
for v in ("plain", "nc", "avx2"):
    print(f"\n## Linux, {v}")
    table("linux", ["f-pad0", "f-pad672", "f-pad2752"], f"old-{v}", f"new-{v}")
