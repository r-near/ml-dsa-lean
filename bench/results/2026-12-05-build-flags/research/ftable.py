#!/usr/bin/env python3
"""Cross-variant tables for bench/results/2026-12-05-build-flags/research/fb.sh output, with bench/xlib/xtable.py's pass filter and acceptance rule.

Usage: ftable.py DIR [SET...]

Per (set, operation) of ours and per variant: the time (median over kept passes; "not resolved" by xtable's rule) and the
ratio to the baseline variant (release for release-profile variants, ncbase for the nearcore-profile ones): the median
over paired passes (same pass number; fb.sh runs every variant of a pass at the same time, cores rotated per pass) of
V[p] / B[p]. A ratio is shown when it has >= 3 paired passes, its spread (max-min of the per-pass ratios over the
median) is within 3% (5% for sign-rng), and the change |1 - ratio| exceeds both that spread and the control's deviation
(|1 - c| + spread of the aws-lc-rs keygen/verify cross-variant ratio, worst of the two); otherwise "n/r".
Also: the primed/fresh ratio of each variant (ours in a process that ran the interop gate first, vs a fresh process)."""
import statistics, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "bench" / "xlib"))
import xtable  # noqa: E402

REL = ["release", "sse41", "sse42", "v2", "avx", "fma", "avx2", "avx2fma", "v3", "relnc"]
NC = ["ncbase", "nearcore", "nearcore-avx2"]
BASE = {**{v: "release" for v in REL}, **{v: "ncbase" for v in NC}}
CELLS = [("keygen", "ours"), ("sign-det", "ours"), ("sign-hedged", "ours"), ("sign-rng", "ours"), ("verify", "ours"),
         ("build-sk", "ours+signing-key"), ("build-vk", "ours+verifying-key"), ("sign-det", "ours+prepared-sk"),
         ("verify", "ours+prepared-vk")]
LABEL = {("build-sk", "ours+signing-key"): "signing_key", ("build-vk", "ours+verifying-key"): "verifying_key",
         ("sign-det", "ours+prepared-sk"): "sign prepared (det)", ("verify", "ours+prepared-vk"): "verify prepared"}


def kept(cells, key):
    return {p: v for p, (v, ok) in cells.get(key, {}).items() if ok}


def pair(a, b):
    r = [a[p] / b[p] for p in a if p in b]
    if not r:
        return None
    m = statistics.median(r)
    return m, (max(r) - min(r)) / m * 100, len(r)


def control(cv, cb, st):
    """worst |1-c| + spread over aws-lc-rs keygen and verify for this set, or None."""
    worst = None
    for op in ("keygen", "verify"):
        r = pair(kept(cv, (st, op, "aws-lc-rs")), kept(cb, (st, op, "aws-lc-rs")))
        if r is None or r[2] < 3:
            return None
        d = abs(1 - r[0]) * 100 + r[1]
        worst = d if worst is None else max(worst, d)
    return worst


def main(d, sets):
    data = {v: xtable.load(d, v) for v in REL + NC}
    primed = {v: xtable.load(d, v + "~primed") for v in REL + NC}
    for st in sets:
        print(f"\n### ML-DSA-{st}: µs (change vs baseline)\n")
        vs = REL + NC
        print("| op | " + " | ".join(vs) + " |")
        print("|---" * (len(vs) + 1) + "|")
        for op, imp in CELLS:
            row = []
            for v in vs:
                s = xtable.stat(data[v], (st, op, imp))
                if not xtable.resolved(s, op):
                    row.append("not resolved" if s is None or s[0] == "n/a" else f"n/r ({s[0]:.1f})")
                    continue
                cell = f"{s[0]:.1f}"
                b = BASE[v]
                if v != b:
                    r = pair(kept(data[v], (st, op, imp)), kept(data[b], (st, op, imp)))
                    c = control(data[v], data[b], st)
                    lim = xtable.SPREAD_MAX.get(op, 3.0)
                    if r and r[2] >= 3 and r[1] <= lim and c is not None and abs(1 - r[0]) * 100 > max(r[1], c):
                        cell += f" ({(r[0] - 1) * 100:+.0f}%)"
                    else:
                        cell += " (n/r)"
                row.append(cell)
            print(f"| {LABEL.get((op, imp), op)} | " + " | ".join(row) + " |")
        # control and primed
        crow, prow = [], []
        for v in vs:
            b = BASE[v]
            parts = []
            for op in ("keygen", "verify"):
                r = pair(kept(data[v], (st, op, "aws-lc-rs")), kept(data[b], (st, op, "aws-lc-rs")))
                parts.append("–" if r is None else f"{r[0]:.3f}±{r[1]:.1f}%/{r[2]}")
            crow.append(" ".join(parts))
            r = pair(kept(primed[v], (st, "sign-det", "ours")), kept(data[v], (st, "sign-det", "ours")))
            sp = xtable.stat(primed[v], (st, "sign-det", "ours"))
            prow.append("–" if r is None or sp is None or sp[0] == "n/a" else f"{sp[0]:.1f} ({r[0]:.2f}× fresh, ±{r[1]:.1f}%/{r[2]})")
        print("| control: aws-lc-rs keygen, verify vs baseline (ratio±spread/n) | " + " | ".join(crow) + " |")
        print("| sign (det), primed process: µs (primed/fresh) | " + " | ".join(prow) + " |")


if __name__ == "__main__":
    main(sys.argv[1], [int(x) for x in sys.argv[2:]] or [44, 65, 87])
