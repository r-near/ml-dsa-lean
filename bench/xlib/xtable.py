#!/usr/bin/env python3
"""Markdown tables from the per-pass TSVs of `xb.sh run` (out-VARIANT-PASS.tsv) and `xb.sh stack` (stack-VARIANT.tsv).

Usage: xtable.py time DIR VARIANT [SET...]     comparison and extras tables for one variant (sets default 44 65 87)
       xtable.py doc DIR VARIANT SET           the BENCHMARKS.md tables: µs and ratio for SET, ratios for all sets
       xtable.py stack DIR VARIANT             peak stack per operation, KB
       xtable.py check DIR VARIANT...          every out-*.tsv has INTEROP OK and TIME DONE; prints XTABLE CHECK OK

Statistic per cell (set, operation, implementation): each pass gives one median over its rounds. A pass is dropped for a
cell when its own rounds differ by more than CLEAN (3%; 10% for sign-rng, whose rounds average a random number of attempts):
another job disturbed it. The table shows the median over the kept passes (microseconds) and, as "x ours", the median over
the passes of the per-pass ratio to ours (same binary, same pass, so drift between passes cancels). spread is the min-to-max
range of the kept per-pass medians as a percentage of their median; n is the number of kept passes.
"""
import os
import re
import statistics
import sys
from pathlib import Path

CLEAN = {"sign-rng": 0.10}
MAIN = ["ours", "rustcrypto", "fips204", "libcrux-portable", "libcrux-avx2", "libcrux-neon", "pqcrypto-clean",
        "pqcrypto-avx2", "pqcrypto-aarch64", "liboqs-ref", "liboqs-avx2", "mldsa-native-portable", "mldsa-native-avx2",
        "aws-lc-rs"]
EXTRA = ["ours+prepared-vk", "ours+verifying-key", "ours+prepared-sk", "ours+signing-key", "rustcrypto+cached-vk",
         "rustcrypto+cached-sk", "rustcrypto+seed-only", "fips204+cached-vk", "fips204+cached-sk", "aws-lc-rs+cached-sk",
         "aws-lc-rs+no-sk-export"]
# XT_NOFILTER=1 keeps every pass (for runs on a loaded machine, whose tables are then only a check that the harness runs).
NOFILTER = os.environ.get("XT_NOFILTER") == "1"
# Which op of ours an extra cell is set against.
REF_OP = {"build-vk": "verify", "build-sk": "sign-det"}


def load(d, variant):
    """{(set, op, impl): {pass: (median_us, clean)}}"""
    cells = {}
    pat = re.compile(rf"out-{re.escape(variant)}-(\d+)\.tsv")
    for p in sorted(Path(d).iterdir()):
        m = pat.fullmatch(p.name)
        if not m:
            continue
        k = int(m.group(1))
        for line in open(p):
            f = line.rstrip("\n").split("\t")
            if f[0] != "ROW" or f[1] == "label":
                continue
            st, op, imp = int(f[2]), f[3], f[4]
            med, lo, hi = float(f[5]), float(f[7]), float(f[8])
            clean = NOFILTER or (hi - lo) / lo <= CLEAN.get(op, 0.03)
            cells.setdefault((st, op, imp), {})[k] = (med / 1000, clean)
    return cells


def stat(cells, key, ref=None):
    """(median us, ratio to ref or None, spread %, n kept) or None."""
    c = cells.get(key)
    if not c:
        return None
    kept = {p: v for p, (v, ok) in c.items() if ok}
    if not kept:
        return ("n/a", None, None, 0)
    med = statistics.median(kept.values())
    spread = (max(kept.values()) - min(kept.values())) / med * 100
    ratio = None
    if ref is not None and ref in cells:
        r = {p: v for p, (v, ok) in cells[ref].items() if ok}
        pairs = [kept[p] / r[p] for p in kept if p in r]
        if pairs:
            ratio = statistics.median(pairs)
    return (med, ratio, spread, len(kept))


def fmt(s, with_ratio=True):
    if s is None:
        return "–"
    med, ratio, spread, n = s
    if med == "n/a":
        return "n/a (no clean pass)"
    out = f"{med:.1f}" if med < 1000 else f"{med:.0f}"
    if with_ratio and ratio is not None:
        out += f" ({ratio:.2f}×)"
    return out


def time_tables(d, variant, sets):
    cells = load(d, variant)
    impls = {k[2] for k in cells}
    for st in sets:
        print(f"\n**ML-DSA-{st}**, µs per call (time relative to ours; below 1 is faster than ours)\n")
        print("| library | keygen | sign, rnd = 0 | sign, given rnd | sign, fresh rnd | verify | max spread | passes |")
        print("|---|---|---|---|---|---|---|---|")
        for imp in [i for i in MAIN if i in impls]:
            row, spreads, ns = [], [], []
            for op in ["keygen", "sign-det", "sign-hedged", "sign-rng", "verify"]:
                s = stat(cells, (st, op, imp), (st, op, "ours"))
                if s and s[2] is not None:
                    spreads.append(s[2])
                    ns.append(s[3])
                row.append(fmt(s, imp != "ours"))
            sp = f"{max(spreads):.1f}%" if spreads else "–"
            n = f"{min(ns)}" if ns else "0"
            print(f"| {imp} | " + " | ".join(row) + f" | {sp} | {n} |")
    for st in sets:
        rows = []
        for imp in [i for i in EXTRA if i in impls]:
            for op in ["keygen", "build-vk", "build-sk", "sign-det", "sign-hedged", "sign-rng", "verify"]:
                key = (st, op, imp)
                if key not in cells:
                    continue
                ref = (st, REF_OP.get(op, op), "ours")
                s = stat(cells, key, ref)
                if s[0] == "n/a":
                    rows.append(f"| {imp} | {op} | n/a | | | |")
                    continue
                ratio = f"{s[1]:.2f}×" if s[1] is not None else "–"
                rows.append(f"| {imp} | {op} | {s[0]:.1f} | {ratio} (one-shot ours {REF_OP.get(op, op)}) | {s[2]:.1f}% | {s[3]} |")
        if rows:
            print(f"\n**ML-DSA-{st}, prepared and cached keys** (key object built once, outside the timed call)\n")
            print("| cell | operation | µs | relative to | spread | passes |")
            print("|---|---|---|---|---|---|")
            print("\n".join(rows))


def sign_stat(cells, st, imp):
    """Sign with rnd = 0 where the library takes rnd; otherwise its own-RNG signing against ours with fresh rnd."""
    s = stat(cells, (st, "sign-det", imp), (st, "sign-det", "ours"))
    if s is not None:
        return s, ""
    return stat(cells, (st, "sign-rng", imp), (st, "sign-rng", "ours")), " †"


def doc_tables(d, variant, main_set):
    """BENCHMARKS.md: µs and ratio for one set, then the ratios for all sets."""
    cells = load(d, variant)
    impls = [i for i in MAIN if i in {k[2] for k in cells}]
    print(f"\n| ML-DSA-{main_set}, µs (× ours) | keygen | sign | verify | spread |")
    print("|---|---|---|---|---|")
    for imp in impls:
        k = stat(cells, (main_set, "keygen", imp), (main_set, "keygen", "ours"))
        s, mark = sign_stat(cells, main_set, imp)
        v = stat(cells, (main_set, "verify", imp), (main_set, "verify", "ours"))
        sp = max([x[2] for x in (k, s, v) if x and x[2] is not None] or [float("nan")])
        cols = [fmt(x, imp != "ours") for x in (k, s, v)]
        cols[1] += mark
        if imp == "ours" and mark == "":
            r = stat(cells, (main_set, "sign-rng", imp))
            if r and r[0] != "n/a":
                cols[1] += f"; fresh rnd {r[0]:.1f} †"
        print(f"| {imp} | " + " | ".join(cols) + f" | {sp:.1f}% |")
    print("\n| time / ours time | keygen 44 / 65 / 87 | sign 44 / 65 / 87 | verify 44 / 65 / 87 |")
    print("|---|---|---|---|")
    for imp in impls:
        if imp == "ours":
            continue
        cols = []
        for op in ("keygen", "sign", "verify"):
            vals = []
            for st in (44, 65, 87):
                if op == "sign":
                    s, mark = sign_stat(cells, st, imp)
                else:
                    s, mark = stat(cells, (st, op, imp), (st, op, "ours")), ""
                vals.append("–" if not s or s[1] is None else f"{s[1]:.2f}{mark.strip() and '†'}")
            cols.append(" / ".join(vals))
        print(f"| {imp} | " + " | ".join(cols) + " |")


def stack_table(d, variant):
    rows = {}
    for line in open(Path(d) / f"stack-{variant}.tsv"):
        f = line.rstrip("\n").split("\t")
        if f[0] == "STACK" and f[1] != "label":
            rows[(f[4], int(f[2]), f[3])] = int(f[5])
    impls = []
    for imp, _, _ in rows:
        if imp not in impls:
            impls.append(imp)
    order = [i for i in MAIN + EXTRA if i in impls] + [i for i in impls if i not in MAIN + EXTRA]
    print("\nPeak stack, KB (1 KB = 1000 bytes), ML-DSA-44 / 65 / 87\n")
    print("| library | keygen | sign | verify | build the key object |")
    print("|---|---|---|---|---|")
    for imp in order:
        cols = []
        for ops in (["keygen"], ["sign-det", "sign-hedged"], ["verify"], ["build-vk", "build-sk"]):
            vals = []
            for st in (44, 65, 87):
                v = next((rows[(imp, st, op)] for op in ops if (imp, st, op) in rows), None)
                vals.append("–" if v is None else f"{v / 1000:.1f}")
            cols.append(" / ".join(vals) if any(x != "–" for x in vals) else "–")
        print(f"| {imp} | " + " | ".join(cols) + " |")


def check(d, variants):
    bad = []
    for v in variants:
        files = sorted(Path(d).glob(f"out-{v}-*.tsv"))
        if not files:
            bad.append(f"{v}: no out files")
        for p in files:
            t = p.read_text()
            if "# INTEROP OK" not in t or "# TIME DONE" not in t:
                bad.append(f"{p.name}: missing INTEROP OK or TIME DONE")
    for b in bad:
        print(b)
    if not bad:
        print(f"XTABLE CHECK OK: {', '.join(variants)}")
    return 1 if bad else 0


def main(a):
    if len(a) >= 4 and a[1] == "time":
        time_tables(a[2], a[3], [int(x) for x in a[4:]] or [44, 65, 87])
    elif len(a) == 5 and a[1] == "doc":
        doc_tables(a[2], a[3], int(a[4]))
    elif len(a) == 4 and a[1] == "stack":
        stack_table(a[2], a[3])
    elif len(a) >= 4 and a[1] == "check":
        return check(a[2], a[3:])
    else:
        print(__doc__, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
