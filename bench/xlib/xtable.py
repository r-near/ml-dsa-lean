#!/usr/bin/env python3
"""Markdown tables from the per-pass TSVs of `xb.sh run` (out-VARIANT-PASS.tsv) and `xb.sh stack` (stack-VARIANT.tsv).

Usage: xtable.py time DIR VARIANT [SET...]     comparison and extras tables for one variant (sets default 44 65 87)
       xtable.py doc DIR VARIANT SET           the BENCHMARKS.md tables: µs and ratio for SET, ratios for all sets
       xtable.py stack DIR VARIANT             peak stack per operation, KB
       xtable.py control DIR VARIANT           the aws-lc-rs control and the number of dropped cell-passes
       xtable.py check DIR VARIANT...          every out-*.tsv is a complete pass (see check()); prints XTABLE CHECK OK

Statistic per cell (set, operation, implementation): each pass gives one median over its rounds. A pass is dropped for a
cell when
  - its own rounds differ by more than CLEAN (3%; 10% for sign-rng, whose rounds average a random number of attempts), or
  - the core's hyper-thread sibling was more than SIB_MAX (5%) busy during the cell, or the core had steal time
    (xbench's contention monitor; another job shared the core, which slows every round alike for seconds).
The table shows the median over the kept passes (microseconds) and, as "x ours", the median over the paired passes of
the per-pass ratio to ours (same binary, same pass, so drift between passes cancels). A paired pass is one in which both
the cell and ours were kept. spread is the min-to-max range of the kept per-pass medians as a percentage of their median;
n is the number of kept passes. A ratio has its own n (paired passes) and spread (of the per-pass ratios).

Acceptance (as in bench/results/2026-12-03-zeroize-fix): a cell is resolved only with at least MIN_PASSES (3) kept passes
and a spread of at most SPREAD_MAX (3%; 5% for sign-rng). A ratio is shown only when the same rule holds for its paired
passes (at least MIN_PASSES, ratio spread at most SPREAD_MAX); otherwise it prints as n/r next to a resolved time. The control is aws-lc-rs keygen and verify: the same C code in
every variant and pass, so their spread is the noise floor of the run (`control` prints it). Unresolved cells print as
"not resolved".
"""
import os
import re
import statistics
import sys
from pathlib import Path

CLEAN = {"sign-rng": 0.10}
SIB_MAX = 5.0
MIN_PASSES = 3
SPREAD_MAX = {"sign-rng": 5.0}
MAIN = ["ours", "rustcrypto", "fips204", "libcrux-portable", "libcrux-avx2", "libcrux-neon", "pqcrypto-clean",
        "pqcrypto-avx2", "pqcrypto-aarch64", "liboqs-ref", "liboqs-avx2", "mldsa-native-portable", "mldsa-native-avx2", "mldsa-native-neon",
        "aws-lc-rs"]
EXTRA = ["ours+prepared-vk", "ours+verifying-key", "ours+prepared-sk", "ours+signing-key", "rustcrypto+cached-vk",
         "rustcrypto+cached-sk", "rustcrypto+seed-only", "fips204+cached-vk", "fips204+cached-sk", "aws-lc-rs+key-pair",
         "aws-lc-rs+cached-sk",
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
            sib = float(f[16]) if len(f) > 16 and f[16] != "NaN" else 0.0
            steal = int(f[17]) if len(f) > 17 else 0
            quiet = sib == sib and sib <= SIB_MAX and steal == 0
            clean = NOFILTER or ((hi - lo) / lo <= CLEAN.get(op, 0.03) and quiet)
            cells.setdefault((st, op, imp), {})[k] = (med / 1000, clean)
    return cells


def stat(cells, key, ref=None):
    """(median us, ratio to ref or None, spread %, n kept, n paired, ratio spread %) or None."""
    c = cells.get(key)
    if not c:
        return None
    kept = {p: v for p, (v, ok) in c.items() if ok}
    if not kept:
        return ("n/a", None, None, 0, 0, None)
    med = statistics.median(kept.values())
    spread = (max(kept.values()) - min(kept.values())) / med * 100
    ratio, npair, rspread = None, 0, None
    if ref is not None and ref in cells:
        r = {p: v for p, (v, ok) in cells[ref].items() if ok}
        pairs = [kept[p] / r[p] for p in kept if p in r]
        if pairs:
            ratio = statistics.median(pairs)
            npair = len(pairs)
            rspread = (max(pairs) - min(pairs)) / ratio * 100
    return (med, ratio, spread, len(kept), npair, rspread)


def resolved(s, op):
    return s is not None and s[0] != "n/a" and s[3] >= MIN_PASSES and s[2] <= SPREAD_MAX.get(op, 3.0)


def ratio_ok(s, op):
    """The ratio passes the acceptance rule on its own paired passes (and the time itself is resolved)."""
    return (resolved(s, op) and s[1] is not None and s[4] >= MIN_PASSES
            and s[5] <= SPREAD_MAX.get(op, 3.0))


def fmt(s, with_ratio=True, op=None):
    if s is None:
        return "–"
    med, ratio, spread, n = s[:4]
    if med == "n/a":
        return "not resolved (no clean pass)"
    if op is not None and not resolved(s, op):
        return f"not resolved ({n} pass{'' if n == 1 else 'es'}, spread {spread:.1f}%)"
    out = f"{med:.1f}" if med < 1000 else f"{med:.0f}"
    if with_ratio and ratio is not None:
        out += f" ({ratio:.2f}×)" if op is None or ratio_ok(s, op) else " (× n/r)"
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
                row.append(fmt(s, imp != "ours", op))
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
                if s[0] == "n/a" or not resolved(s, op):
                    why = "no clean pass" if s[0] == "n/a" else f"{s[3]} pass{'' if s[3] == 1 else 'es'}, spread {s[2]:.1f}%"
                    rows.append(f"| {imp} | {op} | not resolved ({why}) | | | |")
                    continue
                ratio = f"{s[1]:.2f}×" if ratio_ok(s, op) else ("n/r" if s[1] is not None else "–")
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
        cols = [fmt(x, imp != "ours", op) for x, op in ((k, "keygen"), (s, "sign-rng" if mark else "sign-det"), (v, "verify"))]
        cols[1] += mark
        if imp == "ours" and mark == "":
            r = stat(cells, (main_set, "sign-rng", imp))
            if r and r[0] != "n/a":
                cols[1] += f"; fresh rnd {r[0]:.1f} †" if resolved(r, "sign-rng") else "; fresh rnd not resolved †"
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
                rop = "sign-rng" if mark else ("sign-det" if op == "sign" else op)
                if not s:
                    vals.append("–")
                elif not ratio_ok(s, rop):
                    vals.append("n/r")  # the time or its paired ratio is not resolved
                else:
                    vals.append(f"{s[1]:.2f}{mark.strip() and '†'}")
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
        for ops in (["keygen"], ["sign-det", "sign-hedged", "sign-rng"], ["verify"], ["build-vk", "build-sk"]):
            vals = []
            for st in (44, 65, 87):
                v = next((rows[(imp, st, op)] for op in ops if (imp, st, op) in rows), None)
                vals.append("–" if v is None else f"{v / 1000:.1f}")
            cols.append(" / ".join(vals) if any(x != "–" for x in vals) else "–")
        print(f"| {imp} | " + " | ".join(cols) + " |")


def control(d, variant):
    """The aws-lc-rs control (spread of keygen and verify over the kept passes) and how many cell-passes each filter dropped."""
    cells = load(d, variant)
    worst = 0.0
    for st in (44, 65, 87):
        for op in ("keygen", "verify"):
            s = stat(cells, (st, op, "aws-lc-rs"))
            if s and s[0] != "n/a":
                worst = max(worst, s[2])
                print(f"control {variant} ML-DSA-{st} aws-lc-rs {op}: spread {s[2]:.2f}% over {s[3]} passes")
    total = sum(len(v) for v in cells.values())
    dropped = sum(1 for v in cells.values() for (_, ok) in v.values() if not ok)
    print(f"control {variant}: worst {worst:.2f}%; {dropped} of {total} cell-passes dropped by the round and contention filters")


DIRTY = (1 << 2) | (1 << 6)  # XINUSE: YMM_Hi128, ZMM_Hi256


def blocks(text):
    """Split one out-*.tsv into its processes: (lines, ROW keys (set, op, impl), ROW fields in order). Each process
    starts with its header."""
    out, cur = [], None
    for line in text.splitlines():
        if line.startswith("# xbench label:"):
            cur = ([], set(), [])
            out.append(cur)
        if cur is None:
            continue
        cur[0].append(line)
        f = line.split("\t")
        if f[0] == "ROW" and f[1] != "label":
            cur[1].add((int(f[2]), f[3], f[4]))
            cur[2].append(f)
    return out


def upper_state(name, i, lines, rows, selfdirty):
    """The upper-state guard for one timing process; returns a list of failures."""
    vex = [l.split(":", 1)[1].strip() for l in lines if l.startswith("# vex build:")]
    if not vex:
        return [f"{name}: process {i} has no upper-state record (output from before the guard)"]
    if vex[0] == "true":
        return []
    if any(len(f) < 20 for f in rows):
        return [f"{name}: process {i} has ROW lines without xinuse_start / xinuse_end"]
    if all(f[18] == "NA" for f in rows):
        return []  # the CPU or architecture cannot report XINUSE (aarch64)
    # A cell may start dirty only if an earlier cell of the same implementation (base name, before any "+") dirtied the
    # state and it has stayed dirty since: then the slow state is that implementation's own doing.
    bad, dirtier = [], None
    for j, f in enumerate(rows):
        start, end = int(f[18], 16) & DIRTY, int(f[19], 16) & DIRTY
        base = f[4].split("+")[0]
        if start and dirtier != base:
            where = ("first cell" if j == 0 else "after a cell that ended clean" if dirtier is None
                     else f"after {dirtier}'s cells left it dirty")
            bad.append(f"{name}: process {i}: ML-DSA-{f[2]} {f[4]} {f[3]} started with the upper state dirty ({f[18]}, {where}); "
                       "setup or other code dirtied it, so a non-VEX build was timed in the slow state")
        if end and not start:
            selfdirty.add(base)
        dirtier = (base if not start else dirtier) if end else None
    return bad


def check(d, variants):
    """Every out-VARIANT-PASS.tsv must be one complete pass:
      - the first process is the interop gate and ends with INTEROP OK;
      - every later process ends with TIME DONE, has ROW lines, and times one implementation (its cells share the base
        name before "+"), each implementation once;
      - if the pass ends with xb.sh's "# PASS DONE impls=..." marker (written only after every implementation process
        succeeded), the implementations timed are exactly those it lists; the marker must then be in every pass;
      - every pass has the same set of cells (set, operation, implementation) as the variant's other passes, so a pass
        cut off after some of its processes fails even without the marker;
      - the upper-state guard (bench/xlib/src/upper.rs): every timing process records whether its build is VEX and the
        XINUSE bitmap at the start and end of each cell. In a non-VEX build, the first cell of every process must start
        with the upper state clean (no YMM_Hi128 or ZMM_Hi256 bit), and a cell may start dirty only if an earlier cell
        of the same implementation dirtied it and it stayed dirty since. So only the timed implementation's own code
        can have dirtied it, never setup, the gate or another library, even in a process that times several. A process
        without the record (output from before the guard) fails."""
    bad = []
    for v in variants:
        files = sorted(Path(d).glob(f"out-{v}-*.tsv"), key=lambda p: int(p.stem.rsplit("-", 1)[1]))
        files = [p for p in files if re.fullmatch(rf"out-{re.escape(v)}-\d+", p.stem)]
        if not files:
            bad.append(f"{v}: no out files")
        keys, marked, selfdirty = {}, {}, set()
        for p in files:
            text = p.read_text()
            bl = blocks(text)
            gate = [l for l in bl[0][0] if l] if bl else []
            if not gate or not gate[-1].startswith("# INTEROP OK"):
                bad.append(f"{p.name}: the first process is not a passed interop gate")
                continue
            seen, ks = [], set()
            for i, (lines, k, rows) in enumerate(bl[1:], 2):
                bad += upper_state(p.name, i, lines, rows, selfdirty)
                body = [l for l in lines if l and not l.startswith("# PASS DONE")]
                if not body or body[-1] != "# TIME DONE":
                    bad.append(f"{p.name}: process {i} did not finish (no TIME DONE at its end)")
                if not k:
                    bad.append(f"{p.name}: process {i} has no timing rows")
                    continue
                bases = {imp.split("+")[0] for _, _, imp in k}
                if len(bases) != 1:
                    bad.append(f"{p.name}: process {i} times several implementations: {sorted(bases)}")
                seen += sorted(bases)
                ks |= k
            if len(seen) != len(set(seen)):
                bad.append(f"{p.name}: an implementation was timed twice")
            m = re.search(r"^# PASS DONE impls=(\S+)$", text, re.M)
            marked[p.name] = m is not None
            if m and sorted(m.group(1).split(",")) != sorted(seen):
                bad.append(f"{p.name}: PASS DONE lists {m.group(1)} but the pass timed {','.join(sorted(seen))}")
            keys[p.name] = ks
        if any(marked.values()) and not all(marked.values()):
            bad.append(f"{v}: some passes lack the PASS DONE marker: {sorted(n for n, x in marked.items() if not x)}")
        if selfdirty:
            print(f"# {v}: implementations whose own cells left the upper state dirty: {', '.join(sorted(selfdirty))}")
        union = set().union(*keys.values()) if keys else set()
        for n, ks in keys.items():
            if ks != union:
                miss = sorted({imp for _, _, imp in union - ks})
                bad.append(f"{n}: incomplete pass, {len(union - ks)} of {len(union)} cells missing (from {', '.join(miss)})")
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
    elif len(a) == 4 and a[1] == "control":
        control(a[2], a[3])
    elif len(a) >= 4 and a[1] == "check":
        return check(a[2], a[3:])
    else:
        print(__doc__, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
