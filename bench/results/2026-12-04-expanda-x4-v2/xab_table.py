#!/usr/bin/env python3
"""Tables of an interleaved A/B made by xab.sh run (adapted from ../2026-12-03-zeroize-fix/zab_table.py; the one
change is that the xbench rows, pk_from_sk and signing_key, are judged against the aws-lc-rs cells of their own
binary, `aws-lc-rs-x`, and the bench rows against bench's), from its per-pass TSVs (out-TAG-NAME-PASS.tsv).

Usage: xab_table.py [--inv LOG,LOG... [--max-sib F] [--min-cpu F]] [--min-pairs N] DIR TAG[,TAG...] PAIR...
  --inv (run 2): the run logs with xab.sh pass's INV lines; an invocation (bench or xbench, one binary, one pass, one set) whose
  CPU time over wall time is below --min-cpu (default 0.97) or whose core's hyper-thread sibling was busier than
  --max-sib (default 0.05) is dropped whole, for every cell it measured, before the per-cell 3% rule below.
  PAIR is A:B (two binary names, e.g. old-nc:new-nc) or a variant v, short for old-v:new-v.
  With one TAG: a full table per pair. With several TAGs (e.g. pad0,pad672,pad2752, the same binaries run at three
  stack offsets): one summary row per cell with the change at every TAG and a verdict over all of them.

Per cell (set, operation, implementation) and TAG: each binary's per-pass median (microseconds); passes whose own
rounds (the bench's min and max round) differ by more than 3% were disturbed by another job and are dropped for that
cell. A and B below are the median over the kept passes; change = B/A - 1; paired = B/A - 1 per pass where both were
kept (passes ran back to back, the order rotated every pass); spread = the larger of the two binaries' min-to-max
range over the kept passes, as a fraction of its median. control = the largest |change| of the aws-lc-rs cells
(keygen, verify) in the same pair and TAG: aws-lc-rs is the same code in both binaries, so this is how much link
layout and machine state alone move a cell.
Verdict: "slower"/"faster" only if, at every TAG, |change| > spread, |change| > control, at least 3 paired passes
all of the same sign, and the sign is the same at every TAG; otherwise "~" (no change resolved).
"""
import re
import statistics
import sys
from pathlib import Path

CLEAN = 0.03
CELLS = [("keygen", "ours"), ("pk-from-sk", "ours"), ("signing-key", "ours"), ("sign-det", "ours"), ("sign-hedged", "ours"),
         ("verify", "ours"), ("verifying-key", "ours+verifying-key"), ("verify", "ours+prepared-vk"),
         ("keygen", "aws-lc-rs"), ("verify", "aws-lc-rs"), ("keygen", "aws-lc-rs-x"), ("verify", "aws-lc-rs-x")]
CONTROLS = {"bench": [("keygen", "aws-lc-rs"), ("verify", "aws-lc-rs")],
            "xbench": [("keygen", "aws-lc-rs-x"), ("verify", "aws-lc-rs-x")]}
XBENCH = {("pk-from-sk", "ours"), ("signing-key", "ours"), ("keygen", "aws-lc-rs-x"), ("verify", "aws-lc-rs-x")}


def binary(op, imp):
    return "xbench" if (op, imp) in XBENCH else "bench"
NAMES = {("verifying-key", "ours+verifying-key"): "verifying_key", ("verify", "ours+prepared-vk"): "prepared verify",
         ("pk-from-sk", "ours"): "pk_from_sk", ("signing-key", "ours"): "signing_key", ("sign-det", "ours"): "sign (deterministic)",
         ("sign-hedged", "ours"): "sign (hedged)"}


MIN_PAIRS = 3  # --min-pairs: paired passes needed at every TAG (the rule's 3; lower only for a labelled relaxed verdict)
FLAGGED = None  # set of (tag, pass, name, binary) to drop, or None (no --inv)


def read_inv(logs, max_sib, min_cpu):
    bad, n = set(), 0
    for lg in logs:
        for line in open(lg):
            f = line.split()
            if not f or f[0] != "INV":
                continue
            kv = dict(x.split("=", 1) for x in f[5:] if "=" in x)
            n += 1
            if float(kv["cpu_over_wall"]) < min_cpu or float(kv["sib_busy"]) > max_sib:
                # INV TAG PASS NAME BINARY [SET] key=value...; without SET the invocation covered all three sets
                sets = [int(f[5])] if len(f) > 5 and f[5].isdigit() else [44, 65, 87]
                for st in sets:
                    bad.add((f[1], int(f[2]), f[3], f[4], st))
    return bad, n


def load(d, tag, name):
    cells, kept, total = {}, 0, 0
    pat = re.compile(rf"out-{re.escape(tag)}-{re.escape(name)}-(\d+)\.tsv")
    for p in sorted(Path(d).iterdir()):
        m = pat.fullmatch(p.name)
        if not m:
            continue
        k = int(m.group(1))
        for line in open(p):
            f = line.rstrip("\n").split("\t")
            if f[0] == "ROW" and f[1] != "label":
                if FLAGGED is not None and (tag, k, name, binary(f[3], f[4]), int(f[2])) in FLAGGED:
                    total += 1
                    continue
                med, lo, hi = float(f[5]), float(f[7]), float(f[8])
                c = cells.setdefault((int(f[2]), f[3], f[4]), {})
                total += 1
                if (hi - lo) / lo <= CLEAN:
                    c[k] = med / 1000
                    kept += 1
    return cells, kept, total


def compare(d, tag, a, b):
    (old, ko, to), (new, kn, tn) = load(d, tag, a), load(d, tag, b)
    rows = {}
    for key in set(old) & set(new):
        o, n = old[key], new[key]
        pairs = sorted(set(o) & set(n))
        if len(o) < 2 or len(n) < 2 or not pairs:
            rows[key] = None
            continue
        mo, mn = statistics.median(o.values()), statistics.median(n.values())
        paired = [n[p] / o[p] - 1 for p in pairs]
        spread = max((max(o.values()) - min(o.values())) / mo, (max(n.values()) - min(n.values())) / mn)
        rows[key] = dict(a=mo, b=mn, ch=mn / mo - 1, paired=paired, spread=spread)
    ctl = {}
    for b, cs in CONTROLS.items():
        c = [abs(rows[(st, op, imp)]["ch"]) for st in (44, 65, 87) for op, imp in cs if rows.get((st, op, imp))]
        ctl[b] = max(c) if c else float("nan")
    return rows, ctl, (ko, to, kn, tn)


def ok(r, ctl):
    # NaN control (no clean control cell) never passes
    p = r["paired"]
    same = all(x > 0 for x in p) or all(x < 0 for x in p)
    return abs(r["ch"]) > r["spread"] and abs(r["ch"]) > ctl and same and len(p) >= MIN_PAIRS


def pair_names(v):
    return v.split(":") if ":" in v else (f"old-{v}", f"new-{v}")


def full(d, tag, v):
    a, b = pair_names(v)
    rows, ctl, (ko, to, kn, tn) = compare(d, tag, a, b)
    print(f"\n#### {tag}: {a} (A) vs {b} (B), microseconds; control bench {ctl['bench'] * 100:.1f}%, xbench {ctl['xbench'] * 100:.1f}%; clean cells {a} {ko}/{to}, {b} {kn}/{tn}\n")
    print("| set | operation | impl | A | B | change | paired per pass (n) | spread | verdict |")
    print("|---|---|---|---|---|---|---|---|---|")
    for st in (44, 65, 87):
        for op, imp in CELLS:
            key = (st, op, imp)
            if key not in rows:
                continue
            r, label, im = rows[key], NAMES.get((op, imp), op), imp.split("+")[0]
            if r is None:
                print(f"| {st} | {label} | {im} | | | | | | n/a (too few clean passes) |")
                continue
            v = ("slower" if r["ch"] > 0 else "faster") if ok(r, ctl[binary(op, imp)]) else "~"
            print(f"| {st} | {label} | {im} | {r['a']:.2f} | {r['b']:.2f} | {r['ch'] * 100:+.1f}% | "
                  f"{min(r['paired']) * 100:+.1f}% .. {max(r['paired']) * 100:+.1f}% ({len(r['paired'])}) | {r['spread'] * 100:.1f}% | {v} |")


def summary(d, tags, v):
    a, b = pair_names(v)
    res = {t: compare(d, t, a, b) for t in tags}
    ctls = " / ".join(f"{res[t][1]['bench'] * 100:.1f}% (xbench {res[t][1]['xbench'] * 100:.1f}%)" for t in tags)
    print(f"\n#### {a} (A) vs {b} (B), at {', '.join(tags)}; control (aws-lc-rs |change|, max) {ctls}\n")
    print(f"| set | operation | A µs | B µs | change at {' / '.join(tags)} | paired range (n) | max spread | verdict |")
    print("|---|---|---|---|---|---|---|---|")
    for st in (44, 65, 87):
        for op, imp in CELLS:
            key = (st, op, imp)
            if any(key not in res[t][0] for t in tags):
                continue
            rs = [res[t][0][key] for t in tags]
            label = NAMES.get((op, imp), op) + ("" if imp.startswith("ours") else f" ({imp})")
            if any(r is None for r in rs):
                print(f"| {st} | {label} | | | | | | n/a (too few clean passes) |")
                continue
            signs = {r["ch"] > 0 for r in rs}
            real = all(ok(r, res[t][1][binary(op, imp)]) for r, t in zip(rs, tags)) and len(signs) == 1
            verdict = (("**slower**" if rs[0]["ch"] > 0 else "**faster**") if real else "~") if imp.startswith("ours") else "(control)"
            paired = " / ".join(f"{min(r['paired']) * 100:+.1f}..{max(r['paired']) * 100:+.1f} ({len(r['paired'])})" for r in rs)
            chs = " / ".join(f"{r['ch'] * 100:+.1f}%" for r in rs)
            print(f"| {st} | {label} | {rs[0]['a']:.1f} | {rs[0]['b']:.1f} | {chs} | {paired} | {max(r['spread'] for r in rs) * 100:.1f}% | {verdict} |")


def main(argv):
    global FLAGGED, MIN_PAIRS
    argv = list(argv)
    opts = {"--inv": None, "--max-sib": "0.05", "--min-cpu": "0.97", "--min-pairs": "3"}
    for o in list(opts):
        if o in argv:
            i = argv.index(o)
            opts[o] = argv[i + 1]
            del argv[i:i + 2]
    MIN_PAIRS = int(opts["--min-pairs"])
    if MIN_PAIRS != 3:
        print(f"\n(relaxed verdict: at least {MIN_PAIRS} paired pass(es) per TAG instead of the rule's 3)")
    if opts["--inv"]:
        FLAGGED, n = read_inv(opts["--inv"].split(","), float(opts["--max-sib"]), float(opts["--min-cpu"]))
        print(f"\n(invocation filter: {len(FLAGGED)} of {n} invocations dropped, sibling busy > {opts['--max-sib']} "
              f"or CPU/wall < {opts['--min-cpu']})")
    if len(argv) < 4:
        print(__doc__, file=sys.stderr)
        return 2
    d, tags, pairs = argv[1], argv[2].split(","), argv[3:]
    for v in pairs:
        if len(tags) == 1:
            full(d, tags[0], v)
        else:
            summary(d, tags, v)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
