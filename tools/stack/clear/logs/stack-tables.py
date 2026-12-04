#!/usr/bin/env python3
"""Rebuild the two tables of tools/stack/README.md from a tools/stack/run.sh output directory (run-new-out, run-old-out).
Usage: python3 -I stack-tables.py OUTDIR [README] -> prints both tables; with README, lists rows that differ from it."""
import re, sys
from pathlib import Path
o = Path(sys.argv[1])
def rep(p, prefix=""):
    d = {}
    for l in Path(p).read_text().splitlines():
        c = [x.strip() for x in l.strip().strip("|").split("|")]
        if len(c) >= 2 and c[1].isdigit():
            d[c[0].removeprefix(prefix)] = int(c[1])
    return d
def dyn(p):
    return {m.group(1): int(m.group(2)) for m in re.finditer(r"^dyn (\w+) (\d+)", Path(p).read_text(), re.M)}
x, t, r, w = (rep(o / "default" / f"{a}.report.md") for a in ("x86_64", "thumbv7em", "riscv32", "wasm32"))
pd, dev = dyn(o / "default" / "dynamic.txt"), dyn(o / "dev-debug.txt" if (o / "dev-debug.txt").exists() else o / "dynamic-debug.txt")
ops = ["keygen", "sign", "sign_internal", "verify", "verify_internal", "sk_is_well_formed", "pk_from_sk", "verifying_key",
       "verify_prepared", "verify_internal_prepared", "signing_key", "sign_prepared", "sign_internal_prepared"]
f = lambda v: f"{v:,}"
main = {}
for op in ops:
    for n in (44, 65, 87):
        k = f"{op}_{n}"
        main[k] = f"| `{k}` | {f(x[k])} | {f(pd[k])} | {f(t[k])} | {f(r[k])} | {f(w[k])} | {f(dev[k])} |"
L = [rep(o / "lto" / f"{a}.report.md") for a in ("x86_64", "thumbv7em", "riscv32", "wasm32")]
lto = {}
for op in ops:
    if op in ("verifying_key",):
        pass
    key = lambda n: f"wrapper:{op}_{n}" if f"wrapper:{op}_{n}" in L[0] else f"{op}_{n}"
    cells = [" / ".join(f(d.get(key(n), d.get(f"{op}_{n}", -1))) for n in (44, 65, 87)) for d in L]
    lto[op] = f"| `{op}_44` / `65` / `87` | " + " | ".join(cells) + " |"
if len(sys.argv) > 2:
    rd = Path(sys.argv[2]).read_text().splitlines()
    have = set(rd)
    print("main rows not in README:"); [print(" ", v) for v in main.values() if v not in have]
    print("lto rows not in README:"); [print(" ", v) for v in lto.values() if v not in have]
else:
    print("\n".join(main.values())); print(); print("\n".join(lto.values()))
