#!/usr/bin/env python3
"""Old -> new stack table from two copies of tools/stack/out (stack/base and stack/new here).

Usage: stack_table.py [DIR [README]]   (DIR holds base/ and new/; default: the stack/ next to this file. README: the
tools/stack/README.md to check the base columns against; default: the checkout's, which describes b3a6444 until this
change updates it, so pass `git show b3a6444:tools/stack/README.md` saved to a file once it does)
Prints, per api function, worst-case bytes for b3a6444 -> this tree: x86_64 static walk, x86_64 painted, thumbv7em,
riscv32imac, wasm32 (default release profile), x86_64 painted dev profile, and the x86_64 static walk under fat LTO.
Then checks the base columns against both tables in tools/stack/README.md (default profile and fat LTO).
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "stack"
SETS = ("44", "65", "87")
FUNCS = ["keygen", "pk_from_sk", "signing_key", "sign", "sign_internal", "sign_prepared", "sign_internal_prepared",
         "verify", "verify_internal", "verifying_key", "verify_prepared", "verify_internal_prepared", "sk_is_well_formed"]


def report(p):
    # the root table (root | worst case | without panic paths | own frame | chain); under LTO the roots that matter are
    # `wrapper:NAME` (the exported stk_ wrapper, as in tools/stack/README.md's LTO table) and they win over a bare NAME
    out, wrapped = {}, set()
    for line in open(p):
        f = [x.strip() for x in line.split("|")]
        if len(f) >= 7 and f[2].isdigit():
            name = f[1]
            if name.startswith("wrapper:"):
                name = name.removeprefix("wrapper:")
                wrapped.add(name)
            elif name in wrapped:
                continue
            out[name] = int(f[2])
    return out


def dyn(p):
    out = {}
    for line in open(p):
        f = line.split()
        if len(f) == 3 and f[0] == "dyn" and f[2].isdigit():
            out[f[1]] = int(f[2])
    return out


def cols(t):
    b = D / t
    return {
        "x86_64 static": report(b / "default/x86_64.report.md"),
        "x86_64 painted": dyn(b / "default/dynamic.txt"),
        "thumbv7em": report(b / "default/thumbv7em.report.md"),
        "riscv32imac": report(b / "default/riscv32.report.md"),
        "wasm32": report(b / "default/wasm32.report.md"),
        "x86_64 dev painted": dyn(b / "dynamic-debug.txt"),
        "x86_64 LTO static": report(b / "lto/x86_64.report.md"),
        "thumbv7em LTO": report(b / "lto/thumbv7em.report.md"),
        "riscv32imac LTO": report(b / "lto/riscv32.report.md"),
        "wasm32 LTO": report(b / "lto/wasm32.report.md"),
    }


old, new = cols("base"), cols("new")
names = list(old)
print("| function | " + " | ".join(names) + " |")
print("|---|" + "---|" * len(names))
for fn in FUNCS:
    for s in SETS:
        k = f"{fn}_{s}"
        cells = []
        for c in names:
            a, b = old[c].get(k), new[c].get(k)
            if a is None or b is None:
                cells.append("n/a")
            elif a == b:
                cells.append(f"{a:,} (=)")
            else:
                cells.append(f"{a:,} → {b:,} ({(b - a) / 1024:+.1f} KB)")
        print(f"| `{k}` | " + " | ".join(cells) + " |")

readme = Path(sys.argv[2]) if len(sys.argv) > 2 else HERE.parent.parent.parent / "tools/stack/README.md"
if readme.exists():
    print("\nBase (b3a6444) against the first table of tools/stack/README.md (default profile):")
    mism = 0
    ncols = ["x86_64 static", "x86_64 painted", "thumbv7em", "riscv32imac", "wasm32", "x86_64 dev painted"]
    for line in open(readme):
        m = re.match(r"\| `(\w+)` \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \|", line)
        if not m:
            continue
        k = m.group(1)
        for c, v in zip(ncols, m.groups()[1:]):
            v = int(v.replace(",", ""))
            if old[c].get(k) != v:
                mism += 1
                print(f"  {k} {c}: README {v:,}, base run {old[c].get(k)}")
    print(f"  {mism} mismatches")
    print("Base (b3a6444) against the fat-LTO table of tools/stack/README.md:")
    mism, seen = 0, 0
    lcols = ["x86_64 LTO static", "thumbv7em LTO", "riscv32imac LTO", "wasm32 LTO"]
    for line in open(readme):
        m = re.match(r"\| `(\w+)_44` / `65` / `87` \| (.+) \|\s*$", line)
        if not m:
            continue
        fn, cells = m.group(1), [c.strip() for c in m.group(2).split("|")]
        for c, v in zip(lcols, cells):
            for st, x in zip(SETS, v.split("/")):
                seen += 1
                x = int(x.strip().replace(",", ""))
                if old[c].get(f"{fn}_{st}") != x:
                    mism += 1
                    print(f"  {fn}_{st} {c}: README {x:,}, base run {old[c].get(f'{fn}_{st}')}")
    print(f"  {mism} mismatches of {seen}")
