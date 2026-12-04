#!/usr/bin/env python3
"""The static bound check of the stack-clearing wrappers (`zeroize` feature), for one walked binary.

Input: a tools/stack walker report of a stackbin built with `--features zeroize`, walked with
WALKER_ROOTS=ml_dsa_lean::api::shims::,zeroize::stack::zeroize_stack (static-bound.sh, lone.sh). For each wrapped function f
with clearing size N_f (src/api_cleared.rs, `stack_clear_bytes`):
  (a) the frame of `zeroize_stack::<N_f>` in the binary is at least N_f bytes (the zeroed buffer really is in the frame);
  (b) depth(shims::f) + red zone + 64 + MARGIN <= N_f. depth is the walker's worst case including panic paths (return
      addresses included on x86_64); the red zone is 128 bytes on x86_64 and 0 on aarch64; 64 bytes allow for the clearing
      frame's header above its buffer; MARGIN (16 KiB) is the required slack.
The walk must be sound: no reachable function without a frame size, no indirect call, no self-call, no cycle (the walker's
four counters must all be 0). Every table entry must have a root in the report (unless --partial, for lone.sh).

Prints one row per function (derive-bounds.py reads the depth column) and `BOUND OK` or `BOUND FAIL (n)`; exits 1 on failure.
Usage: python3 -I tools/stack/clear/check-bound.py --report FILE [--red-zone 128] [--label TEXT] [--partial]"""
import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import table  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("--report", required=True)
ap.add_argument("--red-zone", type=int, default=128)
ap.add_argument("--label", default="")
ap.add_argument("--partial", action="store_true", help="check only the functions present in the report (lone.sh)")
a = ap.parse_args()

src = table.text()
margin = table.margin(src)
sizes = table.clearing_sizes(src)
if len(sizes) != 24:
    print(f"[{a.label}] expected 24 table entries in {table.CLEARED}, found {len(sizes)}")
    sys.exit(1)

text = open(a.report).read()
depth, frames = {}, {}
for line in text.splitlines():
    cells = [c.strip() for c in line.strip().strip("|").split("|")]
    if len(cells) < 4 or not cells[1].isdigit():
        continue
    m = re.match(r"(?:ml_dsa_lean::api::)?shims::(\w+)$", cells[0])
    if m:
        depth[m.group(1)] = int(cells[1])
    m = re.match(r"zeroize::stack::zeroize_stack::<(\d+)(?:usize)?>$", cells[0])
    if m:
        frames[int(m.group(1))] = int(cells[3])

fail = 0
for key in ["with no recorded frame size", "containing indirect calls", "that call themselves directly", "Call-graph cycles found"]:
    m = re.search(re.escape(key) + r"[^:]*: (\d+)", text)
    if m is None:
        print(f"[{a.label}] walker counter '{key}' not found"); fail += 1
    elif int(m.group(1)) != 0:
        print(f"[{a.label}] unsound walk: {int(m.group(1))} reachable functions {key}"); fail += 1

print(f"[{a.label}] red zone {a.red_zone}, required slack {margin}")
print("| op | static depth of the call | clearing N | zeroize_stack frame | slack N - (depth + red zone + 64) | peak of cleared call | verdict |")
print("|---|---|---|---|---|---|---|")
for op in sorted(depth):
    n = sizes.get(op)
    if n is None:
        print(f"| {op} | {depth[op]} | not in the table | | | | FAIL |"); fail += 1
        continue
    fr = frames.get(n)
    d = depth[op]
    slack = n - (d + a.red_zone + 64)
    ok = fr is not None and fr >= n and slack >= margin
    peak = max(d, (fr or 0) + (8 if a.red_zone else 0))
    print(f"| {op} | {d} | {n} | {fr} | {slack} | {peak} | {'OK' if ok else 'FAIL'} |")
    fail += not ok
missing = sorted(set(sizes) - set(depth))
if missing and not a.partial:
    print(f"[{a.label}] table entries without a shim root in the report: {missing}"); fail += 1
if not depth:
    print(f"[{a.label}] no shim root in the report"); fail += 1
print(f"[{a.label}] {'BOUND OK' if not fail else f'BOUND FAIL ({fail})'}")
sys.exit(1 if fail else 0)
