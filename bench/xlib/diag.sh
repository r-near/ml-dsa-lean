#!/usr/bin/env bash
# Run-to-run stability diagnostic for one xbench binary (bench/xlib/README.md, "Why the contention monitor"). Linux only. Run from bench/xlib/:
#   diag.sh OUT VARIANT [CELLS]
# OUT holds xbench-VARIANT (from `xb.sh build`). CELLS is the --only filter (default: ours, its prepared-key extras and
# fips204). On one idle core it runs the same `time --sets 65 --shuffle 1` several ways and writes OUT/diag-VARIANT-*.tsv:
#   fixed-N    fixed layout (env -i, setarch -R), with the interop gate first, four times
#   aslr-N     the same with address-space randomization on, four times
#   nogate-N   fixed layout, without the interop gate (--skip-gate), four times
#   pad-P      fixed layout, no gate, the inputs' heap addresses shifted by P bytes (--heap-pad), P = 0, 256, ..., 3840
#   sibload-N  fixed layout, no gate, while another xbench keeps the core's hyper-thread sibling busy, twice
# Then prints, per cell, the median µs of every run, one column per run, and per run the largest sibling-busy % the
# contention monitor saw.
set -o pipefail
cd "$(dirname "$0")" || exit 1
OUT=${1:?OUT}; V=${2:?VARIANT}; CELLS=${3:-ours+,fips204}
BIN="$OUT/xbench-$V"
[ -x "$BIN" ] || { echo "no $BIN"; exit 1; }
ARGS="time --sets 65 --only $CELLS --shuffle 1 --rounds 3 --round-secs 0.1 --warm-secs 0.1 --lat 0"
CPU=$(python3 - "${HT_OFFSET:-$(( $(nproc) / 2 ))}" <<'PY'
import sys, time
HT = int(sys.argv[1])
def snap():
    d = {}
    for l in open("/proc/stat"):
        if l.startswith("cpu") and l[3].isdigit():
            f = l.split(); k = int(f[0][3:]); v = list(map(int, f[1:])); d[k] = (sum(v), v[3] + v[4])
    return d
a = snap(); time.sleep(3); b = snap()
busy = {k: 1 - (b[k][1] - a[k][1]) / max(1, (b[k][0] - a[k][0])) for k in a}
print(sorted(range(1, HT), key=lambda i: busy[i] + busy[i + HT])[0])
PY
)
echo "# diag $V on cpu $CPU, load $(cut -d' ' -f1-3 /proc/loadavg)"
run() { # tag, then the command prefix
  local tag=$1; shift
  "$@" "$BIN" $ARGS $EXTRA >"$OUT/diag-$V-$tag.tsv" 2>/dev/null || { echo "DIAG FAILED $tag"; exit 1; }
}
for i in 1 2 3 4; do EXTRA="" run "fixed-$i" env -i PATH="$PATH" setarch -R taskset -c "$CPU"; done
for i in 1 2 3 4; do EXTRA="" run "aslr-$i" env -i PATH="$PATH" taskset -c "$CPU"; done
for i in 1 2 3 4; do EXTRA="--skip-gate" run "nogate-$i" env -i PATH="$PATH" setarch -R taskset -c "$CPU"; done
for p in $(seq 0 256 3840); do EXTRA="--skip-gate --heap-pad $p" run "pad-$p" env -i PATH="$PATH" setarch -R taskset -c "$CPU"; done
SIB=$(tr ',-' '\n\n' <"/sys/devices/system/cpu/cpu$CPU/topology/thread_siblings_list" | grep -vx "$CPU" | head -1)
for i in 1 2; do
  taskset -c "$SIB" "$BIN" time --sets 65 --only zzz --rounds 1000 --skip-gate >/dev/null 2>&1 &
  LOADPID=$!; sleep 2
  EXTRA="--skip-gate" run "sibload-$i" env -i PATH="$PATH" setarch -R taskset -c "$CPU"
  kill "$LOADPID"; wait "$LOADPID" 2>/dev/null
done
python3 - "$OUT" "$V" <<'PY'
import sys, re
from pathlib import Path
out, v = Path(sys.argv[1]), sys.argv[2]
def key(p):
    t = p.stem[len(f"diag-{v}-"):]
    kind, n = t.rsplit("-", 1)
    return (["fixed", "aslr", "nogate", "pad", "sibload"].index(kind), int(n))
files = sorted(out.glob(f"diag-{v}-*.tsv"), key=key)
cols, cells, sib = [], {}, {}
for f in files:
    tag = f.stem[len(f"diag-{v}-"):]
    cols.append(tag)
    for line in open(f):
        x = line.rstrip("\n").split("\t")
        if x[0] == "ROW" and x[1] != "label":
            cells.setdefault(f"{x[3]} {x[4]}", {})[tag] = float(x[5]) / 1000
            if len(x) > 16 and x[16] != "NaN":
                sib[tag] = max(sib.get(tag, 0.0), float(x[16]))
print("cell\t" + "\t".join(cols))
for c, d in cells.items():
    vals = [d.get(t) for t in cols]
    lo, hi = min(x for x in vals if x), max(x for x in vals if x)
    print(c + "\t" + "\t".join("" if x is None else f"{x:.1f}" for x in vals) + f"\tmax/min {hi / lo:.2f}")
print("max sibling busy %\t" + "\t".join(f"{sib.get(t, float('nan')):.0f}" for t in cols))
PY
echo "DIAG OK $V"
