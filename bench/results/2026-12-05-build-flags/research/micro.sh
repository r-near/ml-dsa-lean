#!/usr/bin/env bash
# Step-level micro benchmark (bench/src/bin/micro.rs) of ours for several target-feature sets, cargo's release profile (as
# the `release` xbench variant), each binary run in turn on the same idle core (sibling idle at the start), REPS times
# in rotated order. Run from the repository root on Linux x86_64: bash bench/results/2026-12-05-build-flags/research/micro.sh OUT [REPS] [VAR...]
set -o pipefail
OUT=${1:?OUT}; REPS=${2:-2}; shift 2
VARS=${*:-base sse41 sse42 avx avx2}
mkdir -p "$OUT" && OUT=$(cd "$OUT" && pwd) || exit 1   # absolute, since the build below runs in bench/
rf() { case $1 in base) echo "";; sse41) echo "-Ctarget-feature=+sse4.1";; sse42) echo "-Ctarget-feature=+sse4.2";;
  avx) echo "-Ctarget-feature=+avx";; fma) echo "-Ctarget-feature=+fma";; avx2) echo "-Ctarget-feature=+avx2";; *) echo "bad $1" >&2; exit 2;; esac; }
for v in $VARS; do
  (cd bench && RUSTFLAGS="$(rf $v)" cargo build --release --bin micro --features internals --message-format=json-render-diagnostics >"$OUT/$v.json") || exit 1
  python3 - "$OUT/$v.json" "$OUT/micro-$v" <<'PY' || exit 1
import json, shutil, sys
exe = None
for line in open(sys.argv[1]):
    try:
        m = json.loads(line)
    except ValueError:
        continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"] == "micro":
        exe = m["executable"]
shutil.copy(exe, sys.argv[2])
PY
  rm -f "$OUT/$v.json"
done
CPU=$(python3 - <<'PY'
import time, os
HT = os.cpu_count() // 2
def snap():
    d = {}
    for l in open("/proc/stat"):
        if l.startswith("cpu") and l[3].isdigit():
            f = l.split(); k = int(f[0][3:]); v = list(map(int, f[1:])); d[k] = (sum(v), v[3] + v[4])
    return d
a = snap(); time.sleep(3); b = snap()
busy = {k: 1 - (b[k][1] - a[k][1]) / max(1, (b[k][0] - a[k][0])) for k in a}
print(min(range(1, HT), key=lambda i: busy[i] + busy[i + HT]))
PY
)
echo "cpu $CPU"
set -- $VARS; names=("$@"); n=${#names[@]}
for r in $(seq "$REPS"); do
  for k in $(seq 0 $((n - 1))); do
    v=${names[$(( (k + r) % n ))]}
    echo "== $v rep $r $(date -u +%T) load $(cut -d' ' -f1-3 /proc/loadavg)"
    env -i PATH="$PATH" setarch -R taskset -c "$CPU" "$OUT/micro-$v" >"$OUT/micro-$v-$r.txt" || exit 1
  done
done
echo "MICRO OK"
