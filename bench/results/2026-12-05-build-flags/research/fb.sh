#!/usr/bin/env bash
# FMA / target-feature study: bench/xlib/xb.sh with more build variants, only ours and the aws-lc-rs control, cores
# rotated per pass, and a "primed" arm. Run from the repository root (Linux x86_64, on the build box):
#   bash bench/results/2026-12-05-build-flags/research/fb.sh build OUT [VAR...]      build bench/xlib's xbench per variant -> OUT/xbench-VARIANT
#   bash bench/results/2026-12-05-build-flags/research/fb.sh run OUT PASSES [VAR...] PASSES passes; per pass, every variant at once, each on its own idle
#                                                   physical core (sibling idle at the start), the core assignment rotated
#                                                   per pass; in each variant: the gate, then ours and aws-lc-rs each in a
#                                                   fresh process (--skip-gate --exclusive, order shuffled), as xb.sh does
#                                                   -> OUT/out-VARIANT-PASS.tsv; then ours once more in a process that ran
#                                                   the interop gate first (gate calls every library, AVX2 code included:
#                                                   the "primed" state of bench/results/2026-11-06.md "Process state")
#                                                   -> OUT/out-VARIANT~primed-PASS.tsv
# PRELOAD=/path/xinuse_shim.so (bench/results/2026-12-05-build-flags/research/xinuse_shim.c) runs every process with that shim and SHIM_VZU=1: vzeroupper
# at every clock read, so ours is timed with the upper ymm state clean (see REPORT.md); NOPRIMED=1 skips the primed arm.
# Differences from xb.sh: the variant list, IMPLS (default "ours aws-lc-rs"), core rotation, the primed arm. The timing
# options, env -i / setarch -R / taskset placement, contention monitor and TSV format are xb.sh's.
set -o pipefail
ROOT=$(cd "$(dirname "$0")/../../../.." && pwd)
# OUT ($2) and PRELOAD are taken relative to the caller's directory, so resolve them before the cd below.
abspath() { case $1 in /*) printf '%s\n' "$1" ;; *) printf '%s/%s\n' "$PWD" "$1" ;; esac; }
if [ -n "${2:-}" ]; then set -- "$1" "$(abspath "$2")" "${@:3}"; fi
if [ -n "${PRELOAD:-}" ]; then PRELOAD=$(abspath "$PRELOAD"); fi
cd "$ROOT/bench/xlib" || exit 1
NC="-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y"
TIME_ARGS=${TIME_ARGS:---rounds 7 --round-secs 0.12 --warm-secs 0.3 --lat 1}
IMPLS=${IMPLS:-ours aws-lc-rs}
ALL="release sse41 sse42 avx fma avx2 avx2fma v2 v3 relnc ncbase nearcore nearcore-avx2"
load() { cut -d' ' -f1-3 /proc/loadavg; }
pick() { # json bin dest
  python3 - "$1" "$2" "$3" <<'PY'
import json, shutil, sys
exe = None
for line in open(sys.argv[1]):
    try:
        m = json.loads(line)
    except ValueError:
        continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"] == sys.argv[2]:
        exe = m["executable"]
shutil.copy(exe, sys.argv[3])
PY
}
variant() { # name -> PROFILE, RF
  case $1 in
    release) PROFILE=release; RF="" ;;
    sse41) PROFILE=release; RF="-Ctarget-feature=+sse4.1" ;;
    sse42) PROFILE=release; RF="-Ctarget-feature=+sse4.2" ;;
    avx) PROFILE=release; RF="-Ctarget-feature=+avx" ;;
    fma) PROFILE=release; RF="-Ctarget-feature=+fma" ;;
    avx2) PROFILE=release; RF="-Ctarget-feature=+avx2" ;;
    avx2fma) PROFILE=release; RF="-Ctarget-feature=+avx2,+fma" ;;
    v2) PROFILE=release; RF="-Ctarget-cpu=x86-64-v2" ;;
    v3) PROFILE=release; RF="-Ctarget-cpu=x86-64-v3" ;;
    relnc) PROFILE=release; RF="$NC" ;;
    ncbase) PROFILE=nearcore; RF="" ;;
    nearcore) PROFILE=nearcore; RF="$NC" ;;
    nearcore-avx2) PROFILE=nearcore; RF="$NC -Ctarget-feature=+avx,+avx2" ;;
    *) echo "unknown variant $1"; exit 2 ;;
  esac
}
onepass() { # variant pass [command prefix...]
  local v=$1 p=$2; shift 2
  local f="$OUT/out-$v-$p.tsv"
  "$@" "$OUT/xbench-$v" interop --label "$v" >"$f" 2>/dev/null || return 1
  local imps
  imps=$(echo $IMPLS | python3 -c "import random,sys; l=sys.stdin.read().split(); random.Random($p).shuffle(l); print(' '.join(l))") || return 1
  for imp in $imps; do
    "$@" "$OUT/xbench-$v" time --label "$v" --shuffle "$p" --skip-gate --exclusive --only "$imp" $TIME_ARGS >>"$f" 2>/dev/null || return 1
  done
  echo "# PASS DONE impls=$(echo $imps | tr ' ' ',')" >>"$f"
  [ "${NOPRIMED:-0}" = 1 ] && return 0
  # primed arm: the gate in the same process, then ours alone
  "$@" "$OUT/xbench-$v" time --label "$v~primed" --shuffle "$p" --exclusive --only ours $TIME_ARGS >"$OUT/out-$v~primed-$p.tsv" 2>/dev/null || return 1
}
case "$1" in
build)
  OUT=${2:?OUT}; shift 2; mkdir -p "$OUT"
  for v in ${*:-$ALL}; do
    variant "$v"
    echo "== build $v: profile=$PROFILE RUSTFLAGS='$RF' $(date -u +%T)"
    RUSTFLAGS="$RF" cargo build --locked --profile "$PROFILE" --bin xbench --message-format=json-render-diagnostics >"$OUT/build-$v.json" || exit 1
    pick "$OUT/build-$v.json" xbench "$OUT/xbench-$v" || exit 1
    rm -f "$OUT/build-$v.json"
  done
  rustc --version | tee "$OUT/rustc.txt"
  (cd "$OUT" && for v in ${*:-$ALL}; do cksum "xbench-$v"; done) | tee "$OUT/cksum.txt"
  echo "FB BUILD OK"
  ;;
run)
  OUT=${2:?OUT}; PASSES=${3:?PASSES}; shift 3
  VARS=${*:-$ALL}; set -- $VARS; names=("$@"); n=${#names[@]}
  echo "# $(uname -sm) $(date -u +%FT%TZ) passes=$PASSES variants=$VARS impls='$IMPLS' args=$TIME_ARGS preload='${PRELOAD:-}' load $(load)"
  for p in $(seq "$PASSES"); do
    CORES=$(python3 - "$n" "${HT_OFFSET:-$(( $(nproc) / 2 ))}" <<'PY'
import sys, time
N, HT = int(sys.argv[1]), int(sys.argv[2])
def snap():
    d = {}
    for l in open("/proc/stat"):
        if l.startswith("cpu") and l[3].isdigit():
            f = l.split(); k = int(f[0][3:]); v = list(map(int, f[1:])); d[k] = (sum(v), v[3] + v[4])
    return d
a = snap(); time.sleep(3); b = snap()
busy = {k: 1 - (b[k][1] - a[k][1]) / max(1, (b[k][0] - a[k][0])) for k in a}
print(" ".join(str(i) for i in sorted(sorted(range(1, HT), key=lambda i: busy[i] + busy[i + HT])[:N])))
PY
)
    cores=($CORES)
    echo "# pass $p cores $CORES $(date -u +%T) load $(load)"
    pids=()
    for k in $(seq 0 $((n - 1))); do
      v=${names[$k]}; cpu=${cores[$(( (k + p) % n ))]}
      ( echo "== $v pass $p cpu $cpu"
        onepass "$v" "$p" env -i PATH="$PATH" ${PRELOAD:+LD_PRELOAD=$PRELOAD SHIM_VZU=1} setarch -R taskset -c "$cpu" || { echo "FAILED $v pass $p"; exit 1; } ) &
      pids+=($!)
    done
    rc=0; for q in "${pids[@]}"; do wait "$q" || rc=1; done
    [ $rc -eq 0 ] || { echo "FB RUN FAILED pass $p"; exit 1; }
  done
  echo "FB RUN OK load $(load)"
  ;;
*) sed -n '2,15p' "$0"; exit 2 ;;
esac
