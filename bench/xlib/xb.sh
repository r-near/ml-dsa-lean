#!/usr/bin/env bash
# Build and run the cross-library benchmark (xbench). Run from bench/xlib/. See README.md and BENCHMARKS.md.
#   xb.sh build OUT                 build every variant of this OS and keep the binaries as OUT/xbench-VARIANT
#   xb.sh run OUT PASSES [VAR...]   interop gate, then PASSES timing passes of each variant. Linux: each variant on its own idle
#                                   physical core, all variants at once, under `env -i ... setarch -R taskset` (fixed stack
#                                   offset, ASLR off); macOS: variants one after the other, the order rotated each pass, unpinned.
#                                   Each pass runs the gate in its own process, then each implementation in its own process,
#                                   in a shuffled order, cells shuffled too (--shuffle PASS). Per-pass TSVs: OUT/out-VARIANT-PASS.tsv
#   xb.sh stack OUT [VAR...]        peak stack of every operation (OUT/stack-VARIANT.tsv)
#   xb.sh size OUT [VAR]            binary-size contribution of each library for ML-DSA-65 (OUT/size-VAR.tsv; default nearcore)
# Variants. Linux x86_64: release (cargo's release profile, no RUSTFLAGS), nearcore (nearcore's [profile.release] and its
# x86_64 RUSTFLAGS) and nearcore-avx2 (the same plus -Ctarget-feature=+avx,+avx2); v3 (release, -Ctarget-cpu=x86-64-v3)
# can be named explicitly. macOS aarch64: release and nearcore (no RUSTFLAGS).
# TIME_ARGS overrides the timing options (default: --rounds 7 --round-secs 0.12 --warm-secs 0.3 --lat 1).
set -o pipefail
cd "$(dirname "$0")" || exit 1
NC="-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y"
TIME_ARGS=${TIME_ARGS:---rounds 7 --round-secs 0.12 --warm-secs 0.3 --lat 1}
load() { if [ -r /proc/loadavg ]; then cut -d' ' -f1-3 /proc/loadavg; else sysctl -n vm.loadavg; fi; }
if [ "$(uname -s)" = Linux ]; then ALL="release nearcore nearcore-avx2"; else ALL="release nearcore"; fi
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
variant() { # name -> sets PROFILE and RF
  case $1 in
    release) PROFILE=release; RF="" ;;
    v3) PROFILE=release; RF="-Ctarget-cpu=x86-64-v3" ;;
    nearcore) PROFILE=nearcore; RF=""; [ "$(uname -s)" = Linux ] && RF="$NC" ;;
    nearcore-avx2) PROFILE=nearcore; RF="$NC -Ctarget-feature=+avx,+avx2" ;;
    *) echo "unknown variant $1"; exit 2 ;;
  esac
}
# One pass of one variant: the interop gate in its own process, then every implementation in its own process (in an order
# shuffled per pass), all appended to OUT/out-VARIANT-PASS.tsv. One process per implementation, because on x86_64 the
# baseline (SSE2) Rust builds run in two speed states depending on which other libraries' code ran earlier in the process
# (bench/results/2026-11-06.md, "Process state"); a fresh process is the state a program using one library is in. The
# pass ends with "# PASS DONE impls=..." once every process has succeeded.
onepass() { # variant pass [command prefix...]
  local v=$1 p=$2; shift 2
  local f="$OUT/out-$v-$p.tsv"
  "$@" "$OUT/xbench-$v" interop --label "$v" >"$f" 2>/dev/null || return 1
  local imps
  imps=$("$OUT/xbench-$v" impls | python3 -c "import random,sys; l=sys.stdin.read().split(); random.Random($p).shuffle(l); print(' '.join(l))") || return 1
  [ -n "$imps" ] || return 1
  for imp in $imps; do
    "$@" "$OUT/xbench-$v" time --label "$v" --shuffle "$p" --skip-gate --exclusive --only "$imp" $TIME_ARGS >>"$f" 2>/dev/null || return 1
  done
  # Pass-level completion marker, only after every implementation's process succeeded (xtable.py check).
  echo "# PASS DONE impls=$(echo $imps | tr ' ' ',')" >>"$f"
}
case "$1" in
build)
  OUT=${2:?OUT}; mkdir -p "$OUT"
  for v in $ALL; do
    variant "$v"
    echo "== build $v: profile=$PROFILE RUSTFLAGS='$RF'"
    RUSTFLAGS="$RF" cargo build --locked --profile "$PROFILE" --bin xbench --message-format=json-render-diagnostics >"$OUT/build-$v.json" || exit 1
    pick "$OUT/build-$v.json" xbench "$OUT/xbench-$v" || exit 1
    rm -f "$OUT/build-$v.json"
  done
  rustc --version | tee "$OUT/rustc.txt"
  (cd "$OUT" && for v in $ALL; do cksum "xbench-$v"; done) | tee "$OUT/cksum.txt"
  echo "XB BUILD OK"
  ;;
run)
  OUT=${2:?OUT}; PASSES=${3:?PASSES}; shift 3
  VARS=${*:-$ALL}
  echo "# $(uname -sm) $(date -u +%FT%TZ) passes=$PASSES variants=$VARS args=$TIME_ARGS load $(load)"
  if [ "$(uname -s)" = Linux ]; then
    n=$(echo "$VARS" | wc -w)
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
print(" ".join(str(i) for i in sorted(range(1, HT), key=lambda i: busy[i] + busy[i + HT])[:N]))
PY
)
    echo "# cores (each with its hyper-thread sibling idle at the start): $CORES"
    set -- $CORES
    pids=()
    for v in $VARS; do
      cpu=$1; shift
      (
        for p in $(seq "$PASSES"); do
          echo "== $v pass $p cpu $cpu $(date -u +%T) load $(load)"
          onepass "$v" "$p" env -i PATH="$PATH" setarch -R taskset -c "$cpu" || { echo "FAILED $v pass $p"; exit 1; }
          grep -E "INTEROP OK|TIME DONE" "$OUT/out-$v-$p.tsv" | tr '\n' ' '; echo
        done
      ) &
      pids+=($!)
    done
    rc=0; for p in "${pids[@]}"; do wait "$p" || rc=1; done
    [ $rc -eq 0 ] || { echo "XB RUN FAILED"; exit 1; }
  else
    set -- $VARS; names=("$@"); n=${#names[@]}
    for p in $(seq "$PASSES"); do
      for k in $(seq 0 $((n - 1))); do
        v=${names[$(( (k + p) % n ))]}
        echo "== $v pass $p $(date -u +%T) load $(load)"
        onepass "$v" "$p" || { echo "XB RUN FAILED $v pass $p"; exit 1; }
        grep -E "INTEROP OK|TIME DONE" "$OUT/out-$v-$p.tsv" | tr '\n' ' '; echo
      done
    done
  fi
  echo "XB RUN OK load $(load)"
  ;;
stack)
  OUT=${2:?OUT}; shift 2
  for v in ${*:-$ALL}; do
    "$OUT/xbench-$v" stack --label "$v" >"$OUT/stack-$v.tsv" 2>/dev/null || { echo "XB STACK FAILED $v"; exit 1; }
    grep -E "INTEROP OK|STACK DONE" "$OUT/stack-$v.tsv"
  done
  echo "XB STACK OK"
  ;;
size)
  # Each src/bin/size-LIB.rs does ML-DSA-65 keygen, sign and verify through one library; built with the variant's profile
  # and flags (default nearcore), symbols stripped. Contribution = file size minus size-none's.
  OUT=${2:?OUT}; v=${3:-nearcore}; variant "$v"; mkdir -p "$OUT"
  UP=$(echo "$PROFILE" | tr a-z A-Z)
  env "CARGO_PROFILE_${UP}_STRIP=symbols" RUSTFLAGS="$RF" cargo build --locked --profile "$PROFILE" --bins --message-format=json-render-diagnostics >"$OUT/size-build.json" || exit 1
  python3 - "$OUT/size-build.json" "$v" <<'PY' | tee "$OUT/size-$v.tsv"
import json, os, sys
exe = {}
for line in open(sys.argv[1]):
    try:
        m = json.loads(line)
    except ValueError:
        continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"].startswith("size-"):
        exe[m["target"]["name"][5:]] = os.path.getsize(m["executable"])
base = exe.pop("none")
print(f"SIZE\t{sys.argv[2]}\tnone\t{base}\t0")
for k, s in sorted(exe.items()):
    print(f"SIZE\t{sys.argv[2]}\t{k}\t{s}\t{s - base}")
PY
  rm -f "$OUT/size-build.json"
  echo "XB SIZE OK"
  ;;
*)
  sed -n '2,13p' "$0"; exit 2 ;;
esac
