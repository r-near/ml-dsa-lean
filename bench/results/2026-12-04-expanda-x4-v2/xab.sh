#!/usr/bin/env bash
# Interleaved A/B of two trees (b3a6444, scalar ExpandA in KeyGen / pk_from_sk / prepare_sk_into, and the 4-way one)
# with bench/'s `bench` binary plus xbench/ (pk_from_sk, signing_key, an aws-lc-rs control). Adapted from
# bench/results/2026-12-03-zeroize-fix/zab.sh (same pinning, padding, interleaving and output format). Run from the
# root of a checkout; this directory must be in it (xbench/ refers to the crate and bench/ by relative path).
#   xab.sh build TREE              build bench and xbench in each variant, keep them as $AB/{bench,xbench}-TREE-VARIANT
#   xab.sh micro TREE              build xmicro (ExpandA alone, `internals` feature) per variant as $AB/xmicro-TREE-VARIANT
#   xab.sh run CPU PASSES NAME...  (START=k: number the passes from k, to continue a cut-off run) run every kept TREE-VARIANT NAME once per pass (order rotated each pass), pinned to CPU
#                                  (Linux; on macOS CPU is ignored); per-pass TSVs out-TAG-NAME-PASS.tsv
#   xab.sh cores N                 the N idlest physical cores (Linux)
#   xab.sh pass CPU P VARIANT...   (run 2) one pass P on CPU: for each VARIANT (rotated by P) old-VARIANT and new-VARIANT
#                                  back to back, in an order that alternates with P; one invocation per binary and set,
#                                  and every invocation logs an INV line
#                                  with its wall, user and sys seconds and the busy fraction of CPU's hyper-thread sibling
# Variants: Linux x86_64: plain (no RUSTFLAGS), nc (nearcore's x86_64 RUSTFLAGS), avx2 (nc plus -Ctarget-feature=+avx,+avx2);
#           macOS: mac (no RUSTFLAGS). All with bench/'s nearcore profile and overflow checks, as bench/ab.sh.
set -o pipefail
AB=${AB:-$HOME/rx/scratch/xab}
mkdir -p "$AB"
HERE=bench/results/2026-12-04-expanda-x4-v2
NC="-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y"
ONLY="ours keygen,ours sign-det,ours sign-hedged,ours verify,ours+prepared-vk verify,ours+verifying-key,aws-lc-rs keygen,aws-lc-rs verify"
load() { if [ -r /proc/loadavg ]; then cut -d' ' -f1-3 /proc/loadavg; else sysctl -n vm.loadavg; fi; }
variants() { if [ "$(uname -s)" = Linux ]; then echo "${VARIANTS:-plain nc avx2}"; else echo mac; fi; }
flags() { case $1 in nc) echo "$NC" ;; avx2) echo "$NC -Ctarget-feature=+avx,+avx2" ;; *) echo "" ;; esac; }
pick() { # bin json dest
  python3 - "$2" "$3" "$1" <<'PY'
import json, shutil, sys
exe = None
for line in open(sys.argv[1]):
    try:
        m = json.loads(line)
    except ValueError:
        continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"] == sys.argv[3]:
        exe = m["executable"]
shutil.copy(exe, sys.argv[2])
print("->", sys.argv[2])
PY
}
lock() { [ -e $HERE/xbench/Cargo.lock ] || cp bench/Cargo.lock $HERE/xbench/Cargo.lock; }
case "$1" in
cores)
  python3 - "${2:-1}" "${HT_OFFSET:-$(( $(nproc) / 2 ))}" <<'PY'
import sys, time
N, HT = int(sys.argv[1]), int(sys.argv[2])
def snap():
    d = {}
    for l in open("/proc/stat"):
        if l.startswith("cpu") and l[3].isdigit():
            f = l.split(); n = int(f[0][3:]); v = list(map(int, f[1:])); d[n] = (sum(v), v[3] + v[4])
    return d
a = snap(); time.sleep(3); b = snap()
busy = {n: 1 - (b[n][1] - a[n][1]) / max(1, (b[n][0] - a[n][0])) for n in a}
print(" ".join(str(i) for i in sorted(range(1, HT), key=lambda i: busy[i] + busy[i + HT])[:N]))
PY
  ;;
build)
  T=$2; lock
  for v in $(variants); do
    RF=$(flags $v)
    echo "== build $T-$v RUSTFLAGS='$RF'"
    (cd bench && CARGO_PROFILE_NEARCORE_OVERFLOW_CHECKS=true RUSTFLAGS="$RF" cargo build --profile nearcore --bin bench \
        --message-format=json-render-diagnostics >"$AB/build-bench-$T-$v.json") || exit 1
    pick bench "$AB/build-bench-$T-$v.json" "$AB/bench-$T-$v" || exit 1
    (cd $HERE/xbench && CARGO_PROFILE_NEARCORE_OVERFLOW_CHECKS=true RUSTFLAGS="$RF" cargo build --profile nearcore --bin xbench \
        --message-format=json-render-diagnostics >"$AB/build-xbench-$T-$v.json") || exit 1
    pick xbench "$AB/build-xbench-$T-$v.json" "$AB/xbench-$T-$v" || exit 1
  done
  rustc --version | tee "$AB/rustc-$T.txt"
  ;;
micro)
  T=$2; lock
  for v in $(variants); do
    RF=$(flags $v)
    echo "== build xmicro $T-$v RUSTFLAGS='$RF'"
    (cd $HERE/xbench && CARGO_PROFILE_NEARCORE_OVERFLOW_CHECKS=true RUSTFLAGS="$RF" cargo build --profile nearcore --bin xmicro \
        --features internals --message-format=json-render-diagnostics >"$AB/build-xmicro-$T-$v.json") || exit 1
    pick xmicro "$AB/build-xmicro-$T-$v.json" "$AB/xmicro-$T-$v" || exit 1
  done
  ;;
run)
  # PAD (bytes of environment padding, Linux): every binary runs under `env -i PAD=xxx... setarch -R`, at one fixed stack
  # offset with ASLR off, as bench/ab.sh. TAG names the output set (default pad$PAD).
  CPU=$2; PASSES=$3; shift 3
  names=("$@"); n=${#names[@]}
  WRAP=""
  if [ "$(uname -s)" = Linux ]; then
    PADV=$(head -c "${PAD:-0}" /dev/zero | tr '\0' x)
    WRAP="env -i PATH=$PATH PAD=$PADV setarch -R taskset -c $CPU"
  fi
  TAG=${TAG:-pad${PAD:-0}}
  echo "# $(uname -sm) $(date -u +%FT%TZ) tag=$TAG cpu=$CPU pad=${PAD:-0} passes=$PASSES rounds=${ROUNDS:-7} load $(load)"
  for p in $(seq "${START:-1}" $(( ${START:-1} + PASSES - 1 ))); do
    for k in $(seq 0 $((n - 1))); do
      nm=${names[$(( (k + p) % n ))]}
      echo "== $TAG pass $p $nm $(date -u +%T) load $(load)"
      $WRAP "$AB/bench-$nm" --label "xab-$nm" --sets 44,65,87 --rounds "${ROUNDS:-7}" --only "$ONLY" >"$AB/out-$TAG-$nm-$p.tsv" 2>/dev/null || exit 1
      $WRAP "$AB/xbench-$nm" --label "xab-$nm" --rounds "${ROUNDS:-7}" >>"$AB/out-$TAG-$nm-$p.tsv" || exit 1
    done
  done
  echo "XAB RUN DONE $TAG load $(load)"
  ;;
pass)
  # Linux only. TAG names the output set (default pad$PAD); TSVs as in `run`.
  CPU=$2; P=$3; shift 3
  vs=("$@"); n=${#vs[@]}
  SIB=$(( CPU + ${HT_OFFSET:-$(( $(nproc) / 2 ))} ))
  PADV=$(head -c "${PAD:-0}" /dev/zero | tr '\0' x)
  TAG=${TAG:-pad${PAD:-0}}
  busy() { awk -v c="cpu$1" '$1==c {t=0; for(i=2;i<=NF;i++) t+=$i; print t, $5+$6}' /proc/stat; }
  inv() { # label outfile cmd...: run cmd pinned, append stdout to outfile, log INV line
    local lab=$1 out=$2 w u sy st0 si0 st1 si1; shift 2
    read -r st0 si0 <<<"$(busy $SIB)"
    ( TIMEFORMAT='%R %U %S'; { time env -i PATH=$PATH PAD=$PADV setarch -R taskset -c $CPU "$@" >>"$out" 2>/dev/null; } 2>"$AB/.time-$TAG" ) || return 1
    read -r st1 si1 <<<"$(busy $SIB)"
    read -r w u sy < "$AB/.time-$TAG"
    awk -v l="$lab" -v w=$w -v u=$u -v s=$sy -v a=$((st1 - st0)) -v i=$((si1 - si0)) -v c=$CPU -v sb=$SIB \
      'BEGIN { printf "INV %s cpu=%d sib=%d wall=%s user=%s sys=%s cpu_over_wall=%.3f sib_busy=%.3f\n", l, c, sb, w, u, s, (u+s)/w, (a>0 ? 1-i/a : 0) }'
  }
  echo "# $(uname -sm) $(date -u +%FT%TZ) tag=$TAG cpu=$CPU sib=$SIB pass=$P pad=${PAD:-0} rounds=${ROUNDS:-7} load $(load)"
  for k in $(seq 0 $((n - 1))); do
    v=${vs[$(( (k + P) % n ))]}
    if [ $((P % 2)) = 0 ]; then pair="old-$v new-$v"; else pair="new-$v old-$v"; fi
    for nm in $pair; do
      echo "== $TAG pass $P $nm $(date -u +%T) load $(load)"
      : >"$AB/out-$TAG-$nm-$P.tsv"
      for st in 44 65 87; do  # one invocation per set and binary: a busy sibling then costs one set's cells, not all
        inv "$TAG $P $nm bench $st" "$AB/out-$TAG-$nm-$P.tsv" "$AB/bench-$nm" --label "xab-$nm" --sets $st --rounds "${ROUNDS:-7}" --only "$ONLY" || exit 1
        inv "$TAG $P $nm xbench $st" "$AB/out-$TAG-$nm-$P.tsv" "$AB/xbench-$nm" --label "xab-$nm" --sets $st --rounds "${ROUNDS:-7}" || exit 1
      done
    done
  done
  echo "XAB PASS DONE $TAG $P load $(load)"
  ;;
*) sed -n 2,16p "$0"; exit 2 ;;
esac
