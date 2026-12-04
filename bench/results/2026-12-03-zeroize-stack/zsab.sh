#!/usr/bin/env bash
# Interleaved A/B of two trees (main, before the proved zeroize build and its stack clearing, and this branch) with
# bench/'s `bench` binary plus zsbench (pk_from_sk, signing_key). The method of ../2026-12-03-zeroize-fix/zab.sh; see
# README.md. Copy this file's directory into the same place in a checkout of the old tree, run `build` in each checkout
# (from its root), then `run` once with the names of all kept binaries; zs_table.py reads the TSVs.
#   zsab.sh build TREE            build bench and zsbench in each variant, keep them as $AB/{bench,zsbench}-TREE-VARIANT
#   zsab.sh cores N               the N idlest physical cores (Linux)
#   zsab.sh run CPU PASSES NAME...  run every NAME (TREE-VARIANT) once per pass (order rotated each pass), pinned to CPU
#                                 (Linux; on macOS CPU is ignored); per-pass TSVs out-TAG-NAME-PASS.tsv, then the TSVs on stdout
# Variants: Linux x86_64: nc (nearcore profile, nearcore's x86_64 RUSTFLAGS, overflow checks) and nc-z (the same with the
#           crate's `zeroize` feature). macOS: mac (nearcore profile, overflow checks, no RUSTFLAGS) and mac-z.
set -o pipefail
AB=${AB:-$HOME/rx/scratch/zsab}
mkdir -p "$AB"
HERE=bench/results/2026-12-03-zeroize-stack
NC="-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y"
ONLY="ours keygen,ours sign-det,ours sign-hedged,ours verify,aws-lc-rs keygen,aws-lc-rs sign-hedged,aws-lc-rs verify"
if [ "$(uname -s)" = Linux ]; then VARIANTS="nc nc-z"; else VARIANTS="mac mac-z"; fi
load() { if [ -r /proc/loadavg ]; then cut -d' ' -f1-3 /proc/loadavg; else sysctl -n vm.loadavg; fi; }
pick() { # json bin-name dest
  python3 - "$1" "$3" "$2" <<'PY'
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
  T=$2
  # zsbench is its own workspace; it uses bench/'s lockfile (the same dependencies), copied in for the build only.
  cp bench/Cargo.lock "$HERE/zsbench/Cargo.lock"
  trap 'rm -f "$HERE/zsbench/Cargo.lock"' EXIT
  for v in $VARIANTS; do
    RF=""; FB=""; FZ=""
    [ "$(uname -s)" = Linux ] && RF="$NC"
    case $v in *-z) FB="--features ml-dsa-lean/zeroize"; FZ="--features zeroize" ;; esac
    echo "== build $T-$v RUSTFLAGS='$RF' $FB"
    (cd bench && CARGO_PROFILE_NEARCORE_OVERFLOW_CHECKS=true RUSTFLAGS="$RF" cargo build --locked --profile nearcore --bin bench $FB \
        --message-format=json-render-diagnostics >"$AB/build-bench-$T-$v.json") || exit 1
    pick "$AB/build-bench-$T-$v.json" bench "$AB/bench-$T-$v" || exit 1
    (cd "$HERE/zsbench" && CARGO_PROFILE_NEARCORE_OVERFLOW_CHECKS=true RUSTFLAGS="$RF" cargo build --profile nearcore $FZ \
        --message-format=json-render-diagnostics >"$AB/build-zsbench-$T-$v.json") || exit 1
    pick "$AB/build-zsbench-$T-$v.json" zsbench "$AB/zsbench-$T-$v" || exit 1
  done
  rustc --version | tee "$AB/rustc-$T.txt"
  echo "ZSAB BUILD DONE $T"
  ;;
run)
  # PAD (bytes of environment padding, Linux): every binary runs under `env -i PAD=xxx... setarch -R`, at one fixed stack
  # offset with ASLR off, as bench/ab.sh does. TAG names the output set (default pad$PAD, or "mac" on macOS).
  CPU=$2; PASSES=$3; shift 3
  names=("$@"); n=${#names[@]}
  WRAP=""
  if [ "$(uname -s)" = Linux ]; then
    PADV=$(head -c "${PAD:-0}" /dev/zero | tr '\0' x)
    WRAP="env -i PATH=$PATH PAD=$PADV setarch -R taskset -c $CPU"
    TAG=${TAG:-pad${PAD:-0}}
  else
    TAG=${TAG:-mac}
  fi
  echo "# $(uname -sm) $(date -u +%FT%TZ) tag=$TAG cpu=$CPU pad=${PAD:-0} passes=$PASSES rounds=${ROUNDS:-7} load $(load)"
  for p in $(seq "$PASSES"); do
    for k in $(seq 0 $((n - 1))); do
      nm=${names[$(( (k + p) % n ))]}
      echo "== $TAG pass $p $nm $(date -u +%T) load $(load)"
      $WRAP "$AB/bench-$nm" --label "zsab-$nm" --sets 44,65,87 --rounds "${ROUNDS:-7}" --only "$ONLY" >"$AB/out-$TAG-$nm-$p.tsv" 2>/dev/null || exit 1
      $WRAP "$AB/zsbench-$nm" --label "zsab-$nm" --rounds "${ROUNDS:-7}" >>"$AB/out-$TAG-$nm-$p.tsv" || exit 1
    done
  done
  echo "ZSAB RUN DONE $TAG load $(load)"
  ;;
*)
  sed -n '2,12p' "$0"; exit 2
  ;;
esac
