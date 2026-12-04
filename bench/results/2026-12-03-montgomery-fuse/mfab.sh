#!/usr/bin/env bash
# Interleaved A/B of two trees (b35509a and the fused Montgomery step of verify) with bench/'s `bench` binary. A trimmed
# copy of ../2026-12-03-zeroize-fix/zab.sh: the verify cells only, no `zeroize` builds, no zbench, and a third Linux
# variant with no RUSTFLAGS. zab_table.py (unchanged copy) reads the TSVs. See README.md.
#   mfab.sh build TREE              in a checkout: build bench in each variant, keep it as $AB/bench-TREE-VARIANT
#   mfab.sh run CPU PASSES NAME...  run every kept TREE-VARIANT NAME once per pass (order rotated each pass), pinned to CPU
#                                   (Linux; on macOS CPU is ignored); per-pass TSVs out-TAG-NAME-PASS.tsv
# Variants (all in the `nearcore` profile of bench/Cargo.toml with overflow checks on, as bench/fast-verify.sh):
#   Linux x86_64: def (no RUSTFLAGS: the x86-64 baseline, SSE2), nc (nearcore's x86_64 RUSTFLAGS, no AVX2),
#                 avx2 (nc plus -Ctarget-feature=+avx,+avx2).   macOS: mac (no RUSTFLAGS).
set -o pipefail
AB=${AB:-$HOME/rx/scratch/mfab}
mkdir -p "$AB"
NC="-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y"
ONLY="ours verify,ours+prepared-vk verify,ours+verifying-key,aws-lc-rs keygen,aws-lc-rs verify"
load() { if [ -r /proc/loadavg ]; then cut -d' ' -f1-3 /proc/loadavg; else sysctl -n vm.loadavg; fi; }
pick() { # json dest
  python3 - "$1" "$2" <<'PY'
import json, shutil, sys
exe = None
for line in open(sys.argv[1]):
    try:
        m = json.loads(line)
    except ValueError:
        continue
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"] == "bench":
        exe = m["executable"]
shutil.copy(exe, sys.argv[2])
print("->", sys.argv[2])
PY
}
case "$1" in
cores)
  # the N idlest physical cores (cpu i and its hyper-thread sibling i+HT both idle over 3 s), as bench/compare.sh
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
  if [ "$(uname -s)" = Linux ]; then VARIANTS="def nc avx2"; else VARIANTS="mac"; fi
  for v in $VARIANTS; do
    RF=""
    case $v in nc) RF="$NC" ;; avx2) RF="$NC -Ctarget-feature=+avx,+avx2" ;; esac
    echo "== build $T-$v RUSTFLAGS='$RF'"
    (cd bench && CARGO_PROFILE_NEARCORE_OVERFLOW_CHECKS=true RUSTFLAGS="$RF" cargo build --profile nearcore --bin bench \
        --message-format=json-render-diagnostics >"$AB/build-bench-$T-$v.json") || exit 1
    pick "$AB/build-bench-$T-$v.json" "$AB/bench-$T-$v" || exit 1
  done
  rustc --version | tee "$AB/rustc-$T.txt"
  ;;
run)
  # PAD (bytes of environment padding, Linux): every binary runs under `env -i PAD=xxx... setarch -R`, i.e. at one fixed
  # stack offset with ASLR off, as bench/ab.sh. TAG names the output set (default pad$PAD).
  CPU=$2; PASSES=$3; shift 3
  names=("$@"); n=${#names[@]}
  WRAP=""
  if [ "$(uname -s)" = Linux ]; then
    PADV=$(head -c "${PAD:-0}" /dev/zero | tr '\0' x)
    WRAP="env -i PATH=$PATH PAD=$PADV setarch -R taskset -c $CPU"
  fi
  TAG=${TAG:-pad${PAD:-0}}
  echo "# $(uname -sm) $(date -u +%FT%TZ) tag=$TAG cpu=$CPU pad=${PAD:-0} passes=$PASSES rounds=${ROUNDS:-7} load $(load)"
  for p in $(seq "$PASSES"); do
    for k in $(seq 0 $((n - 1))); do
      nm=${names[$(( (k + p) % n ))]}
      echo "== $TAG pass $p $nm $(date -u +%T) load $(load)"
      $WRAP "$AB/bench-$nm" --label "mfab-$nm" --sets 44,65,87 --rounds "${ROUNDS:-7}" --only "$ONLY" >"$AB/out-$TAG-$nm-$p.tsv" 2>/dev/null || exit 1
    done
  done
  echo "MFAB RUN DONE $TAG load $(load)"
  for f in "$AB"/out-"$TAG"-*.tsv; do echo "@@FILE $(basename "$f")"; cat "$f"; done
  ;;
esac
