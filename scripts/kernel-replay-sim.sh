#!/usr/bin/env bash
# Cold measurement of scripts/kernel-replay-ci.sh in a container shaped like the free GitHub runner (ubuntu-latest: 4 vCPU,
# 16 GB RAM, no swap). Run on the build box (Linux, docker, the ci-sim:24.04 image: Ubuntu 24.04 with curl, git, python3,
# zstd, build-essential, GNU time), in the foreground of an rx job:
#   rx submit port-kr-c -- 'set -o pipefail; scripts/kernel-replay-sim.sh --keep setup build export'
#   rx submit port-kr-c -- 'set -o pipefail; scripts/kernel-replay-sim.sh --keep selftest olean'
# Phases, in the order given (each in the same scratch directory, so a later invocation continues an earlier one's tree):
#   setup     wipe the scratch directory, copy the checkout into it without .lake, target or .git (as a fresh CI checkout),
#             install elan (the pinned release of .github/actions/setup-lean) and rustup (no toolchain; ubuntu-latest ships
#             rustup) into a fresh HOME there: fresh ELAN_HOME, Lake packages and cargo home;
#   build     `lake exe cache get`, then `lake build Impl Spec Proofs ImplZ ProofsZ` (the default targets) with
#             LEAN_NUM_THREADS=2, as the `lean` job of ci.yml;
#   export    scripts/kernel-replay-ci.sh (the default mode);
#   selftest  scripts/kernel-replay-selftest.sh (both groups): must end with KERNEL REPLAY SELF-TEST OK;
#   olean     scripts/kernel-replay-ci.sh --olean (the weekly lean4lean mode).
# Each phase prints its wall time, the box load, and the container's memory: the largest `anon` of the cgroup's memory.stat
# (sampled every 5 s) and memory.current; memory.peak is printed at the end. The page cache fills the cgroup up to the cap,
# so anon is the number that matters; GNU time's max RSS per step is in the kernel-replay-ci.sh output.
# --keep keeps the scratch directory (default: deleted at the end). Env: KR_SIM_DIR (default ~/rx/scratch/port/kr/sim),
# KR_SIM_NAME (container name, default port-kr-c).
set -euo pipefail
REPO="$(cd "$(dirname "$0")/.." && pwd)"
S="${KR_SIM_DIR:-$HOME/rx/scratch/port/kr/sim}"

if [ "${1:-}" = --inside ]; then
  shift
  export HOME="$S/home" ELAN_HOME="$S/home/.elan" CARGO_HOME="$S/home/.cargo" RUSTUP_HOME="$S/home/.rustup"
  export PATH="$ELAN_HOME/bin:$CARGO_HOME/bin:$PATH"
  cd "$S/repo"
  CG=/sys/fs/cgroup
  echo none > "$S/phase"; : > "$S/mem.txt"
  ( while sleep 5; do
      printf '%s %s %s\n' "$(cat "$S/phase")" "$(awk '$1=="anon"{print $2}' "$CG/memory.stat" 2>/dev/null || echo 0)" \
        "$(cat "$CG/memory.current" 2>/dev/null || echo 0)" >> "$S/mem.txt"
    done ) &
  sampler=$!
  trap 'kill "$sampler" 2>/dev/null || true' EXIT
  report() { # PHASE T0 RC
    local a c
    a=$(awk -v p="$1" '$1==p && $2>m{m=$2} END{printf "%.2f", m/2^30}' "$S/mem.txt")
    c=$(awk -v p="$1" '$1==p && $3>m{m=$3} END{printf "%.2f", m/2^30}' "$S/mem.txt")
    echo "PHASE $1 rc=$3 wall=$((SECONDS - $2))s max_anon=${a} GiB max_memory.current=${c} GiB load_end=$(cut -d' ' -f1-3 /proc/loadavg)" | tee -a "$S/phases.txt"
  }
  for ph in "$@"; do
    echo "$ph" > "$S/phase"; t0=$SECONDS; rc=0
    echo "##### phase $ph: $(date -u +%FT%TZ) load $(cut -d' ' -f1-3 /proc/loadavg)"
    case "$ph" in
      setup)
        tmp=$(mktemp -d "$S/tmp.XXXX")
        curl -fsSL --retry 3 -o "$tmp/elan.tar.gz" https://github.com/leanprover/elan/releases/download/v4.2.4/elan-x86_64-unknown-linux-gnu.tar.gz
        echo "42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63  $tmp/elan.tar.gz" | sha256sum -c -
        tar -xzf "$tmp/elan.tar.gz" -C "$tmp" && "$tmp/elan-init" -y --default-toolchain none --no-modify-path
        curl -fsSL --retry 3 -o "$tmp/rustup-init" https://static.rust-lang.org/rustup/dist/x86_64-unknown-linux-gnu/rustup-init
        chmod +x "$tmp/rustup-init" && "$tmp/rustup-init" -y --default-toolchain none --profile minimal --no-modify-path
        rm -rf "$tmp"; elan --version; rustup --version ;;
      build)
        (cd lean && { lake exe cache get > "$S/cache-get.log" 2>&1 || echo "cache get failed"; tail -3 "$S/cache-get.log"; } \
          && LEAN_NUM_THREADS=2 /usr/bin/time -v -o "$S/build.time" timeout 7200 lake build Impl Spec Proofs ImplZ ProofsZ > "$S/build.log" 2>&1) || rc=$?
        tail -3 "$S/build.log"; grep -E 'Elapsed|Maximum resident' "$S/build.time" || true
        if grep -nE "(^|[^a-z])error:|declaration uses 'sorry'" "$S/build.log"; then rc=1; fi ;;
      selftest)
        RUNNER_TEMP="$S" KR_WORK="$S/work" /usr/bin/time -v -o "$S/selftest.time" scripts/kernel-replay-selftest.sh > "$S/selftest.log" 2>&1 || rc=$?
        cat "$S/selftest.log"
        tail -n 1 "$S/selftest.log" | grep -q '^KERNEL REPLAY SELF-TEST OK' || rc=1 ;;
      export)
        KR_WORK="$S/work" /usr/bin/time -v -o "$S/export.time" scripts/kernel-replay-ci.sh > "$S/export.log" 2>&1 || rc=$?
        cat "$S/export.log"
        [ "$(tail -n 1 "$S/export.log")" = "KERNEL REPLAY OK" ] || rc=1 ;;
      olean)
        KR_WORK="$S/work" /usr/bin/time -v -o "$S/olean.time" scripts/kernel-replay-ci.sh --olean > "$S/olean.log" 2>&1 || rc=$?
        cat "$S/olean.log"
        [ "$(tail -n 1 "$S/olean.log")" = "KERNEL REPLAY OK" ] || rc=1 ;;
      *) echo "unknown phase $ph"; rc=2 ;;
    esac
    report "$ph" "$t0" "$rc"
    [ "$rc" = 0 ] || break
  done
  echo "memory.peak=$(awk '{printf "%.2f GiB", $1/2^30}' "$CG/memory.peak" 2>/dev/null || echo n/a)" \
    "memory.events: $(tr '\n' ' ' < "$CG/memory.events" 2>/dev/null || true)"
  du -sh "$S/home/.elan" "$S/home/.rustup" "$S/home/.cargo" "$S/repo/lean/.lake" "$S/work" 2>/dev/null || true
  echo "--- phases"; cat "$S/phases.txt"
  exit "$rc"
fi

KEEP=0
[ "${1:-}" = --keep ] && { KEEP=1; shift; }
[ $# -gt 0 ] || { echo "usage: $0 [--keep] PHASE... (setup build selftest export olean)" >&2; exit 2; }
NAME="${KR_SIM_NAME:-port-kr-c}"
if [[ " $* " == *" setup "* ]]; then
  rm -rf "$S"; mkdir -p "$S/repo" "$S/home"
  rsync -a --exclude .lake --exclude target --exclude .git "$REPO/" "$S/repo/"
fi
[ -d "$S/repo" ] || { echo "no $S/repo: run the setup phase first" >&2; exit 2; }
cp "$REPO/scripts/kernel-replay-ci.sh" "$REPO/scripts/kernel-replay-sim.sh" "$REPO/scripts/kernel-replay-selftest.sh" \
  "$REPO/scripts/kernel-recheck.sh" "$S/repo/scripts/"
mkdir -p "$S/repo/scripts/kernel-replay" && cp "$REPO/scripts/kernel-replay/OwnConstants.lean" "$S/repo/scripts/kernel-replay/"
: > "$S/phases.txt"
echo "box: $(nproc) vCPU, $(free -g | awk '/Mem:/{print $2}') GiB, load $(cut -d' ' -f1-3 /proc/loadavg); disk: $(df -h "$(dirname "$S")" | awk 'NR==2{print $4" free"}')"
rc=0
docker run --rm --name "$NAME" --memory 16g --memory-swap 16g --cpus 4 --user "$(id -u):$(id -g)" -e HOME="$S/home" -e KR_SIM_DIR="$S" \
  -v "$S:$S" -w "$S/repo" ci-sim:24.04 bash "$S/repo/scripts/kernel-replay-sim.sh" --inside "$@" || rc=$?
echo "container exit: $rc"
if [ "$KEEP" = 0 ]; then rm -rf "$S"; echo "scratch $S deleted"; else du -sh "$S" 2>/dev/null || true; fi
exit "$rc"
