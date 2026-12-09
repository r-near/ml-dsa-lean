#!/usr/bin/env bash
# The `mutants` job of .github/workflows/lean.yml, cold, in a container shaped like the free GitHub runner (4 CPUs, 16 GB,
# no swap), to measure its time and memory. Run on the Linux build box:
#   bash scripts/mutants/measure-cold.sh WORKDIR [CONTAINER_NAME]
# WORKDIR (deleted and recreated) gets a copy of lean/ (without .lake) and scripts/ and a fresh HOME, so elan, the Lean
# toolchain and the Mathlib cache are all downloaded and the default targets built from nothing, as on the runner. Needs
# the `ci-sim:24.04` image (Ubuntu 24.04 with curl, git, python3, GNU time, procps). Same steps and settings as the job:
# elan (the pinned release and SHA-256 of .github/actions/setup-lean), `lake exe cache get`, `lake build` with
# LEAN_NUM_THREADS=2, run.sh --check, --self-test and --fault-test, then run.sh -j 1 --threads 1. Prints wall time and
# peak memory per phase (GNU time: largest process; cgroup: memory.peak, which counts page cache, and the largest sampled
# `anon` of memory.stat, which does not), the oom counters, the verdict lines and the disk used. Delete WORKDIR afterwards.
# On the build box, with the rx job and the container both named port-mut-c:
#   rx submit port-mut-c -- 'set -o pipefail; bash scripts/mutants/measure-cold.sh ~/rx/scratch/port/mut/cold port-mut-c'
# which runs
#   docker run --rm --name port-mut-c --memory 16g --memory-swap 16g --cpus 4 --user "$(id -u):$(id -g)" \
#     -e HOME=/w/home -v "$W:/w" -w /w/tree ci-sim:24.04 bash /w/run.sh
# Stop it with `rx run -- docker kill port-mut-c`.
set -euo pipefail
W="${1:?usage: measure-cold.sh WORKDIR [CONTAINER_NAME]}"
NAME="${2:-mutants-cold}"
root="$(cd "$(dirname "$0")/../.." && pwd)"
rm -rf "$W"; mkdir -p "$W/tree/lean" "$W/home"
cp -a "$root/scripts" "$W/tree/"
( cd "$root/lean" && tar --exclude=./.lake -cf - . ) | ( cd "$W/tree/lean" && tar -xf - )
cat > "$W/run.sh" <<'EOF'
set -euo pipefail
cd /w/tree
( while sleep 10; do
    echo "$(date +%s) $(awk '/^anon /{print $2}' /sys/fs/cgroup/memory.stat 2>/dev/null) $(cat /sys/fs/cgroup/memory.current 2>/dev/null)"
  done > /w/mem.log ) &
sampler=$!
phase() { # NAME CMD...: run CMD under GNU time, print its wall time and largest resident set
  local n="$1"; shift
  echo "=== PHASE $n: $*"
  local rc=0
  /usr/bin/time -v -o "/w/time-$n.txt" "$@" || rc=$?
  echo "PHASE $n: exit $rc, wall $(grep 'Elapsed (wall' "/w/time-$n.txt" | awk '{print $NF}'), max RSS $(awk '/Maximum resident/ {printf "%.2f GB", $NF/1048576}' "/w/time-$n.txt"), anon so far $(awk '$2 != "" {if ($2 > m) m = $2} END {printf "%.2f GB", m/1073741824}' /w/mem.log)"
  return $rc
}
t0=$(date +%s)
echo "load at start: $(cat /proc/loadavg)"
# As .github/actions/setup-lean (keep the version and checksum in step with it).
ELAN_VERSION=v4.2.4
ELAN_SHA256=42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63
phase elan bash -c "set -euo pipefail; t=\$(mktemp -d); curl -fsSL --retry 3 -o \$t/elan.tar.gz https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz; echo '$ELAN_SHA256  '\$t/elan.tar.gz | sha256sum -c -; tar -xzf \$t/elan.tar.gz -C \$t; \$t/elan-init -y --default-toolchain none --no-modify-path >/dev/null; \$HOME/.elan/bin/elan --version"
export PATH="$HOME/.elan/bin:$PATH"
# Best effort, as in the job: a miss only means Mathlib builds from source (the build phase shows it).
phase cache bash -c 'cd lean && { lake exe cache get 2>&1 | tail -5 || true; }'
phase build env LEAN_NUM_THREADS=2 bash -c 'set -o pipefail; cd lean && timeout 7200 lake build 2>&1 | tail -20'
phase gates bash -c 'set -o pipefail; scripts/mutants/run.sh --check && scripts/mutants/run.sh --self-test | tail -3 && scripts/mutants/run.sh --fault-test'
rc=0
phase mutants scripts/mutants/run.sh -j 1 --threads 1 --out /w/out --scratch /w/scratch || rc=$?
kill "$sampler" 2>/dev/null || true
echo "TOTAL wall: $(( $(date +%s) - t0 )) s"
echo "load at end: $(cat /proc/loadavg)"
echo "cgroup memory.peak: $(awk '{printf "%.2f GB", $1/1073741824}' /sys/fs/cgroup/memory.peak 2>/dev/null || echo unreadable)"
echo "max sampled anon: $(awk '$2 != "" {if ($2 > m) m = $2} END {printf "%.2f GB", m/1073741824}' /w/mem.log)"
grep -E '^(oom|oom_kill) ' /sys/fs/cgroup/memory.events 2>/dev/null || true
echo "largest lean process per mutant (kB, from results.tsv): $(awk -F'\t' 'NR > 1 && $17 > m {m = $17; id = $1} END {print m " (" id ")"}' /w/out/results.tsv 2>/dev/null)"
echo "disk: home $(du -sh /w/home | cut -f1), lean/.lake $(du -sh lean/.lake | cut -f1)"
exit $rc
EOF
echo "box load at start: $(uptime)"
docker run --rm --name "$NAME" --memory 16g --memory-swap 16g --cpus 4 \
  --user "$(id -u):$(id -g)" -e HOME=/w/home -v "$W:/w" -w /w/tree ci-sim:24.04 bash /w/run.sh
echo "box load at end: $(uptime)"
