#!/usr/bin/env bash
# Cold build of xspec in a container shaped like the free GitHub runner (4 CPUs, 16 GB, no swap), to see whether
# scripts/xspec/build.sh and scripts/xspec/check-axioms.sh fit a weekly ubuntu-latest job. Run on the Linux build box:
#   bash scripts/xspec/measure-cold.sh WORKDIR [CONTAINER_NAME]
# WORKDIR (deleted and recreated) gets a copy of xspec/, scripts/ and lean/Spec*, a fresh HOME (so elan, the v4.34.0
# toolchain, Mathlib and ocaml-pq are all downloaded or built from nothing) and XSPEC_WORK. Needs the `ci-sim:24.04` image
# (Ubuntu 24.04 with curl, git, python3, GNU time, procps). Prints wall time and peak memory per phase (GNU time: largest
# process; cgroup: memory.peak, and the largest sampled `anon` of memory.stat, which leaves out page cache), the verdict
# lines, and whether any tracked xspec file changed. Delete WORKDIR afterwards.
# Difference from the CI job: this installs elan with the unpinned elan-init.sh of the elan repository (a measurement
# only; it installs whatever elan release is current), while the `xspec` job of .github/workflows/lean.yml uses
# .github/actions/setup-lean, which pins the elan release and checks its SHA-256. The Lean toolchain itself is the one
# xspec/lean-toolchain names in both.
# Measured on 2026-12-09 on main 93606d7 (bench/results/2026-12-09-port.md): 689 s in all (setup 554 s, build 123 s, axiom
# gate 11 s), at most 8.3 GiB anonymous memory, largest process 10.0 GiB resident, oom_kill 0, 12.4 GB of disk; box load 0.0 at
# the start, 8.7 at the end. `checked: 144 ... AXIOM GATE OK`, tracked xspec files unchanged. (First measured 2026-12-08 on
# the stale base 404a0ca: 716 s, 7.4 GB.)
set -euo pipefail
W="${1:?usage: measure-cold.sh WORKDIR [CONTAINER_NAME]}"
NAME="${2:-xspec-cold}"
root="$(cd "$(dirname "$0")/../.." && pwd)"
rm -rf "$W"; mkdir -p "$W/tree/lean" "$W/home"
cp -a "$root/xspec" "$root/scripts" "$W/tree/"
cp -a "$root/lean/Spec.lean" "$root/lean/Spec" "$W/tree/lean/"
rm -rf "$W/tree/xspec/.lake"
cat > "$W/run.sh" <<'EOF'
set -euo pipefail
cd /w/tree
export XSPEC_WORK=/w/xwork
hashes() { find xspec -path xspec/.lake -prune -o -type f -print | LC_ALL=C sort | xargs sha256sum; }
hashes > /w/tracked-before.txt
echo "tracked xspec files: $(wc -l < /w/tracked-before.txt), digest $(sha256sum < /w/tracked-before.txt | cut -c1-16)"
( while sleep 10; do
    echo "$(date +%s) $(awk '/^anon /{print $2}' /sys/fs/cgroup/memory.stat 2>/dev/null) $(cat /sys/fs/cgroup/memory.current 2>/dev/null)"
  done > /w/mem.log ) &
sampler=$!
phase() { # NAME CMD...: run CMD under GNU time, print its wall time and largest resident set
  local n="$1"; shift
  echo "=== PHASE $n: $*"
  /usr/bin/time -v -o "/w/time-$n.txt" "$@"
  echo "PHASE $n: wall $(grep 'Elapsed (wall' "/w/time-$n.txt" | awk '{print $NF}'), max RSS $(awk '/Maximum resident/ {printf "%.2f GB", $NF/1048576}' "/w/time-$n.txt")"
}
t0=$(date +%s)
echo "load at start: $(cat /proc/loadavg)"
phase elan bash -c 'curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none --no-modify-path >/dev/null && $HOME/.elan/bin/elan --version'
phase setup bash scripts/xspec/setup.sh all
phase build bash scripts/xspec/build.sh XSpec
phase axioms bash scripts/xspec/check-axioms.sh
phase sync bash scripts/xspec/sync-ours.sh
kill "$sampler" 2>/dev/null || true
echo "TOTAL wall: $(( $(date +%s) - t0 )) s"
echo "load at end: $(cat /proc/loadavg)"
echo "cgroup memory.peak: $(awk '{printf "%.2f GB", $1/1073741824}' /sys/fs/cgroup/memory.peak 2>/dev/null || echo unreadable)"
echo "max sampled anon: $(awk '$2 != "" {if ($2 > m) m = $2} END {printf "%.2f GB", m/1073741824}' /w/mem.log)"
grep -E '^(oom|oom_kill) ' /sys/fs/cgroup/memory.events 2>/dev/null || true
echo "disk: home $(du -sh /w/home | cut -f1), xwork $(du -sh /w/xwork | cut -f1), xspec/.lake/build $(du -sh xspec/.lake/build 2>/dev/null | cut -f1)"
hashes > /w/tracked-after.txt
if cmp -s /w/tracked-before.txt /w/tracked-after.txt; then echo "TRACKED XSPEC FILES UNCHANGED"; else echo "TRACKED XSPEC FILES CHANGED:"; diff /w/tracked-before.txt /w/tracked-after.txt || true; fi
EOF
echo "box load at start: $(uptime)"
docker run --rm --name "$NAME" --memory 16g --memory-swap 16g --cpus 4 \
  --user "$(id -u):$(id -g)" -e HOME=/w/home -v "$W:/w" -w /w/tree ci-sim:24.04 bash /w/run.sh
echo "box load at end: $(uptime)"
