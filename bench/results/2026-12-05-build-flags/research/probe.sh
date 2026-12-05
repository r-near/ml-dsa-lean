#!/usr/bin/env bash
# The dirty-upper-state evidence, written to OUT: ssedep (legacy SSE vs VEX after various state changes), the xbench
# release binary with the XINUSE shim (bit 2 trace and backtrace; with and without vzeroupper per clock read), the
# libc-wrapper shim (dirty_shim.c), and the static scan for AVX2 routines that return without vzeroupper.
# Run from the repository root on the build box after fb.sh build: bash bench/results/2026-12-05-build-flags/research/probe.sh OUT XBENCH_DIR CPU
set -o pipefail
OUT=${1:?OUT}; XB=${2:?XBENCH_DIR}; CPU=${3:-7}; mkdir -p "$OUT"
gcc -O2 -fno-builtin -o "$OUT/ssedep" bench/results/2026-12-05-build-flags/research/ssedep.c || exit 1
gcc -O2 -shared -fPIC -o "$OUT/xinuse_shim.so" bench/results/2026-12-05-build-flags/research/xinuse_shim.c -ldl || exit 1
gcc -O2 -shared -fPIC -o "$OUT/dirty_shim.so" bench/results/2026-12-05-build-flags/research/dirty_shim.c -ldl || exit 1
{ lscpu | grep -E "Model name|Hypervisor"; uname -r; ldd --version | head -1; gcc --version | head -1; } >"$OUT/machine.txt" 2>/dev/null
for o in "f z d z y Z" "f x X" "f e z" "f h z" "f H z" "f m z s z" "f L" "d L" "f V"; do
  echo "## order: $o"; env -i setarch -R taskset -c "$CPU" "$OUT/ssedep" "$o"
done >"$OUT/ssedep.txt" 2>&1
XARGS="time --label t --skip-gate --exclusive --only ours --sets 65 --rounds 5 --round-secs 0.12 --warm-secs 0.3 --lat 1"
for vz in 0 1 0 1; do
  echo "## SHIM_VZU=$vz"
  env -i PATH="$PATH" SHIM_VZU=$vz LD_PRELOAD="$OUT/xinuse_shim.so" setarch -R taskset -c "$CPU" "$XB/xbench-release" $XARGS 2>&1 >/dev/null
done >"$OUT/xinuse-shim.txt"
env -i PATH="$PATH" LD_PRELOAD="$OUT/dirty_shim.so" setarch -R taskset -c "$CPU" "$XB/xbench-release" $XARGS >"$OUT/dirty-shim.txt" 2>&1
echo "PROBE OK"
