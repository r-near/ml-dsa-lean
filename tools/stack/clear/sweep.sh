#!/usr/bin/env bash
# Painted depth and residue of the stack-clearing wrappers (`zeroize` feature) over a matrix of builds (Linux or macOS; weekly CI). From the
# repository root:
#   bash tools/stack/clear/sweep.sh 2>&1 | tee sweep.log
# One source, one toolchain and one profile can still give a function a stack depth that differs by half, depending on how
# rustc splits the crate into codegen units, on LTO and on the target CPU. Each cell runs tests/zeroize_stack.rs (the
# needle-free scan: depth of the never-inlined shim, residue after the wrapper, slack against the table) in one build and
# prints `################ painted <cell> (<rustc version>)` followed by its 24 `ZSTACK-ROW` lines. derive-bounds.py --update
# reads them. Codegen settings that only change this crate's code are package overrides (`--config
# profile.<p>.package."ml-dsa-lean".<key>`), so the dev-dependencies are built once per profile.
# CELLS="dev release" limits the cells (names below); the default is every cell for this OS.
set -o pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
pkg() { echo "--config profile.$1.package.\"ml-dsa-lean\".$2"; }
# From nearcore's .cargo/config.toml (x86_64), as in scripts/ci.sh.
NEARCORE_RUSTFLAGS="-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y"
NEARCORE_TC=${NEARCORE_TC:-1.95.0}
NIGHTLY_TC=${NIGHTLY_TC:-nightly-2026-10-06}
fail=0
# cell NAME TOOLCHAIN(or -) PROFILE-ARGS -- ENV... -- CONFIG-ARGS...
cell() {
  local name=$1 tc=$2 prof=$3; shift 3
  local envs=() cfg=()
  [ "${1:-}" = -- ] && shift
  while [ $# -gt 0 ] && [ "$1" != -- ]; do envs+=("$1"); shift; done
  [ "${1:-}" = -- ] && shift
  cfg=("$@")
  if [ -n "${CELLS:-}" ] && [[ " $CELLS " != *" $name "* ]]; then return 0; fi
  local plus=; [ "$tc" != - ] && plus=+$tc
  echo "################ painted $name ($(rustc $plus -V))"
  echo "command: ${envs[*]:-} cargo $plus test $prof ${cfg[*]:-} --features zeroize --test zeroize_stack"
  local log; log=$(mktemp)
  # The cell passes only if cargo test itself passed (every test of the file, not just the scans) and all 24 rows are OK.
  local rc=0 st
  env "${envs[@]}" cargo $plus test $prof "${cfg[@]}" --features zeroize --test zeroize_stack -- --nocapture --test-threads 4 2>&1 \
    | grep -oE "ZSTACK-ROW .*|^test result.*|^error.*" > "$log" || { st=("${PIPESTATUS[@]}"); rc=${st[0]}; }  # -o: with --nocapture, libtest's "test x ... " can precede a row
  cat "$log"
  local n; n=$(grep -c " OK$" "$log"); rm -f "$log"
  echo "cell $name: $n of 24 rows OK, cargo test exit $rc"
  { [ "$n" = 24 ] && [ "$rc" = 0 ]; } || fail=1
  return 0
}
os=$(uname -s)
cell dev - ""
cell dev-cgu1 - "" -- -- $(pkg dev codegen-units=1)
cell dev-cgu256 - "" -- -- $(pkg dev codegen-units=256)
cell dev-incr - "" -- CARGO_INCREMENTAL=1
cell o0nd - "" -- -- $(pkg dev debug-assertions=false)
cell o1 - "" -- -- $(pkg dev opt-level=1)
for u in 1 2 4 8 16 32 64 128 256; do cell o1-cgu$u - "" -- -- $(pkg dev opt-level=1) $(pkg dev codegen-units=$u); done
cell o1-incr - "" -- CARGO_INCREMENTAL=1 -- $(pkg dev opt-level=1)
# The whole dev profile at opt-level 1 (dependencies and the test crate too), as scripts/ci.sh and tests/zeroize.rs run it.
cell o1-all - "" -- CARGO_PROFILE_DEV_OPT_LEVEL=1
cell release - --release
for u in 1 2 4 8 32 64 128 256; do cell release-cgu$u - --release -- -- $(pkg release codegen-units=$u); done
cell release-s - --release -- -- $(pkg release opt-level='"s"')
cell release-z - --release -- -- $(pkg release opt-level='"z"')
cell release-thin - --release -- CARGO_PROFILE_RELEASE_LTO=thin
cell release-fat - --release -- CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
# nearcore's release profile (overflow checks, fat LTO, one codegen unit; cargo ignores panic = abort for tests) on its
# toolchain, with its x86_64 target features, and with AVX2 added (an operator building for x86-64-v3).
if [ "$os" = Linux ]; then
  cell release-v3 - --release -- RUSTFLAGS=-Ctarget-cpu=x86-64-v3
  cell nearcore $NEARCORE_TC --release -- CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true CARGO_PROFILE_RELEASE_LTO=fat \
    CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 "RUSTFLAGS=$NEARCORE_RUSTFLAGS"
  cell nearcore-avx2 $NEARCORE_TC --release -- CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true CARGO_PROFILE_RELEASE_LTO=fat \
    CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 "RUSTFLAGS=$NEARCORE_RUSTFLAGS -Ctarget-feature=+avx,+avx2"
else
  cell nearcore $NEARCORE_TC --release -- CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true CARGO_PROFILE_RELEASE_LTO=fat \
    CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
fi
# The toolchain of the static walk.
cell nightly-dev $NIGHTLY_TC ""
cell nightly-o1 $NIGHTLY_TC "" -- -- $(pkg dev opt-level=1)
cell nightly-release $NIGHTLY_TC --release
[ $fail = 0 ] && echo "SWEEP OK: every cell has 24 clean rows within the envelope" || { echo "SWEEP FAIL: see the cells above"; exit 1; }
