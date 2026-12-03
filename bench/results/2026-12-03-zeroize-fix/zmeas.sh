#!/usr/bin/env bash
# zmeas.sh TREE REPS CONFIG... : run tests/zeroize.rs (and the autopsy repro) under each config REPS times,
# print one "R <tree> <config> <rep> <test> <ok|FAILED>" line per test plus the repro's BLIND/diag lines.
# CONFIG: opt0 (dev profile), opt1 (dev, opt-level 1), release, nearcore (1.95.0, nearcore release profile + x86 flags),
#         repro-release, repro-nearcore (the autopsy's tests/neon_repro_zeroize.rs, --nocapture)
set -uo pipefail
tree=$1; reps=$2; shift 2
NC="-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y"
echo "# $(uname -sm) rustc $(rustc --version) tree=$tree"
run() { # config rep cmd...
  local c=$1 r=$2; shift 2
  "$@" 2>&1 | awk -v t="$tree" -v c="$c" -v r="$r" '
    /^test .* \.\.\. (ok|FAILED|ignored)$/ { print "R", t, c, r, $2, $NF; next }
    /^test result:/ { print "S", t, c, r, $0; next }
    /BLIND|diag:|REPRO|^error|could not compile/ { print "L", t, c, r, $0 }'
}
for c in "$@"; do
  for r in $(seq "$reps"); do
    case $c in
      opt0) run $c $r cargo test --features zeroize --test zeroize ;;
      opt1) CARGO_PROFILE_DEV_OPT_LEVEL=1 run $c $r cargo test --features zeroize --test zeroize ;;
      release) run $c $r cargo test --release --features zeroize --test zeroize ;;
      nearcore) CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 RUSTFLAGS="$NC" \
          run $c $r cargo +1.95.0 test --release --features zeroize --test zeroize ;;
      repro-release) run $c $r cargo test --release --features zeroize --test neon_repro_zeroize -- --nocapture --test-threads=1 ;;
      repro-nearcore) CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 RUSTFLAGS="$NC" \
          run $c $r cargo +1.95.0 test --release --features zeroize --test neon_repro_zeroize -- --nocapture --test-threads=1 ;;
    esac
  done
done
echo "ZMEAS DONE $tree"
