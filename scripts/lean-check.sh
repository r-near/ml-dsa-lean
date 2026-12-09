#!/usr/bin/env bash
# Done-gate for Lean work (run on Linux): build the given modules (default: all default targets, which include the zeroize
# build's lean/ImplZ and lean/ProofsZ), fail on any build error or `sorry` warning, then run the axiom checks (the default
# build's lists, and the zeroize build's list with the defs of lean/ImplZ) and the other gates below. Exit 0 only if all pass.
# Usage: scripts/lean-check.sh [Module ...]   e.g. scripts/lean-check.sh Proofs.SampleA
# LEAN_CHECK_SKIP_SELFTESTS=1 leaves out the statement-pin and no-decls self-tests (about 55 s; the gates themselves still run).
# Only PR CI sets it, and only when scripts/selftest_scope.py finds that the pull request changes none of their inputs; the final
# line then says so, and only a full run's plain "LEAN CHECK OK: " is the done-gate.
# The full build log is printed unfiltered; read its end with `tail -30 lean/.lake/check-build.log`.
set -euo pipefail
REPO="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO/lean"
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p .lake
# require_ok PREFIX CMD...: run CMD (from the repository root), print its output, and fail unless it exits 0 AND its last
# line starts with PREFIX (each gate prints one final OK line; the exit status alone is not accepted).
require_ok() {
  local want="$1" out last; shift
  out="$(mktemp)"
  if ! (cd "$REPO" && "$@") 2>&1 | tee "$out"; then
    rm -f "$out"; echo "LEAN CHECK FAIL: $* failed"; exit 1
  fi
  last="$(tail -n1 "$out")"; rm -f "$out"
  case "$last" in "$want"*) ;; *) echo "LEAN CHECK FAIL: the last line of $* is not '$want...'"; exit 1 ;; esac
}
# The Lake configuration first: a lakefile option such as `moreLeanArgs = ["-Ddebug.skipKernelTC=true"]` changes what the build
# below produces, and every later gate reads that build.
require_ok "LAKE CONFIG OK" python3 -I scripts/check-lake-config.py
# LEAN_PACKAGES_SEED: optional directory of already built lake packages (same Aeneas rev) used to seed .lake/packages.
SEED="${LEAN_PACKAGES_SEED:-}"
if [ ! -d .lake/packages ] && [ -n "$SEED" ] && [ -d "$SEED" ]; then cp -a "$SEED" .lake/packages; fi
# Best effort: a failed cache download only means the libraries are built from source; it cannot turn a failing check into a pass.
lake exe cache get >/dev/null 2>&1 || true
rc=0
# LEAN_BUILD_TIMEOUT (seconds) bounds the build; the cold build on the 4-core, 16 GB runner of ci.yml takes 1455 to 2048 s,
# and one run hit the old 3000 s limit under heavy load on a shared machine. The limit only ends a hung build; it is not a gate.
timeout "${LEAN_BUILD_TIMEOUT:-7200}" lake build "$@" 2>&1 | tee .lake/check-build.log || rc=$?
if [ "$rc" -ne 0 ]; then echo "LEAN CHECK FAIL: lake build exited $rc"; exit 1; fi
if grep -nE "(^|[^a-z])error:|declaration uses 'sorry'" .lake/check-build.log; then
  echo "LEAN CHECK FAIL: errors or sorry in the build log"; exit 1
fi
cd ..
# The cheap gates first: the cfg inventory of src/ and the theorem counts in the README.
python3 -I scripts/cfg_inventory.py
python3 -I scripts/check-readme-counts.py
python3 -I scripts/check-readme-counts.py --assurance
# The zeroize build: lean/ProofsZ/Eq is what scripts/gen-zeroize-eqs.py generates for lean/ImplZ, and its headline list
# covers the default build's (every theorem transferred, about the specification only, or excluded with a reason).
python3 -I scripts/gen-zeroize-eqs.py --check
python3 -I scripts/check-zeroize-headlines.py --self-test
python3 -I scripts/check-zeroize-headlines.py
scripts/check-axioms.sh
scripts/check-axioms.sh --list keccak4-theorems.txt --no-impl
scripts/check-axioms.sh --list fast-verify-theorems.txt --no-impl
scripts/check-axioms.sh --list headline-theorems-zeroize.txt --impl-dir ImplZ
# ... and its statements are about the zeroize build: none reaches a function of lean/Impl (selected by module).
scripts/check-zeroize-statements.sh
# What the listed theorems state (the default build's lists and the zeroize build's): their kernel types and the
# Spec/Proofs/ProofsZ definitions those reach, against lean/statement-pins.txt (a weakened statement passes every gate above).
# Then every pub fn of src/api.rs must appear in the kernel type of a theorem of the default lists, and every public function
# of the zeroize build's api (src/api_cleared.rs) in that of a theorem of the zeroize list; that gate reads the dump of the pin
# run just before it (it refuses a dump without the stamp of a passing run).
require_ok "STATEMENT PIN OK: " scripts/statement-pin.sh
require_ok "API THEOREMS OK: " python3 -I scripts/check-api-theorems.py
SKIPPED_SELFTESTS=""
if [ "${LEAN_CHECK_SKIP_SELFTESTS:-}" = 1 ]; then
  SKIPPED_SELFTESTS="statement pin, no-decls"
  echo "gate self-tests: the statement-pin and no-decls self-tests are not run (LEAN_CHECK_SKIP_SELFTESTS=1)"
else
  require_ok "STATEMENT PIN SELF-TEST OK" scripts/statement-pin.sh --self-test
fi
require_ok "API THEOREMS SELF-TEST OK" python3 -I scripts/check-api-theorems.py --self-test
require_ok "LAKE CONFIG SELF-TEST OK" python3 -I scripts/check-lake-config.py --self-test
# The vacuity gate (bench/results/2026-12-08-vacuity-audit.md, "CI gates"; bench/results/2026-12-09-vacuity.md): the
# inventory and conclusion probes over the four theorem lists (the zeroize build's included) against the allowlist
# scripts/vacuity-audit.trivial (no new trivial conclusion, no unknown probe answer, no stale entry), then its self-test: a
# Lean run on fixture theorems and each fault injected into the gate's clean output must fail the gate with its own reason.
require_ok "VACUITY GATE OK" scripts/vacuity-gate.sh
require_ok "VACUITY SELF-TEST OK" scripts/vacuity-gate.sh --self-test
# The hand-written vacuity witnesses lean/Proofs/Vacuity/Outcomes.lean and MixedBounds.lean (concrete inputs on which the
# hypotheses of listed theorems hold together; bench/results/2026-12-08-vacuity-audit.md), built as module targets (standard
# axioms only, every `#print axioms` of the file in scripts/vacuity-witness-files.txt), and a check that no default build root
# imports a Proofs.Vacuity module. Before check-no-decls.sh: building the two modules gives them the .olean files its
# environment scan needs (its default mode excuses only Proofs.Vacuity.PreparedKeys, which the weekly vacuity run builds).
require_ok "VACUITY WITNESS FILES OK" scripts/vacuity-witness-files.sh Proofs/Vacuity/Outcomes.lean Proofs/Vacuity/MixedBounds.lean
# The whole environment, not only the dependencies of the names above: no axiom, opaque, sorry, admit, native_decide,
# implemented_by or extern anywhere in lean/Impl, lean/Spec, lean/Proofs, lean/ImplZ, lean/ProofsZ (environment scan), and none
# of those nor any kernel-bypass construct in their sources (parse scan, TopWitness included). The self-test injects each into an Impl module and
# runs the parse scan over the audit's hole files.
require_ok "NO-DECLS GATE OK" scripts/check-no-decls.sh
[ -n "$SKIPPED_SELFTESTS" ] || require_ok "no-decls self-test OK" scripts/check-no-decls.sh --self-test
# Declarations reachable from the verify entry points, by walking the resolved constants (not text).
scripts/reachable-defs.sh
# Feature independence (needs the extraction tools): the crate extracted a second time under different target features
# (`-C target-feature=+avx,+avx2`), compared with lean/Impl; the whitelist of differing declarations is empty. Only for a full
# run (no module
# arguments). scripts/ci.sh sets ML_DSA_FEATURE_INDEPENDENCE_DONE=1 for this script only after its own feature-independence step
# passed in the same invocation; without that flag this script runs the check itself. A run with module arguments does not run
# it at all, and says so in the last line: only a full run's "LEAN CHECK OK: " (nothing after the colon) is the done-gate.
if [ $# -eq 0 ]; then
  if [ -n "${ML_DSA_FEATURE_INDEPENDENCE_DONE:-}" ]; then
    echo "feature independence: already checked by scripts/ci.sh in this invocation"
  else
    scripts/check-feature-independence.sh
  fi
  if [ -n "$SKIPPED_SELFTESTS" ]; then
    echo "LEAN CHECK OK (SELF-TESTS NOT RUN: $SKIPPED_SELFTESTS; every gate ran, so this is the PR CI result, not the done-gate): $*"
  else
    echo "LEAN CHECK OK: $*"
  fi
else
  echo "LEAN CHECK OK (PARTIAL: the named modules only; the feature-independence gate was not run, so this is not the done-gate): $*"
fi
