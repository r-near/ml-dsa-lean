#!/usr/bin/env bash
# PR gate on the vacuity audit (bench/results/2026-12-08-vacuity-audit.md, sections 4 and "CI gates";
# bench/results/2026-12-09-vacuity.md), run by scripts/lean-check.sh after the build. It runs the inventory and conclusion
# probes of scripts/vacuity-audit.sh over the four theorem lists (lean/headline-theorems.txt, fast-verify-theorems.txt,
# keccak4-theorems.txt and the zeroize build's headline-theorems-zeroize.txt; a name in two lists is analyzed once) and fails
# (`VACUITY GATE FAIL: ...`) on
#   * any VACERR or VACMISSING line, or a Lean run that did not reach its VACDONE line;
#   * an analyzed set that differs from the distinct names of the four lists (parsed here, independently of the Lean side);
#   * a probe that timed out or threw (an unknown answer must not read as "not trivial"), unless allowlisted;
#   * a conclusion flag (isTrue, reflEq, defeqHyp, closesTrivial, closesSimpAllOnly, closesOmega, conj<i>:postTrivial,
#     conj<i>:postIgnoresResult) on a statement not allowlisted for exactly that flag in scripts/vacuity-audit.trivial;
#   * a stale allowlist entry (a flag no longer raised, or a name not in the lists).
# A class C statement (a hypothesis on another computation's result) with no witness of any kind (scripts/vacuity-audit.witnessed,
# the weekly expected-ok list scripts/vacuity-expected-ok.txt, an in-list `∃` theorem, or the prepared-key rule) is a
# warning only. The last line is `VACUITY GATE OK: ...` only on success.
#
# --self-test (run right after the gate; it reads the gate's output lean/.lake/vacuity-gate.jsonl): a Lean run on the fixture
# list scripts/vacuity-fixture.txt (two trivially true fixture theorems from scripts/vacuity-fixture.lean, a name that does not
# exist, and Proofs.mul_shoup_spec with its probes forced to time out), from which each fault is injected into the gate's clean
# output on its own; every one must fail the gate with its own reason, and the clean output must pass. The last line is
# `VACUITY SELF-TEST OK: ...` only on success.
# Needs the default Lean targets built. Usage: scripts/vacuity-gate.sh [--self-test]
# Measured times and memory are in bench/results/2026-12-09-vacuity.md (this base) and bench/results/2026-12-08-vacuity-audit.md
# (the stale base 404a0ca, three lists: 240 s in a 16 GB, 4-CPU container).
set -euo pipefail
SCRIPTS="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$(cd "${VACUITY_LEAN_DIR:-$SCRIPTS/../lean}" && pwd)"
export VACUITY_LEAN_DIR="$LEAN_DIR"
mkdir -p "$LEAN_DIR/.lake"
OUT="$LEAN_DIR/.lake/vacuity-gate.jsonl"
FIX="$LEAN_DIR/.lake/vacuity-gate-fixture.jsonl"
OPTS=(--lean-dir "$LEAN_DIR" --allow "$SCRIPTS/vacuity-audit.trivial" --witnessed "$SCRIPTS/vacuity-audit.witnessed"
      --expected-ok "$SCRIPTS/vacuity-expected-ok.txt")
case "${1:-}" in
  "")
    t0=$(date +%s)
    rm -f "$OUT" "$FIX"
    # The inventory and probes; the environment of the fixture run must not leak into it.
    env -u VACUITY_LISTS -u VACUITY_FORCE_TIMEOUT -u VACUITY_EXTRA_DECLS -u VACUITY_TAG -u VACUITY_HB_SCALE \
      "$SCRIPTS/vacuity-audit.sh" "$OUT" || { echo "VACUITY GATE FAIL: the inventory run failed"; exit 1; }
    echo "vacuity gate: inventory and probes $(( $(date +%s) - t0 )) s"
    python3 -I "$SCRIPTS/vacuity-audit.py" --gate "$OUT" "${OPTS[@]}"
    ;;
  --self-test)
    [ -s "$OUT" ] || { echo "VACUITY SELF-TEST FAIL: no gate output $OUT (run scripts/vacuity-gate.sh first)"; exit 1; }
    t0=$(date +%s)
    rm -f "$FIX"
    env -u VACUITY_HB_SCALE VACUITY_LISTS="$SCRIPTS/vacuity-fixture.txt" VACUITY_EXTRA_DECLS="$SCRIPTS/vacuity-fixture.lean" \
      VACUITY_FORCE_TIMEOUT=Proofs.mul_shoup_spec VACUITY_TAG=-fixture "$SCRIPTS/vacuity-audit.sh" "$FIX" \
      || { echo "VACUITY SELF-TEST FAIL: the fixture run failed"; exit 1; }
    echo "vacuity gate self-test: fixture run $(( $(date +%s) - t0 )) s"
    python3 -I "$SCRIPTS/vacuity-audit.py" --gate-self-test "$OUT" "$FIX" "${OPTS[@]}"
    ;;
  *) echo "usage: $0 [--self-test]" >&2; exit 2 ;;
esac
