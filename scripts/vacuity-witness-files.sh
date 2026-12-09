#!/usr/bin/env bash
# Check the hand-written vacuity witnesses of lean/Proofs/Vacuity/ (bench/results/2026-12-08-vacuity-audit.md, sections 1
# and "CI gates"). They are not imported by lean/Proofs.lean, so the default build does not see them: each file is built as a
# module target (`lake build Proofs.Vacuity.<Name>`), which gives it an .olean, so the environment scan of
# scripts/check-no-decls.sh covers it, and prints its `#print axioms` lines (Lake replays them when the module is up to
# date). A file fails on a nonzero exit, any `error:` line, a
# `declaration uses 'sorry'` warning, a `#print axioms` line naming anything outside propext, Classical.choice and
# Quot.sound (sorryAx included), or a declaration of the manifest (scripts/vacuity-witness-files.txt) whose axioms line is
# missing. The manifest must also cover every `#print axioms` of the file and every witness of the file that
# scripts/vacuity-audit.witnessed names, so deleting a `#print axioms` line cannot shrink the check.
# It also fails if any module outside lean/Proofs/Vacuity/ imports a Proofs.Vacuity module: the PreparedKeys evaluations take
# tens of minutes, and the default build roots must not pull them in.
# Usage: scripts/vacuity-witness-files.sh FILE ...    (FILE relative to lean/, e.g. Proofs/Vacuity/Outcomes.lean)
# Run after the default build (scripts/lean-check.sh builds the default targets first; `lake build` would build them anyway).
# PR gate (scripts/lean-check.sh): Outcomes.lean and MixedBounds.lean. Weekly (scripts/vacuity-weekly.sh): PreparedKeys.lean.
# Measured times are in bench/results/2026-12-08-vacuity-audit.md, "CI gates".
set -euo pipefail
SCRIPTS="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$(cd "${VACUITY_LEAN_DIR:-$SCRIPTS/../lean}" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
[ $# -gt 0 ] || { echo "usage: $0 FILE ..." >&2; exit 2; }
python3 -I "$SCRIPTS/vacuity-audit.py" --witness-file-self-test
# The Vacuity modules stay out of the default build: no root module and no module of Impl, Spec, Proofs, SpecTests, ImplZ or
# ProofsZ outside Proofs/Vacuity/ may import one (the same kind of check scripts/witness-check.sh makes for TopWitness).
if (cd "$LEAN_DIR" && grep -nE '^import +Proofs\.Vacuity' ./*.lean $(find Impl Spec Proofs SpecTests ImplZ ProofsZ -name '*.lean' -not -path 'Proofs/Vacuity/*' 2>/dev/null)); then
  echo "VACUITY WITNESS FILES FAIL: a module outside Proofs/Vacuity imports a Proofs.Vacuity module (they must stay out of the default build)"
  exit 1
fi
mkdir -p "$LEAN_DIR/.lake"
n=0
for f in "$@"; do
  log="$LEAN_DIR/.lake/vacuity-witness-$(basename "$f" .lean).log"
  [ -f "$LEAN_DIR/$f" ] || { echo "VACUITY WITNESS FILES FAIL: $f not found"; exit 1; }
  t0=$(date +%s)
  rc=0
  mod="$(echo "${f%.lean}" | tr / .)"
  (cd "$LEAN_DIR" && timeout "${VACUITY_FILE_TIMEOUT:-7200}" lake build "$mod") > "$log" 2>&1 || rc=$?
  echo "$f: lake build $mod exited $rc in $(( $(date +%s) - t0 )) s"
  grep -E "depends on axioms|does not depend on any axioms|(^|[^a-z])error|declaration uses 'sorry'" "$log" | cut -c1-240 || true
  python3 -I "$SCRIPTS/vacuity-audit.py" --witness-file "$f" "$log" "$rc" --lean-dir "$LEAN_DIR" \
    --manifest "$SCRIPTS/vacuity-witness-files.txt" --witnessed "$SCRIPTS/vacuity-audit.witnessed" \
    || { echo "VACUITY WITNESS FILES FAIL: $f"; exit 1; }
  n=$((n + 1))
done
echo "VACUITY WITNESS FILES OK: $n files: $*"
