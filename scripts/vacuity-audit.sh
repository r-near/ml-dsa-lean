#!/usr/bin/env bash
# Vacuity audit of the Lean theorem lists (bench/results/2026-12-08-vacuity-audit.md, bench/results/2026-12-09-vacuity.md):
# classify every statement of lean/headline-theorems.txt, lean/fast-verify-theorems.txt, lean/keccak4-theorems.txt and the
# zeroize build's lean/headline-theorems-zeroize.txt (each distinct name once) by its hypotheses, flag trivial conclusions,
# and record which premise-free theorems reach each one. Needs the default Lean targets built (Impl Spec Proofs ImplZ ProofsZ).
# Usage: scripts/vacuity-audit.sh [--witness] [OUT_JSONL]      (default lean/.lake/vacuity-audit.jsonl), then
#        python3 -I scripts/vacuity-audit.py OUT_JSONL
# The PR gate is scripts/vacuity-gate.sh (inventory, conclusion probes, self-test); the weekly witness run is
# scripts/vacuity-weekly.sh.
# Env (besides those of witness mode below): VACUITY_LISTS (space-separated list files, relative to lean/ or absolute; default
# the four lists), VACUITY_FORCE_TIMEOUT (one statement whose probes get a one-heartbeat budget), VACUITY_EXTRA_DECLS (a
# Lean file appended to the generated file before the #eval: fixture declarations), VACUITY_TAG (suffix of the generated
# file's name, so a fixture run does not overwrite the main one). The last three are for the gate's self-test.
set -euo pipefail
SCRIPTS="$(cd "$(dirname "$0")" && pwd)"
cd "${VACUITY_LEAN_DIR:-$SCRIPTS/../lean}"
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p .lake
MODE=main
if [ "${1:-}" = "--witness" ]; then MODE=witnessMain; shift; fi
OUT="${1:-.lake/vacuity-audit.jsonl}"
F=".lake/vacuity-audit-$MODE-$(echo "${VACUITY_SHARD:-0/1}" | tr / _)${VACUITY_TAG:-}.lean"
{
  echo 'import Lean'
  cat headline-theorems.txt fast-verify-theorems.txt keccak4-theorems.txt headline-theorems-zeroize.txt | grep -E '^import ' | sort -u
  cat "$SCRIPTS/vacuity-audit.lean"
  if [ -n "${VACUITY_EXTRA_DECLS:-}" ]; then cat "$VACUITY_EXTRA_DECLS"; fi
  echo 'set_option maxHeartbeats 0'; echo 'set_option Elab.async false'; echo "#eval VacuityAudit.$MODE"
} > "$F"
if [ "$MODE" = witnessMain ]; then
  # Witness mode appends to $OUT as it goes (VACUITY_OUT), so a killed run keeps its lines; VACUITY_MEM_KB caps the address
  # space. When a run dies (a statement exhausted memory), the statement it was on is recorded as `VACWIT crash` and the run
  # resumes after it, skipping the statements already done.
  : > "$OUT"
  SKIPF="$OUT.skip"
  # VACUITY_SKIP_SEED: names known to exhaust memory (one per line), skipped from the start and reported as `VACWIT crash`.
  : > "$SKIPF"
  if [ -n "${VACUITY_SKIP_SEED:-}" ]; then
    grep -v '^#' "$VACUITY_SKIP_SEED" | while read -r n; do [ -n "$n" ] && echo "VACWIT crash $n (seeded: exhausted memory in an earlier run)"; done >> "$OUT"
    grep -v '^#' "$VACUITY_SKIP_SEED" > "$SKIPF"
  fi
  # VACUITY_RESTART_KB (see vacuity-audit.lean): a process that printed VACWITRESTART is followed by a fresh one, which does
  # not count as a resume.
  attempt=0
  while :; do
    rc=0
    ( ulimit -v "${VACUITY_MEM_KB:-50000000}"; VACUITY_OUT="$OUT" VACUITY_SKIPFILE="$SKIPF" \
         timeout "${VACUITY_TIMEOUT:-3600}" lake env lean "$F" > "$OUT.log" 2>&1 ) || rc=$?
    # A run that reached the end counts even if Lean exits nonzero (a tactic error message logged by a failed attempt).
    if tail -1 "$OUT" | grep -q '^VACWITDONE'; then break; fi
    if [ "$rc" -eq 0 ] && tail -1 "$OUT" | grep -q '^VACWITRESTART'; then
      grep -oE '^VACWIT (ok|fail|skip|crash) [^ ]+' "$OUT" | awk '{print $3}' > "$SKIPF"
      continue
    fi
    attempt=$((attempt + 1))
    if [ "$attempt" -gt "${VACUITY_RESUMES:-15}" ]; then echo "VACUITY AUDIT FAIL: more than ${VACUITY_RESUMES:-15} crashes"; exit 1; fi
    last=$(grep -E '^VACWIT start ' "$OUT" | tail -1 | awk '{print $3}')
    if [ -z "$last" ] || grep -qE "^VACWIT (ok|fail|crash) $last( |$)" "$OUT"; then
      tail -20 "$OUT.log"; echo "VACUITY AUDIT FAIL: lean failed outside a statement"; exit 1
    fi
    echo "VACWIT crash $last (attempt $attempt, exit $rc: $(grep -m1 -oE 'out of memory|Killed|exhausted|timeout' "$OUT.log" || echo 'lean exited nonzero'))" >> "$OUT"
    grep -oE '^VACWIT (ok|fail|skip|crash) [^ ]+' "$OUT" | awk '{print $3}' > "$SKIPF"
  done
else
  timeout "${VACUITY_TIMEOUT:-3600}" lake env lean "$F" > "$OUT.log" 2>&1 || { tail -40 "$OUT.log"; echo "VACUITY AUDIT FAIL: lean failed"; exit 1; }
  grep -E '^VAC' "$OUT.log" > "$OUT"
fi
grep -vE "^VAC" "$OUT.log" | grep -nE "(^|[^a-z])error" | head -20 || true
tail -1 "$OUT"
if [ "$MODE" = main ]; then echo "VACUITY AUDIT LEAN OK: $(grep -c '^VAC ' "$OUT") statements"; else echo "VACUITY WITNESS DONE: $(grep -c '^VACWIT ok' "$OUT") ok, $(grep -c '^VACWIT fail' "$OUT") fail, $(grep -c '^VACWIT crash' "$OUT") crash"; fi
