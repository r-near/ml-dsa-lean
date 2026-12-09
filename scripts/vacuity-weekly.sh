#!/usr/bin/env bash
# Weekly vacuity witnesses (bench/results/2026-12-08-vacuity-audit.md, "CI gates"; bench/results/2026-12-09-vacuity.md;
# .github/workflows/lean.yml, job `vacuity-weekly`). Needs the default Lean targets built (Impl Spec Proofs ImplZ ProofsZ).
# Steps, in order (default: all):
#   shard<i>       the automatic witness generator (scripts/vacuity-audit.sh --witness) over the four theorem lists (the
#                  zeroize build's included, each distinct name once) on shard i of SHARDS, with the
#                  memory settings below; output lean/.lake/vacuity-weekly-<i>.jsonl
#   check          fails unless every name of scripts/vacuity-expected-ok.txt comes out `VACWIT ok` with only propext,
#                  Classical.choice and Quot.sound (sorryAx or any other axiom on an ok line is a failure, and every shard
#                  must reach its VACWITDONE line); a name that newly comes out ok is reported, not a failure
#   prepared-keys  the three lean/Proofs/Vacuity/ files through scripts/vacuity-witness-files.sh, which builds them as
#                  module targets: no error, PreparedKeys' six declarations (and the others') each with
#                  `depends on axioms: [propext, Classical.choice, Quot.sound]` (or fewer)
#   no-decls       scripts/check-no-decls.sh --vacuity-built: the no-declarations scan with the three Proofs.Vacuity modules
#                  built, so its environment scan covers PreparedKeys, which the PR gate leaves to the text scan
# Usage: scripts/vacuity-weekly.sh [STEP ...]        e.g. scripts/vacuity-weekly.sh shard0 shard1 shard2 check
# Prints `VACUITY WEEKLY OK: ...` only if every step it ran passed.
#
# Memory. Each `lean` process maps about 11 GiB of address space it never touches (the imported .olean files), so the
# address-space cap VACUITY_MEM_KB (`ulimit -v`) bounds the resident size at about the cap minus that. On this base, with the
# zeroize build's modules imported too and LEAN_NUM_THREADS=2 as in CI, a process starts at VmRSS 3.85 GiB (4039628 kB) and
# VmPeak 15.09 GiB (15818016 kB), so 11.24 GiB untouched; on 2026-12-08 (three lists, base 404a0ca) it was 3.7 GiB and
# 13.9 GiB (14619060 kB), and the cap was 25 GiB. The cap is now 26 GiB, which keeps the resident bound at about 14.8 GiB.
# VACUITY_RESTART_KB starts a fresh process after any statement that leaves the
# resident size above it, so a statement inherits at most 6 GiB from the ones before it and leftover memory cannot push a
# later one over the cap (the expected-ok list was derived with one process per statement). Statements that exhaust the cap are
# recorded as `VACWIT crash` and the run resumes after them; scripts/vacuity-audit.skip seeds the known ones so no time is
# spent on them.
# Measured on this base natively on the build box (LEAN_NUM_THREADS=2): bench/results/2026-12-09-vacuity.md. The 2026-12-08
# container measurements (16 GB, 4 CPUs; three lists, base 404a0ca) are history in bench/results/2026-12-08-vacuity-audit.md:
# shards 341 to 446 s each, prepared-keys 2385 s, at most 9.4 GB anonymous memory, oom_kill 0. The margin of the expected-ok
# list is in its header.
set -euo pipefail
SCRIPTS="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$(cd "${VACUITY_LEAN_DIR:-$SCRIPTS/../lean}" && pwd)"
export VACUITY_LEAN_DIR="$LEAN_DIR"
SHARDS=3
MEM_KB=27262976      # 26 GiB of address space: about 14.8 GiB resident with LEAN_NUM_THREADS=2 (11.24 GiB of it untouched)
RESTART_KB=6291456   # a fresh process once a statement leaves more than 6 GiB resident
STEPS=("$@")
[ ${#STEPS[@]} -gt 0 ] || { for i in $(seq 0 $((SHARDS - 1))); do STEPS+=("shard$i"); done; STEPS+=(check prepared-keys no-decls); }
mkdir -p "$LEAN_DIR/.lake"
python3 -I "$SCRIPTS/vacuity-audit.py" --weekly-self-test
for step in "${STEPS[@]}"; do
  case "$step" in
    shard*)
      i="${step#shard}"
      [[ "$i" =~ ^[0-9]+$ ]] && [ "$i" -lt "$SHARDS" ] || { echo "VACUITY WEEKLY FAIL: unknown step $step"; exit 1; }
      t0=$(date +%s)
      env -u VACUITY_LISTS -u VACUITY_FORCE_TIMEOUT -u VACUITY_EXTRA_DECLS -u VACUITY_HB_SCALE \
        VACUITY_SHARD="$i/$SHARDS" VACUITY_SKIP_SEED="$SCRIPTS/vacuity-audit.skip" VACUITY_MEM_KB="$MEM_KB" \
        VACUITY_RESTART_KB="$RESTART_KB" VACUITY_RESUMES=60 VACUITY_TAG=-weekly \
        "$SCRIPTS/vacuity-audit.sh" --witness "$LEAN_DIR/.lake/vacuity-weekly-$i.jsonl" \
        || { echo "VACUITY WEEKLY FAIL: shard $i/$SHARDS"; exit 1; }
      echo "vacuity weekly: shard $i/$SHARDS took $(( $(date +%s) - t0 )) s, largest VmHWM $(grep -oE 'hwm=[0-9]+' "$LEAN_DIR/.lake/vacuity-weekly-$i.jsonl" | cut -d= -f2 | sort -n | tail -1) kB"
      ;;
    check)
      files=()
      for i in $(seq 0 $((SHARDS - 1))); do files+=("$LEAN_DIR/.lake/vacuity-weekly-$i.jsonl"); done
      python3 -I "$SCRIPTS/vacuity-audit.py" --weekly "${files[@]}" --expected-ok "$SCRIPTS/vacuity-expected-ok.txt" \
        || { echo "VACUITY WEEKLY FAIL: witnesses"; exit 1; }
      ;;
    prepared-keys)
      VACUITY_FILE_TIMEOUT=10800 "$SCRIPTS/vacuity-witness-files.sh" Proofs/Vacuity/Outcomes.lean \
        Proofs/Vacuity/MixedBounds.lean Proofs/Vacuity/PreparedKeys.lean || { echo "VACUITY WEEKLY FAIL: PreparedKeys"; exit 1; }
      ;;
    no-decls)
      "$SCRIPTS/check-no-decls.sh" --vacuity-built || { echo "VACUITY WEEKLY FAIL: no-decls"; exit 1; }
      ;;
    *) echo "VACUITY WEEKLY FAIL: unknown step $step"; exit 1 ;;
  esac
done
echo "VACUITY WEEKLY OK: ${STEPS[*]}"
