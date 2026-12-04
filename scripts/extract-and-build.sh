#!/usr/bin/env bash
# One entry point (run on Linux): extract, check the written tree, then the Lean done-gate (scripts/lean-check.sh: lake build,
# the cfg inventory, the README counts, every axiom list, the no-decls gate, the reachable-defs walk and feature independence).
# The build and the gates are not repeated here, so this script cannot drift from the done-gate. Non-zero exit on any failure.
# Usage: scripts/extract-and-build.sh [extract.py options, e.g. --src DIR]   (without options: both builds, lean/Impl and lean/ImplZ)
#   With options, the extracted tree is not checked against src/ and the gates still run on the committed src/ and lean/:
#   only a run without options, ending in "PIPELINE OK  ...", is a full check.
# Writes the gate result to lean/.lake/pipeline-result.json (untracked), not into lean/Impl/extract-report.json.
# Prerequisite (once per machine): scripts/setup-tools.sh
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
t0=$(date +%s)
echo "== extract"
python3 scripts/extract.py "$@"
# Without options, also the zeroize build (lean/ImplZ); `extract_hash.py check` checks both trees.
if [ $# -eq 0 ]; then python3 scripts/extract.py --features zeroize; fi
# Validate the written trees (no symlink or stray file in lean/Impl or lean/ImplZ, hashes as recorded) before building them.
if [ $# -eq 0 ]; then python3 -I scripts/extract_hash.py check; else echo "note: extract.py options given; skipping the lean/Impl check" >&2; fi
t1=$(date +%s)
echo "== lean-check"
mkdir -p lean/.lake
rc=0
scripts/lean-check.sh 2>&1 | tee lean/.lake/pipeline-check.log || rc=$?
[ "$rc" -eq 0 ] && tail -1 lean/.lake/pipeline-check.log | grep -qx 'LEAN CHECK OK: ' || { echo "PIPELINE FAILED: scripts/lean-check.sh" >&2; exit 1; }
t2=$(date +%s)
# The result goes to an untracked file: extract-report.json stays the deterministic record that plain extraction writes, so
# that the ci.yml (job lean) comparison with a fresh extraction passes after this pipeline.
python3 -I - <<PY
import json
log = open('lean/.lake/pipeline-check.log').read().splitlines()
r = {'lean_check': 'ok', 'extract_options': $# != 0,
     'axioms_summary': [l for l in log if l.startswith('checked')]}
json.dump(r, open('lean/.lake/pipeline-result.json', 'w'), indent=1); open('lean/.lake/pipeline-result.json', 'a').write('\n')
PY
if [ $# -eq 0 ]; then
  echo "PIPELINE OK  extract=$((t1-t0))s lean-check=$((t2-t1))s"
else
  echo "PIPELINE OK (PARTIAL: extract.py options given, the extracted tree was not checked against src/)  extract=$((t1-t0))s lean-check=$((t2-t1))s"
fi
