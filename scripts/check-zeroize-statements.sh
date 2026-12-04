#!/usr/bin/env bash
# The theorems about the zeroize build are about it: no statement of lean/headline-theorems-zeroize.txt (the transferred and
# shared theorems) and no transferred definition of lean/ProofsZ/Defs reaches a function of the default build (lean/Impl),
# directly or through definitions and types of lean/Proofs, lean/ProofsZ and lean/Spec, selected by module. The five
# Impl-level equalities lean/ProofsZ/Into is built on are the positive control: each must reach one. Details in
# scripts/lean/ZeroizeStatements.lean. Needs the Lean libraries built (scripts/lean-check.sh builds them first).
# Usage: scripts/check-zeroize-statements.sh
set -uo pipefail
SCRIPTS="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPTS/../lean"
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p .lake
drv=.lake/zeroize-statements-check.lean
out=.lake/zeroize-statements-check.out
{ echo 'import ProofsZ'; cat "$SCRIPTS/lean/ZeroizeStatements.lean"; } > "$drv"
timeout 1800 lake env lean "$drv" > "$out" 2>&1
rc=$?
cat "$out"
if [ "$rc" -eq 0 ] && grep -q '^ZEROIZE STATEMENTS OK' "$out"; then exit 0; fi
echo "ZEROIZE STATEMENTS GATE FAIL"
exit 1
