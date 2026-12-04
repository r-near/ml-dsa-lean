#!/usr/bin/env bash
# Fail unless every extracted def in lean/Impl/Funs.lean (and every theorem named in lean/headline-theorems.txt)
# depends only on propext, Classical.choice, Quot.sound. sorryAx or anything else is a failure.
# lean/headline-theorems.txt: one fully qualified name per line; `import Mod` lines add imports; `#` comments.
# Usage: scripts/check-axioms.sh [--list FILE] [--no-impl] [--impl-dir DIR]
#   --list FILE     read the names from FILE (relative to lean/) instead of headline-theorems.txt
#   --no-impl       skip the extracted defs of Impl/Funs.lean (scripts/witness-check.sh uses both flags)
#   --impl-dir DIR  check the extracted defs of DIR/Funs.lean instead (ImplZ: the zeroize build; scripts/lean-check.sh
#                   runs it with --list headline-theorems-zeroize.txt)
set -euo pipefail
LIST=headline-theorems.txt
IMPL=1
IMPL_DIR=Impl
usage() { echo "usage: $0 [--list FILE] [--no-impl] [--impl-dir Impl|ImplZ]" >&2; exit 2; }
while [ $# -gt 0 ]; do
  case "$1" in
    --list) [ $# -ge 2 ] || usage; LIST="$2"; shift 2 ;;
    --no-impl) IMPL=0; shift ;;
    --impl-dir) [ $# -ge 2 ] || usage; IMPL_DIR="$2"; shift 2 ;;
    *) usage ;;
  esac
done
case "$IMPL_DIR" in Impl|ImplZ) ;; *) usage ;; esac
cd "$(dirname "$0")/../lean"
# The list is required, the default one included, and must name at least one declaration: a missing or empty list
# would otherwise leave only the extracted defs checked and still pass.
if [ ! -f "$LIST" ]; then echo "AXIOM GATE FAIL: list file $LIST not found" >&2; exit 1; fi
if ! grep -qvE '^(import |#|[[:space:]]*$)' "$LIST"; then echo "AXIOM GATE FAIL: list file $LIST names no declarations" >&2; exit 1; fi
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p .lake
TAG=$(basename "$LIST" .txt)-$IMPL_DIR
F=.lake/axioms-check-$TAG.lean
OUT=.lake/axioms-check-$TAG.out
{
  [ "$IMPL" = 1 ] && echo "import $IMPL_DIR.Funs" || true
  grep -E '^import ' "$LIST" || true
  [ "$IMPL" = 1 ] && grep -oE '^(@\[[^]]*\] *)?(divergent )?def [A-Za-z0-9_.]+' "$IMPL_DIR/Funs.lean" | awk -v d="$IMPL_DIR" '{print "#print axioms "d"."$NF}' || true
  grep -vE '^(import |#|[[:space:]]*$)' "$LIST" | awk '{print "#print axioms "$1}'
} > "$F"
echo "defs/theorems to check: $(grep -c '^#print' "$F")"
timeout 1800 lake env lean "$F" > "$OUT" 2>&1 || true
python3 -I - "$F" "$OUT" "$IMPL" "$IMPL_DIR" <<'PY'
import re, sys
want = [l.split()[-1] for l in open(sys.argv[1]) if l.startswith('#print')]
n_impl = sum(1 for n in want if n.startswith(sys.argv[4] + '.')) if sys.argv[3] == '1' else 0
out = open(sys.argv[2]).read()
OK = {'propext', 'Classical.choice', 'Quot.sound'}
seen, bad = {}, []
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out):
    seen[m.group(1)] = {a.strip() for a in (m.group(3) or '').split(',') if a.strip()}
for n in want:
    if n not in seen: bad.append(f'{n}: no axiom report')
    elif seen[n] - OK: bad.append(f'{n}: {sorted(seen[n] - OK)}')
errs = [l for l in out.splitlines() if 'error' in l.lower()]
used = sorted(set().union(*seen.values())) if seen else []
print(f'checked: {len(want)}  reported: {len(seen)}  axioms used: {used}')
if sys.argv[3] == '1' and n_impl == 0: bad.append(f'no extracted defs found in {sys.argv[4]}/Funs.lean')
if len(want) == n_impl: bad.append('no declarations from the list were checked')
if bad or errs or not want:
    print('AXIOM GATE FAIL'); [print('  ', b) for b in bad[:20]]; [print('  ', e) for e in errs[:10]]
    sys.exit(1)
print('AXIOM GATE OK')
PY
