#!/usr/bin/env bash
# Follow-up of sib-cause.sh on the files it left on the box (no build): the dumps of sample_in_ball around the pass at
# which its 8 `store volatile i8` disappear (sib-cause.log, section 1c: after SROAPass dump 28 has 8, after DSEPass dump 36
# has 0). Prints the header of every dump of the function from 26 to 38 (numbered as sib-cause.sh numbers them), the
# volatile stores and `s`-related lines of the last dump before DSEPass and of the DSEPass dump, and their diff.
#   bash checkct/results/zeroize-stack-b53758e/sib-cause-dse.sh > sib-cause-dse.log
set -o pipefail
O=$HOME/rx/scratch/zstack5/cause/out
[ -f "$O/print-changed.txt" ] || { echo "no sib-cause.sh output"; exit 1; }
MANG=_RNvNtCshGV2KsPgh69_6driver8sampling14sample_in_ball
echo "== dump headers 26..38 (sib-cause.sh numbering)"
grep "IR Dump" "$O/print-changed.txt" | awk -v fn="$MANG" 'index($0, fn) && $0 !~ /omitted|filtered out|ignored|invalidated|no change/ { n++; if (n >= 26 && n <= 38) printf "   %4d %s\n", n, $0 }' |
  sed -E "s/ on [(]?_R[^ ]*//; s/ in function _R[^ ]*//"
D=$(grep "IR Dump" "$O/print-changed.txt" | awk -v fn="$MANG" 'index($0, fn) && $0 !~ /omitted|filtered out|ignored|invalidated|no change/ { n++; if (n > 28 && $0 ~ /DSEPass/) { print n; exit } }')
P=$((D - 1)); PP=$(printf "%04d" $P); DD=$(printf "%04d" $D)
echo "== DSEPass is dump $D; dump $P is the one before it"
for d in $PP $DD; do
  f=$O/pc/$d.ll
  echo "-- dump $d: $(grep -c 'store volatile i8' $f) store volatile i8, $(grep -c 'store volatile' $f) store volatile; allocas, volatile i8 stores, lifetime/ret lines, the blocks that hold them:"
  grep -nE 'alloca|store volatile i8|lifetime|^ +ret |^[0-9]+:|unreachable|call .*(wipe|squeeze|zeroize)|asm ' "$f" | grep -v dbg_ | sed -E 's/, !(alias.scope|noalias|dbg) ![0-9]+//g; s/^/   /' | head -120
done
echo "== diff dump $P -> dump $D (debug records dropped)"
diff -u <(grep -v '#dbg_' $O/pc/$PP.ll | sed -E 's/, !(alias.scope|noalias|dbg) ![0-9]+//g') <(grep -v '#dbg_' $O/pc/$DD.ll | sed -E 's/, !(alias.scope|noalias|dbg) ![0-9]+//g') | head -150 | sed 's/^/   /'
echo "SIB-CAUSE-DSE END"
