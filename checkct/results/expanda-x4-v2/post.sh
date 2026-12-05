#!/usr/bin/env bash
# Step 3 of checkct/results/expanda-x4-v2 (run on the Linux build box from the repository root, after run-cell.sh):
#   bash checkct/results/expanda-x4-v2/post.sh
# A copy of the earlier branch's checkct/results/expanda-x4/post.sh. For every cell that run-cell.sh ran, writes the table of
# this tree's verdicts for the whole cell (CELL.carried.verdicts.tsv): main's record's row for each probe that reaches only
# unchanged code (SAME in compare/probe-reach-final.txt, the final source; the same SAME/CHANGED split as compare/probe-reach.txt in every cell that both list), and this tree's row for each rerun probe (the cell's run, then its
# reruns, in that order, later rows replacing earlier ones; for riscv32imac the 27 rows of J's job expanda-v2-rv come
# before the cell's). Then compares it with main's record (checkct/sweep-compare.py: CELL.carried.compare.txt) and the leak
# and cut sites with sites.py (CELL.sites.txt), and prints every post-processed file as `@@@FILE cells/NAME` ... `@@@END`
# blocks, with the box's home directory written as ~, for copying into the repository.
set -o pipefail
S=$HOME/rx/scratch/expanda-v2-C
P=$S/post
R=checkct/results/expanda-x4-v2
ZB=checkct/results/zeroize-stack-c53ee71
SW=checkct/results/sweep-1d8b5c5
base() { # CELL: main's record for the cell
  case $1 in
    x86_64-default-zeroize|x86_64-nearcore-exact-novec-zeroize) echo $ZB/cells/$1.verdicts.tsv ;;
    whole-*) w=${1#whole-}; echo $ZB/whole/${w%-whole_*}-whole_${w##*-whole_}.verdicts.tsv ;;
    *) echo $SW/$1.verdicts.tsv ;;
  esac
}
# J's riscv32imac rows (job expanda-v2-rv, the barrier tree: 27 probes; and the tree without the barrier: 6 probes).
for t in barrier nobarrier; do
  [ -f ~/rx/scratch/expanda-v2/rv-$t.log ] && python3 -I checkct/verdicts-tsv.py ~/rx/scratch/expanda-v2/rv-$t.log > "$P/riscv-J-$t.verdicts.tsv"
done
merge() { # OUT_TSV TSV...: the rows of the TSVs, later ones replacing earlier ones per probe
  python3 -I - "$@" <<'PY'
import sys
out, rows, order = sys.argv[1], {}, []
for p in sys.argv[2:]:
    for line in open(p, encoding='utf-8'):
        k = line.split('\t', 1)[0]
        if k not in rows:
            order.append(k)
        rows[k] = line
open(out, 'w').write(''.join(rows[k] for k in sorted(order)))
PY
}
cells=$(cd "$P" && ls *.summary.txt | sed 's/\.summary\.txt$//' | grep -vE '^(rerun-|census-)')
for c in $cells; do
  b=$(base "$c")
  [ -f "$b" ] || { echo "== $c: no table in main's record"; continue; }
  same=$P/$c.same.verdicts.tsv
  # main's rows for the probes that reach only unchanged code (whole-function probes: none of these is SAME-only)
  if grep -q "^CELL REACH $c:" "$R/compare/probe-reach-final.txt" 2>/dev/null; then
    awk -v c="$c" '/^== /{f = index($0, "== " c " (") == 1} f && $1 == "SAME" {print $2}' "$R/compare/probe-reach-final.txt" | sed 's/.*:://' > "$P/$c.same.txt"
  else : > "$P/$c.same.txt"; fi
  grep -F -w -f "$P/$c.same.txt" "$b" | awk -F'\t' 'NR == FNR {s[$1]; next} $1 in s' "$P/$c.same.txt" - > "$same"
  extra=()
  [ "$c" = riscv32imac ] && [ -f "$P/riscv-J-barrier.verdicts.tsv" ] && extra=("$P/riscv-J-barrier.verdicts.tsv")
  merge "$P/$c.carried.verdicts.tsv" "$same" "${extra[@]}" "$P/$c.verdicts.tsv" $(ls "$P"/rerun-$c-[0-9]*.verdicts.tsv 2>/dev/null)
  # A census rerun (rerun-CELL-*) goes into the cell's table only where main's table has the censuses (AArch64); elsewhere
  # the censuses are compared on their own (README section 4).
  grep -q '^census_sign' "$b" || { grep -v '^census_sign' "$P/$c.carried.verdicts.tsv" > "$P/$c.carried.tmp"; mv "$P/$c.carried.tmp" "$P/$c.carried.verdicts.tsv"; }
  python3 -I checkct/sweep-compare.py "$b" "$P/$c.carried.verdicts.tsv" > "$P/$c.carried.compare.txt"
  python3 -I "$R/sites.py" "$b" "$P/$c.carried.verdicts.tsv" > "$P/$c.sites.txt"
  echo "== $c: $(wc -l < "$P/$c.same.txt") carried from main + $(($(wc -l < "$P/$c.carried.verdicts.tsv") - $(wc -l < "$same"))) rerun rows: $(cut -f2 "$P/$c.carried.verdicts.tsv" | sort | uniq -c | tr '\n' ' ')"
  echo "   against ${b#checkct/results/}: $(tail -1 "$P/$c.carried.compare.txt")"
  grep '^VERDICT' "$P/$c.carried.compare.txt" | sed 's/^/   /'
  echo "   sites: $(tail -1 "$P/$c.sites.txt")"
done
for f in "$P"/*; do
  case $f in *.unknowns.err) [ -s "$f" ] || continue ;; esac
  echo "@@@FILE cells/$(basename "$f")"
  sed "s#$HOME#~#g" "$f"
  echo "@@@END"
done > "$S/post-dump.txt"
echo "dump: $(grep -c '^@@@FILE' "$S/post-dump.txt") files, $(wc -c < "$S/post-dump.txt") bytes"
