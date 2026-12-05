#!/usr/bin/env bash
# Box (x86_64 Linux) driver, run from the root of the rx job snapshot of the new tree:
#   box.sh setup   copy the snapshot to $W/base and reverse-apply src.patch there (b3a6444's src/; checked against base-src.md5)
#   box.sh checkbase   re-check $W/base against base-src.md5 and the binaries against linux/md5.txt
#   box.sh build   xab.sh build in both trees (plain, nc, avx2) and xab.sh micro in the new tree; md5 of the binaries
#   box.sh stack   tools/stack/run.sh in both trees; reports copied to $W/stack-{new,base}
#   box.sh run PASSES   the timing: three idle physical cores, paddings 0 / 672 / 2752 at once, all six binaries
#   box.sh run2 PASSES [FIRST]   run 2: as run, but cores re-picked before every pass, old/new of a variant back to back,
#                  per-invocation CPU-time and sibling-busy evidence (INV lines); tags TAGP-pad0 / -pad672 / -pad2752 (TAGP default r2; the final run used f)
#   box.sh micro   xmicro pinned to one idle core, each variant, twice
#   box.sh sweep   padding sweep 0..4032 step 128, old and new, one idle core per variant, twice (sweep-VARIANT.log)
#   box.sh setcheck   xbench with one set per process against all three sets per process, interleaved (setcheck.log)
set -o pipefail
W=${W:-$HOME/rx/scratch/expanda-v2-B}
export AB=$W/ab
HERE=bench/results/2026-12-04-expanda-x4-v2
NEW=$PWD
OUT=$NEW/xout/$1
mkdir -p "$W" "$AB" "$OUT"
ld() { echo "load $(cut -d' ' -f1-3 /proc/loadavg) at $(date -u +%T)"; }
# every job: the snapshot's src/ must be the new tree
# (src/api_cleared.rs is left out of both checks: it is compiled only with the `zeroize` feature, which no build here
# enables, and another job regenerates it; its sha256 is logged instead)
srcsum() { for f in src/*.rs; do [ "$f" = src/api_cleared.rs ] || md5sum "$f"; done | awk '{print $1, $2}' | sort -k2; }
srcsum | diff - <(sort -k2 $HERE/new-src.md5) && echo "NEW SRC OK" || exit 1
echo "api_cleared.rs sha256 $(sha256sum src/api_cleared.rs | cut -d' ' -f1)"
case "$1" in
setup)
  rm -rf "$AB" && mkdir -p "$AB"
  rm -rf "$W/base" && mkdir -p "$W/base"
  tar -C "$NEW" --exclude=./target --exclude=./lean/.lake --exclude=./.lake -cf - . | tar -C "$W/base" -xf - || exit 1
  (cd "$W/base" && patch -R -p1 < $HERE/src.patch) || exit 1
  (cd "$W/base" && srcsum) | diff - <(sort -k2 $HERE/base-src.md5) && echo "BASE SRC OK (b3a6444)" || exit 1
  echo pull-test > "$OUT/pull-test.txt"; echo "SETUP OK"
  ;;
checkbase)
  # re-check the existing $W/base (setup's check, without rebuilding it) and the binaries the timing used
  (cd "$W/base" && srcsum) | diff - <(sort -k2 $HERE/base-src.md5) && echo "BASE SRC OK (b3a6444)" || exit 1
  echo "base api_cleared.rs sha256 $(cd "$W/base" && sha256sum src/api_cleared.rs | cut -d' ' -f1)"
  (cd "$AB" && md5sum bench-* xbench-* xmicro-*) | diff - <(grep -v rustc $HERE/linux/md5.txt) && echo "BINARIES OK (as linux/md5.txt)" || exit 1
  ;;
build)
  ld
  (cd "$W/base" && bash $HERE/xab.sh build old) || exit 1
  bash $HERE/xab.sh build new || exit 1
  bash $HERE/xab.sh micro new || exit 1
  (cd "$AB" && md5sum bench-* xbench-* xmicro-*) | tee "$OUT/md5.txt"
  for b in bench xbench; do for v in plain nc avx2; do
    [ "$(md5sum < "$AB/$b-old-$v")" != "$(md5sum < "$AB/$b-new-$v")" ] || { echo "SAME BINARY $b-$v"; exit 1; }
  done; done
  cp "$AB"/rustc-*.txt "$OUT/"
  ld; echo "BUILD OK"
  ;;
stack)
  ld
  for t in new base; do
    d=$NEW; [ $t = base ] && d=$W/base
    echo "######## stack $t"
    (cd "$d" && bash tools/stack/run.sh > "$W/stack-$t.log" 2>&1) || { tail -30 "$W/stack-$t.log"; exit 1; }
    rm -rf "$W/stack-$t" && cp -r "$d/tools/stack/out" "$W/stack-$t"
    mkdir -p "$OUT/$t" && cp "$W/stack-$t.log" "$OUT/$t/stack.log" && (cd "$W/stack-$t" && cp --parents */*.report.md */dynamic*.txt dynamic-debug.txt "$OUT/$t/")
    tail -3 "$W/stack-$t.log"; ld
  done
  echo "STACK OK"
  ;;
run)
  P=${2:-5}
  ld; free -g | head -2
  cores=$(bash $HERE/xab.sh cores 3); echo "cores $cores"
  set -- $cores
  pads=(0 672 2752); i=0
  for c in "$@"; do
    PAD=${pads[$i]} bash $HERE/xab.sh run "$c" "$P" old-plain new-plain old-nc new-nc old-avx2 new-avx2 > "$AB/run-pad${pads[$i]}.log" 2>&1 &
    i=$((i + 1))
  done
  wait; ld
  cat "$AB"/run-pad*.log | grep -E "^#|DONE" ; grep -c "^==" "$AB"/run-pad*.log
  echo "RUN OK"
  ;;
run2)
  # run 2: PASSES passes; before every pass the three idlest physical cores are picked again, one padding per core,
  # and the three paddings run that pass at once (xab.sh pass), so old and new of a variant run back to back
  P0=${3:-1}; P=${2:-10}; TAGP=${TAGP:-r2}
  ld; free -g | head -2
  pads=(0 672 2752)
  for p in $(seq "$P0" $((P0 + P - 1))); do
    cores=$(bash $HERE/xab.sh cores 3); echo "pass $p cores $cores $(ld)"
    set -- $cores; i=0; pids=()
    for c in "$@"; do
      TAG=$TAGP-pad${pads[$i]} PAD=${pads[$i]} bash $HERE/xab.sh pass "$c" "$p" plain nc avx2 >> "$AB/run2-pad${pads[$i]}.log" 2>&1 &
      pids+=($!); i=$((i + 1))
    done
    for q in "${pids[@]}"; do wait "$q" || { echo "PASS $p FAILED"; tail -5 "$AB"/run2-pad*.log; exit 1; }; done
  done
  ld
  grep -h "XAB PASS DONE" "$AB"/run2-pad*.log | wc -l
  cp "$AB"/run2-pad*.log "$AB"/out-$TAGP-pad*.tsv "$OUT/"
  echo "RUN2 OK"
  ;;
micro)
  ld
  c=$(bash $HERE/xab.sh cores 1); echo "core $c"
  for v in plain nc avx2 plain nc avx2; do
    echo "## xmicro new-$v"; env -i PATH=$PATH setarch -R taskset -c $c "$AB/xmicro-new-$v" 31 || exit 1
  done 2>&1 | tee "$OUT/micro.log" || exit 1
  ld; echo "MICRO OK"
  ;;
sweep)
  # padding sweep: one idle core per variant (picked once), PAD 0..4032 in steps of 128 (the x86_64 L1D alias stride is
  # 4 KB), old and new back to back, xbench (pk_from_sk, signing_key) and bench's keygen, twice over; lines
  # SWEEP REP PAD TREE-VARIANT SET OP MEDIAN_US MIN_ROUND_US MAX_ROUND_US
  ld
  set -- $(bash $HERE/xab.sh cores 3); echo "cores $*"; i=0; pids=()
  for v in plain nc avx2; do
    c=${@:$((i + 1)):1}; i=$((i + 1))
    ( for rep in 1 2; do for pad in $(seq 0 128 4032); do PADV=$(head -c "$pad" /dev/zero | tr '\0' x); for t in old new; do
        { env -i PATH=$PATH PAD=$PADV setarch -R taskset -c $c "$AB/xbench-$t-$v" --label s --rounds 5
          env -i PATH=$PATH PAD=$PADV setarch -R taskset -c $c "$AB/bench-$t-$v" --label s --rounds 5 --only "ours keygen"; } 2>/dev/null |
          awk -v r=$rep -v p=$pad -v b=$t-$v -F'\t' '$1=="ROW" && $5=="ours" {printf "SWEEP %s %s %s %s %s %.2f %.2f %.2f\n", r, p, b, $3, $4, $6/1000, $8/1000, $9/1000}'
      done; done; echo "# rep $rep done $v core $c $(ld)"; done ) > "$AB/sweep-$v.log" 2>&1 &
    pids+=($!)
  done
  for q in "${pids[@]}"; do wait "$q" || { echo "SWEEP FAILED"; exit 1; }; done
  cp "$AB"/sweep-*.log "$OUT/"; ld; echo "SWEEP OK"
  ;;
setcheck)
  # does a set time differently when the same process ran the other sets first? xbench with --sets 65 (or 87) alone
  # against --sets 44,65,87, interleaved, padding 0, one idle core, old and new, plain and nc, 4 rounds; lines
  # SETCHECK ROUND TREE-VARIANT MODE SET OP MEDIAN_US MIN_ROUND_US MAX_ROUND_US
  ld; c=$(bash $HERE/xab.sh cores 1); echo "core $c"
  for r in 1 2 3 4; do for v in plain nc; do for t in old new; do for m in one all; do for st in 65 87; do
    [ $m = all ] && [ $st = 87 ] && continue
    s=$st; [ $m = all ] && s=44,65,87
    env -i PATH=$PATH PAD= setarch -R taskset -c $c "$AB/xbench-$t-$v" --label s --rounds 5 --sets $s 2>/dev/null |
      awk -v r=$r -v b=$t-$v -v m=$m -F'\t' '$1=="ROW" && $5=="ours" && $3!=44 {printf "SETCHECK %s %s %s %s %s %.2f %.2f %.2f\n", r, b, m, $3, $4, $6/1000, $8/1000, $9/1000}'
  done; done; done; done; echo "# round $r $(ld)"; done | tee "$OUT/setcheck.log"
  ld; echo "SETCHECK OK"
  ;;
esac
