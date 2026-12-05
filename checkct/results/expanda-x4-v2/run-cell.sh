#!/usr/bin/env bash
# Step 2 of checkct/results/expanda-x4-v2: one BINSEC cell on this tree (run on the Linux build box from the repository root):
#   bash checkct/results/expanda-x4-v2/run-cell.sh CELL
# A copy of the earlier branch's checkct/results/expanda-x4/run-cell.sh. CELL is a cell of the 1d8b5c5 sweep, run with that
# sweep's settings (docs/assurance-history.md, "Round 13 BINSEC sweep"), but only on the probes of its line in rerun-sets.txt
# (the probes that reach a function whose code differs between main's driver and this tree's: compare/probe-reach.txt):
#   x86_64-default, x86_64-nearcore, x86_64-nearcore-novec, thumbv7em, riscv32imac: run-select.sh, TIMEOUT=3600, JOBS=4,
#     32 GB cap (EXCLUDE=census_sign)
#   x86_64-default-zeroize: the same with EXCLUDE='census_sign|whole_' (as ../zeroize-probes-40a875f/job2.sh ran it)
#   x86_64-nearcore-exact, x86_64-nearcore-exact-novec: TIMEOUT=600, JOBS=8, 8 GB cap
#   x86_64-nearcore-exact-novec-zeroize: the same with EXCLUDE='census_sign|whole_'
#   x86_64-avx2, x86_64-nearcore-avx2: the changed ones of the 26 NTT probes of checkct/select-ntt.sh; 3600 s, 4 jobs, 32 GB
#   aarch64-noneon: aarch64.sh NONEON=1, TIMEOUT=3600, JOBS=4, 32 GB (with the censuses if they changed, as the sweep ran it)
#   whole-<default|nearcore-exact-novec>-<probe>: one whole-function probe of PR #16 (whole_keygen_44, whole_pk_from_sk_44,
#     _65, _87) alone in a ZEROIZE=1 build: JOBS=1, TIMEOUT=3600, TRACE=1, 16 GB
#   census-<x86_64-default|x86_64-nearcore|x86_64-nearcore-exact>[-<internal|prepared>]: whole-Sign censuses, JOBS=1, 3600 s,
#     TRACE=1, 125 GB (12 GB for nearcore-exact, where they are cut within seconds)
#   rerun-<CELL>:<regex>[:<timeout>[:<mem>[:<jobs>]]]: the probes matching regex of CELL alone (default 7200 s, 20 GB, 2 jobs),
#     TRACE=1, for the reruns of probes that ended unknown or error
# FULL=1 runs every probe of the cell instead of its rerun set (ONLY=.).
# Checks the tree against inputs-new.sha256 first (src/api_cleared.rs is reported by hash; ZEROIZE=1 cells check it against
# the hash build-compare.sh used for their drivers through the ELF check). Writes $S/cells/CELL.log and the post-processed
# files to $S/post/, compares the verdicts with main's record (../sweep-1d8b5c5 for the default-feature cells, carried to
# 481ad85 by ../sweep-7b5485d, ../zeroize-stack-c53ee71 and ../zeroize-verify-mont-481ad85; ../zeroize-stack-c53ee71 for
# the zeroize cells and the whole-function probes), checks the analyzed ELF against the `new` driver that build-compare.sh
# built, and prints the kernel OOM kills of the run window. Containers are named expanda-v2-C-CELL.
set -o pipefail
S=$HOME/rx/scratch/expanda-v2-C
R=checkct/results/expanda-x4-v2
c=$1
mkdir -p "$S/cells" "$S/post" || exit 1
sha256sum -c --strict --quiet "$R/inputs-new.sha256" || { echo "INPUTS MISMATCH: this tree is not the one inputs-new.sha256 lists"; exit 1; }
echo "inputs of new OK ($(wc -l < "$R/inputs-new.sha256") files); src/api_cleared.rs sha256 $(sha256sum < src/api_cleared.rs | cut -d' ' -f1)"
X86=x86_64-unknown-linux-gnu
START=$(date '+%Y-%m-%d %H:%M:%S')
echo "cell $c start $START"
TRACE= EX=census_sign MEM=32g JOBS=4 TO=3600 ONLY= TG=$X86 PR= ZE= A64= cell=$c
ZB=checkct/results/zeroize-stack-c53ee71
BT=checkct/results/sweep-1d8b5c5/$c.verdicts.tsv
case $c in
  rerun-*) spec=${c#rerun-}; IFS=: read -r cell ONLY TO MEM J <<< "$spec"; TO=${TO:-7200} MEM=${MEM:-20g} JOBS=${J:-2} TRACE=1 EX=
           c=rerun-$cell-$(date +%H%M) ;;
esac
case $cell in
  x86_64-default) ;;
  x86_64-nearcore|x86_64-nearcore-novec) PR=${cell#x86_64-} ;;
  x86_64-default-zeroize) ZE=1 EX='census_sign|whole_' BT=$ZB/cells/$cell.verdicts.tsv ;;
  x86_64-nearcore-exact|x86_64-nearcore-exact-novec) PR=${cell#x86_64-}; [ "${c%%-*}" = rerun ] || { MEM=8g JOBS=8 TO=600; } ;;
  x86_64-nearcore-exact-novec-zeroize) PR=nearcore-exact-novec ZE=1 EX='census_sign|whole_' BT=$ZB/cells/$cell.verdicts.tsv
    [ "${c%%-*}" = rerun ] || { MEM=8g JOBS=8 TO=600; } ;;
  thumbv7em) TG=thumbv7em-none-eabihf ;;
  riscv32imac) TG=riscv32imac-unknown-none-elf ;;
  aarch64-noneon) A64=1 EX= TG=aarch64-unknown-linux-gnu ;;
  x86_64-avx2|x86_64-nearcore-avx2) PR=${cell#x86_64-}; EX= ;;
  census-x86_64-default*|census-x86_64-nearcore|census-x86_64-nearcore-internal|census-x86_64-nearcore-prepared|census-x86_64-nearcore-exact)
    which=${cell#census-x86_64-}; kind=; case $which in *-internal) kind=internal which=${which%-internal} ;; *-prepared) kind=prepared which=${which%-prepared} ;; esac
    [ "$which" = default ] || PR=$which
    ONLY="__census_sign_${kind:-(internal|prepared)}_44\$" EX= JOBS=1 TO=3600 MEM=125g TRACE=1 BT=
    [ "$which" = nearcore-exact ] && MEM=12g TRACE= ;;
  whole-default-whole_*|whole-nearcore-exact-novec-whole_*)
    probe=whole_${cell##*-whole_} wp=${cell#whole-}; wp=${wp%-whole_*}; [ "$wp" = default ] || PR=$wp
    ZE=1 ONLY="__$probe\$" EX= JOBS=1 TO=3600 MEM=16g TRACE=1 BT=$ZB/whole/$wp-$probe.verdicts.tsv ;;
  *) echo "unknown cell $cell"; exit 2 ;;
esac
if [ -z "$ONLY" ]; then
  if [ -n "$FULL" ]; then ONLY=.
  else
    set=$(awk -v c="$cell" '$1 == c { $1 = ""; print }' "$R/rerun-sets.txt" | xargs | tr ' ' '|')
    [ -n "$set" ] || { echo "no rerun set for $cell in rerun-sets.txt"; exit 2; }
    if [ -n "$A64" ]; then ONLY="^($set)\$"; else ONLY="__($set)\$"; fi
  fi
fi
NAME=expanda-v2-C-$c
OUT=$S/cells/$c
L=$S/cells/$c.log
echo "settings: ONLY=$ONLY EXCLUDE=$EX TIMEOUT=$TO JOBS=$JOBS CT_MEMORY=$MEM PROFILE=${PR:-default} ZEROIZE=${ZE:-0} TRACE=${TRACE:-0} target=$TG container=$NAME"
if [ -n "$A64" ]; then
  NONEON=1 ONLY="$ONLY" TIMEOUT=$TO JOBS=$JOBS CT_MEMORY=$MEM CT_CPUS=24 NAME=$NAME OUT="$OUT" bash checkct/aarch64.sh > "$L" 2>&1
else
  PROFILE=$PR ZEROIZE=$ZE TRACE=$TRACE ONLY="$ONLY" EXCLUDE="$EX" TARGETS=$TG JOBS=$JOBS TIMEOUT=$TO CT_MEMORY=$MEM CT_CPUS=24 \
    NAME=$NAME OUT="$OUT" bash checkct/run-select.sh > "$L" 2>&1
fi
echo "run exit $?"
END=$(date '+%Y-%m-%d %H:%M:%S')
P=$S/post
awk '/^Summary:/{f=1} f' "$L" > "$P/$c.summary.txt"
awk '/^Summary:/{exit} {print}' "$L" | grep -v '^done \|^ *Compiling\|^ *Downloaded\|^ *Finished' | head -60 > "$P/$c.header.txt"
BIN=$OUT/$TG.driver
case $TG in
  x86_64*) python3 -I checkct/unknowns.py "$BIN" "$L" > "$P/$c.unknowns.txt" 2> "$P/$c.unknowns.err"
           python3 -I checkct/verdicts-tsv.py "$L" "$P/$c.unknowns.txt" > "$P/$c.verdicts.tsv" ;;
  *) python3 -I checkct/verdicts-tsv.py "$L" > "$P/$c.verdicts.tsv" ;;
esac
[ "${c%%-*}" = rerun ] && BT=  # a rerun of a few probes: compare by hand
[ -n "$BT" ] && [ -f "$BT" ] && python3 -I checkct/sweep-compare.py "$BT" "$P/$c.verdicts.tsv" > "$P/$c.compare.txt"
# The `new` driver that build-compare.sh built for this cell, and the ELF this run analyzed.
case $cell in
  x86_64-default|thumbv7em|riscv32imac|census-x86_64-default*) bd=default ;; aarch64-noneon) bd=aarch64-noneon ;;
  census-x86_64-nearcore-exact*) bd=nearcore-exact ;; census-x86_64-nearcore*) bd=nearcore ;;
  whole-default-*) bd=default-zeroize ;; whole-nearcore-exact-novec-*) bd=nearcore-exact-novec-zeroize ;;
  *) bd=${cell#x86_64-} ;;
esac
# fin: the rebuild at the final source (build-compare.sh with NEWT=fin), new: the first build; their code is the same in every
# function (compare/compare-cells-new-fin.txt); the zeroize cells exist only in fin.
DT=fin; [ -f "$S/out/fin/$bd/$TG.driver" ] || DT=new
want=$(sha256sum < "$S/out/$DT/$bd/$TG.driver" | cut -d' ' -f1)
got=$(sha256sum < "$BIN" | cut -d' ' -f1)
elfs=$(grep -o 'sha256: elf [0-9a-f]*' "$P/$c.summary.txt" | sort -u | awk '{print $3}' | tr '\n' ' ')
echo "$DT driver built by build-compare.sh ($bd/$TG): $want"
echo "driver of this run (OUT):                     $got $([ "$want" = "$got" ] && echo '= built' || echo '!= built')"
echo "ELF hashes in the Summary block: ${elfs:-none (aarch64-inner.sh prints none)}"
if [ "$want" != "$got" ]; then
  T=$S/tmpcmp/$c; rm -rf "$T"; mkdir -p "$T/built/$bd" "$T/run/$bd" && cp "$S/out/$DT/$bd/$TG.driver" "$T/built/$bd/" &&
    cp "$BIN" "$T/run/$bd/" && CMP_A=built CMP_B=run \
    LLVM_OBJDUMP=$(ls ~/.rustup/toolchains/nightly-2026-10-23-*/lib/rustlib/*/bin/llvm-objdump | head -1) \
    python3 -I "$R/cmp-cells.py" "$T" "" checkct/compare_code.py |
    awk -v t="$TG" -v d="$bd" '/^== /{f = index($0, "(" t ", build " d ")") > 0} f' | grep -E 'functions|CELL' | sed 's/^/   built vs this run: /'
  rm -rf "$T"
fi
echo "== $c: $(grep -c '^  driver  ' "$P/$c.summary.txt") probes; $(cut -f2 "$P/$c.verdicts.tsv" | sort | uniq -c | tr '\n' ' ')"
grep '^  driver  ' "$P/$c.summary.txt" | awk '$4 != "secure"' | sed 's/^/   not secure: /'
[ -f "$P/$c.compare.txt" ] && { echo "-- against ${BT#checkct/results/}:"; head -40 "$P/$c.compare.txt"; }
journalctl -k --since "$START" --until "$END" -g 'Killed process' --no-pager 2>&1 | sed "s/ $(hostname) / <box> /" > "$P/$c.oom-kills.txt"
echo "== kernel OOM kills $START .. $END: $(grep -c 'Killed process' "$P/$c.oom-kills.txt")"
grep 'Killed process' "$P/$c.oom-kills.txt" | sed 's/^/   /'
echo "CELL END $c $END"
