#!/usr/bin/env bash
# The job that produced this directory (run on the Linux build box from the repository root of the 7b5485d tree):
#   bash checkct/results/sweep-7b5485d/job.sh
# 1. Copies the tree to $S/new and makes $S/old from it with to-1d8b5c5.patch (src/, Cargo.toml, Cargo.lock: the only build
#    inputs that differ, see inputs-*.sha256, which both copies are checked against).
# 2. Starts the two ZEROIZE=1 cells of the 1d8b5c5 sweep on the 7b5485d tree, with that sweep's settings.
# 3. Builds the driver of every cell of the 1d8b5c5 sweep on both trees, as that sweep built them (run-select.sh with each
#    PROFILE, ZEROIZE=1 for the zeroize cells, aarch64.sh with NONEON=1), running one probe for 60 s only so that OUT= gets
#    the drivers; then compares them per cell with cmp-cells.py.
# 4. Waits for the zeroize cells and post-processes them as checkct/sweep-post.sh does.
set -o pipefail
S=$HOME/rx/scratch/ct
R=checkct/results/sweep-7b5485d
REPO=$PWD
START=$(date '+%Y-%m-%d %H:%M:%S')
echo "job start $START"
rm -rf "$S/new" "$S/old" "$S/out" "$S/logs" "$S/post"
mkdir -p "$S/new" "$S/old" "$S/out" "$S/logs" "$S/post" || exit 1
cp -r src checkct Cargo.toml Cargo.lock "$S/new/" && rm -rf "$S/new/checkct/target" "$S/new/checkct/results" || exit 1
cp -r "$S/new/." "$S/old/" || exit 1
(cd "$S/old" && patch -p1 --no-backup-if-mismatch < "$REPO/$R/to-1d8b5c5.patch") || { echo "PATCH FAILED"; exit 1; }
for v in new:7b5485d old:1d8b5c5; do
  (cd "$S/${v%%:*}" && sha256sum -c --strict --quiet "$REPO/$R/inputs-${v#*:}.sha256") || { echo "INPUTS MISMATCH ${v#*:}"; exit 1; }
  echo "inputs of ${v#*:} OK ($(wc -l < "$REPO/$R/inputs-${v#*:}.sha256") files)"
done

X86=x86_64-unknown-linux-gnu
ALL="riscv32imac-unknown-none-elf thumbv7em-none-eabihf $X86"
# 2. The zeroize cells (7b5485d), in the background.
zcell() { # CELL MEM JOBS TIMEOUT PROFILE
  (cd "$S/new" && PROFILE=$5 ZEROIZE=1 ONLY=. EXCLUDE=census_sign TARGETS=$X86 JOBS=$3 TIMEOUT=$4 CT_MEMORY=$2 CT_CPUS=24 \
    NAME=ct-f-$1 OUT="$S/out/run/$1" bash checkct/run-select.sh) 2>&1 | tee "$S/logs/$1.log" | grep --line-buffered -E '^(done|selected|zeroize|toolchain|x86_64 rustflags|driver )' | sed -u "s/^/[$1] /"
}
zcell x86_64-default-zeroize 32g 4 3600 "" &
ZA=$!
zcell x86_64-nearcore-exact-novec-zeroize 8g 8 600 nearcore-exact-novec &
ZB=$!

# 3. Driver builds, three at a time.
build() { # TREE DIR
  tree=$1 d=$2 env=()
  case $d in
    default) env=(TARGETS="$ALL") ;;
    default-zeroize) env=(TARGETS=$X86 ZEROIZE=1) ;;
    nearcore-exact-novec-zeroize) env=(TARGETS=$X86 PROFILE=nearcore-exact-novec ZEROIZE=1) ;;
    aarch64-noneon) ;;
    *) env=(TARGETS=$X86 PROFILE=$d) ;;
  esac
  if [ "$d" = aarch64-noneon ]; then
    (cd "$S/$tree" && NONEON=1 ONLY='^ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=12 NAME=ct-f-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/aarch64.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  else
    (cd "$S/$tree" && env "${env[@]}" ONLY='__ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=12 NAME=ct-f-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/run-select.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  fi
  echo "build $tree $d exit $? :: $(grep -hE '^  driver|^\[build\]|status|build failed|TOOLCHAIN' "$S/logs/build-$tree-$d.log" | head -3 | tr '\n' ' ')"
}
export -f build
export S ALL X86
for tree in old new; do for d in default nearcore nearcore-novec nearcore-exact nearcore-exact-novec avx2 nearcore-avx2 aarch64-noneon \
  default-zeroize nearcore-exact-novec-zeroize; do echo "$tree $d"; done; done | xargs -P 3 -L1 bash -c 'build $0 $1'
echo "== build headers (toolchain lines)"
for f in "$S"/logs/build-*.log; do echo "-- $(basename "$f")"; grep -E '^toolchain|^  rustc |^  LLVM|^x86_64 rustflags|^driver \.comment|^zeroize|^driver package|Finished|build failed' "$f"; done
(cd "$S/out" && find old new -name '*.driver' | sort | xargs sha256sum) > "$S/post/rebuilt-driver-sha256.txt"
LLVM_OBJDUMP=$(ls ~/.rustup/toolchains/nightly-2026-10-23-*/lib/rustlib/*/bin/llvm-objdump | head -1) \
  python3 -I "$REPO/$R/cmp-cells.py" "$S/out" "$REPO/checkct/results/sweep-1d8b5c5/driver-sha256.txt" "$REPO/checkct/compare_code.py" \
  | tee "$S/post/compare-cells.txt"

# 4. The zeroize cells.
wait $ZA $ZB
for c in x86_64-default-zeroize x86_64-nearcore-exact-novec-zeroize; do
  L=$S/logs/$c.log P=$S/post
  awk '/^Summary:/{f=1} f' "$L" > "$P/$c.summary.txt"
  awk '/^Summary:/{exit} {print}' "$L" | grep -v '^done \|^ *Compiling\|^ *Downloaded\|^ *Finished' | head -60 > "$P/$c.header.txt"
  BIN=$S/out/run/$c/$X86.driver
  python3 -I checkct/unknowns.py "$BIN" "$L" > "$P/$c.unknowns.txt" 2> "$P/$c.unknowns.err"
  python3 -I checkct/verdicts-tsv.py "$L" "$P/$c.unknowns.txt" > "$P/$c.verdicts.tsv"
  python3 -I checkct/sweep-compare.py "checkct/results/sweep-1d8b5c5/$c.verdicts.tsv" "$P/$c.verdicts.tsv" > "$P/$c.compare-1d8b5c5.txt"
  echo "== $c: $(grep -c '^  driver  ' "$P/$c.summary.txt") probes; $(cut -f2 "$P/$c.verdicts.tsv" | sort | uniq -c | tr '\n' ' ')"
  echo "   analyzed ELF $(sha256sum < "$BIN" | cut -d' ' -f1); separately built $(sha256sum < "$S/out/new/${c#x86_64-}/$X86.driver" | cut -d' ' -f1)"
  tail -3 "$P/$c.compare-1d8b5c5.txt" | sed 's/^/   /'
done
(cd "$S/out" && find run -name '*.driver' | sort | xargs sha256sum) > "$S/post/driver-sha256.txt"
journalctl -k --since "$START" -g 'Killed process' --no-pager > "$S/post/oom-kills.txt" 2>&1
echo "== kernel OOM kills since $START: $(grep -c 'Killed process' "$S/post/oom-kills.txt")"
echo "JOB END $(date '+%Y-%m-%d %H:%M:%S')"
