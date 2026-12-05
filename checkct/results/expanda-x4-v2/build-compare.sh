#!/usr/bin/env bash
# Step 1 of checkct/results/expanda-x4-v2 (run on the Linux build box from the repository root of the tree under test):
#   CELLDIRS='default nearcore ...' bash checkct/results/expanda-x4-v2/build-compare.sh
# A copy of ../zeroize-verify-mont-481ad85/job.sh and of the earlier branch's expanda-x4/build-compare.sh, with three trees:
#   new   this tree (main's b3a6444 plus the 4-way ExpandA and small_reduce_barrier)
#   main  this tree with to-main.patch reversed (patch -R): src/ of b3a6444, whose code is 481ad85's (the src/ of main's
#         constant-time record, ../zeroize-verify-mont-481ad85/); checked with scripts/check-ct-sweep-claim.py against that
#         record's src-code.json
#   nob   this tree with no-barrier.patch reversed: the 4-way ExpandA without small_reduce_barrier
# The harness (checkct/), Cargo.toml and Cargo.lock are this tree's in all three (`diff -rq` prints what differs).
# Builds the driver of each cell in CELLDIRS (default: the ten default-feature cells of the 1d8b5c5 sweep; the two ZEROIZE=1
# cells are default-zeroize and nearcore-exact-novec-zeroize) on each tree in TREES (default: main new nob), as the sweep built
# them (run-select.sh with each PROFILE, ZEROIZE=1 for the zeroize cells, aarch64.sh with NONEON=1; one probe for 60 s so that
# OUT= gets the drivers). Then compares main against new and new against nob per cell (cmp-cells.py; the main drivers also
# against the hashes ../zeroize-verify-mont-481ad85/rebuilt-driver-sha256.txt records for 481ad85), and lists, for each probe,
# whether any function it reaches differs between main and new (probe-reach.py). No BINSEC verdict is computed.
set -o pipefail
S=$HOME/rx/scratch/expanda-v2-C
R=checkct/results/expanda-x4-v2
REPO=$PWD
CELLDIRS=${CELLDIRS:-default nearcore nearcore-novec nearcore-exact nearcore-exact-novec avx2 nearcore-avx2 aarch64-noneon}
TREES=${TREES:-main new nob}
START=$(date '+%Y-%m-%d %H:%M:%S')
echo "job start $START; cells: $CELLDIRS; trees: $TREES"
for tree in $TREES; do rm -rf "$S/$tree"; for d in $CELLDIRS; do rm -rf "$S/out/$tree/$d"; done; done
mkdir -p "$S/logs" "$S/post" "$S/out" || exit 1
for tree in $TREES; do
  mkdir -p "$S/$tree" && cp -r src checkct Cargo.toml Cargo.lock "$S/$tree/" && rm -rf "$S/$tree/checkct/target" "$S/$tree/checkct/results" || exit 1
  case $tree in
    main) (cd "$S/main" && patch -R -p1 --no-backup-if-mismatch < "$REPO/$R/to-main.patch") || { echo "PATCH FAILED main"; exit 1; } ;;
    nob) (cd "$S/nob" && patch -R -p1 --no-backup-if-mismatch < "$REPO/$R/no-barrier.patch") || { echo "PATCH FAILED nob"; exit 1; } ;;
  esac
  [ -f "$REPO/$R/to-main-table.patch" ] && [ $tree = main ] && { (cd "$S/main" && patch -R -p1 --no-backup-if-mismatch < "$REPO/$R/to-main-table.patch") || { echo "PATCH FAILED main table"; exit 1; }; }
  echo "src sha256 of $tree:"; (cd "$S/$tree" && sha256sum src/*.rs | sed 's/^/  /')
done
# The build inputs of this tree (40 files: src/ without src/api_cleared.rs, the manifests and lock files, the driver, the
# macros, the checkct config, run-select.sh, the AArch64 scripts, compare_code.py, rust-toolchain.toml, the Dockerfile).
# src/api_cleared.rs (the stack-clearing table, compiled only with ZEROIZE=1) is reported by its hash above.
sha256sum -c --strict --quiet "$R/inputs-new.sha256" || { echo "INPUTS MISMATCH: this tree is not the one inputs-new.sha256 lists"; exit 1; }
echo "inputs of new OK ($(wc -l < "$R/inputs-new.sha256") files)"
if [ -d "$S/main" ]; then
  c=$(python3 -I scripts/check-ct-sweep-claim.py --check --record-file checkct/results/zeroize-verify-mont-481ad85/src-code.json --src "$S/main/src" | tail -1)
  echo "main against the 481ad85 record: $c"
  case $c in *"CT SWEEP CLAIM OK"*) ;; *) echo "FATAL: the main tree is not the code of the 481ad85 record"; exit 1 ;; esac
fi
for p in "main new" "new nob"; do set -- $p; [ -d "$S/$1" ] && [ -d "$S/$2" ] && { echo "build inputs that differ, $1 vs $2:"; diff -rq "$S/$1" "$S/$2" | sed "s#$S#\$S#g; s/^/  /"; }; done

X86=x86_64-unknown-linux-gnu
ALL="riscv32imac-unknown-none-elf thumbv7em-none-eabihf $X86"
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
    (cd "$S/$tree" && NONEON=1 ONLY='^ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=12 NAME=expanda-v2-C-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/aarch64.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  else
    (cd "$S/$tree" && env "${env[@]}" ONLY='__ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=12 NAME=expanda-v2-C-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/run-select.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  fi
  echo "build $tree $d exit $? :: $(grep -hE '^  driver|^\[build\]|status|build failed|TOOLCHAIN' "$S/logs/build-$tree-$d.log" | head -3 | tr '\n' ' ')"
}
export -f build
export S ALL X86
for tree in $TREES; do for d in $CELLDIRS; do echo "$tree $d"; done; done | xargs -P "${PAR:-2}" -L1 bash -c 'build $0 $1'
echo "== build headers (toolchain lines)"
for tree in $TREES; do for d in $CELLDIRS; do f=$S/logs/build-$tree-$d.log; echo "-- $(basename "$f")"
  grep -E '^toolchain|^  rustc |^  LLVM|^x86_64 rustflags|^driver \.comment|^zeroize|^driver package|Finished|build failed' "$f"; done; done \
  | tee "$S/post/builds${SUF:-}.txt"
(cd "$S/out" && find . -name '*.driver' | sed 's#^\./##' | sort | xargs sha256sum) | tee "$S/post/rebuilt-driver-sha256${SUF:-}.txt"
OD=$(ls ~/.rustup/toolchains/nightly-2026-10-23-*/lib/rustlib/*/bin/llvm-objdump | head -1)
# N: the name of this tree's copy (NEWT; `fin` for the rebuild at the final source, whose drivers are compared with the
# earlier `new` ones as well). Output files get the suffix SUF.
N=${NEWT:-new} SUF=${SUF:-}
CMP_A=main CMP_B=$N LLVM_OBJDUMP=$OD python3 -I "$REPO/$R/cmp-cells.py" "$S/out" \
  "$REPO/checkct/results/zeroize-verify-mont-481ad85/rebuilt-driver-sha256.txt" "$REPO/checkct/compare_code.py" | tee "$S/post/compare-cells$SUF.txt"
LLVM_OBJDUMP=$OD python3 -I "$REPO/$R/probe-reach.py" "$S/out" main $N $CELLDIRS | tee "$S/post/probe-reach$SUF.txt" | grep -E '^==|^CELL|REACH'
if [ -d "$S/out/nob" ] && [ -d "$S/nob" ]; then
  CMP_A=$N CMP_B=nob LLVM_OBJDUMP=$OD python3 -I "$REPO/$R/cmp-cells.py" "$S/out" "" "$REPO/checkct/compare_code.py" \
    | tee "$S/post/compare-cells-nob$SUF.txt"
  LLVM_OBJDUMP=$OD python3 -I "$REPO/$R/probe-reach.py" "$S/out" $N nob $CELLDIRS > "$S/post/probe-reach-nob$SUF.txt"; grep -E '^CELL|REACH' "$S/post/probe-reach-nob$SUF.txt"
fi
if [ "$N" != new ] && [ -d "$S/out/new" ]; then
  echo "== the drivers of $N against the earlier new ones (the drivers the BINSEC cells analyzed)"
  CMP_A=new CMP_B=$N LLVM_OBJDUMP=$OD python3 -I "$REPO/$R/cmp-cells.py" "$S/out" "" "$REPO/checkct/compare_code.py" \
    | tee "$S/post/compare-cells-new-$N.txt" | grep -E '^==|CELL|functions'
fi
# Self-test of probe-reach.py on the earlier branch's drivers (d6e352d against fa95c8f), if they are still on the box: its
# README gives the answer for the LTO cells (the prepare_sk family CHANGED, response_* and hint_step_* SAME).
E1=$HOME/rx/scratch/expanda-1/out
[ -d "$E1/base" ] && [ -d "$E1/x4" ] && LLVM_OBJDUMP=$OD python3 -I "$REPO/$R/probe-reach.py" "$E1" base x4 nearcore nearcore-exact-novec \
  > "$S/post/probe-reach-selftest-fa95c8f.txt"; grep -E '^CELL|REACH' "$S/post/probe-reach-selftest-fa95c8f.txt"
journalctl -k --since "$START" -g 'Killed process' --no-pager 2>&1 | sed "s/ $(hostname) / <box> /" > "$S/post/build-oom-kills.txt"
echo "== kernel OOM kills since $START: $(grep -c 'Killed process' "$S/post/build-oom-kills.txt")"
echo "JOB END $(date '+%Y-%m-%d %H:%M:%S')"
