#!/usr/bin/env bash
# The job that produced this directory (run on the Linux build box from the repository root of the 481ad85 tree plus this
# directory; a copy of ../verify-mont-fa5df5c/job.sh with the trees changed):
#   bash checkct/results/zeroize-verify-mont-481ad85/job.sh
# 1. Copies the tree to $S/new and makes $S/old from it with to-c53ee71.patch, which turns src/verify.rs and
#    src/verify_arith.rs back into c53ee71's (the branch before the merge of origin/main's fa5df5c); no other build input
#    differs. Checks both src/ trees against their records with scripts/check-ct-sweep-claim.py: old against
#    ../zeroize-stack-c53ee71/src-code.json, new against src-code.json here.
# 2. Builds the driver of every cell of the 1d8b5c5 sweep on both trees, as ../sweep-7b5485d/job.sh did (run-select.sh with
#    each PROFILE, ZEROIZE=1 for the zeroize cells, aarch64.sh with NONEON=1, one probe for 60 s so that OUT= gets the
#    drivers), and compares them per cell with cmp-cells.py. No BINSEC verdict is computed.
set -o pipefail
S=$HOME/rx/scratch/zstack-ctm
R=checkct/results/zeroize-verify-mont-481ad85
REPO=$PWD
START=$(date '+%Y-%m-%d %H:%M:%S')
echo "job start $START"
rm -rf "$S/new" "$S/old" "$S/out" "$S/logs" "$S/post"
mkdir -p "$S/new" "$S/old" "$S/out" "$S/logs" "$S/post" || exit 1
cp -r src checkct Cargo.toml Cargo.lock "$S/new/" && rm -rf "$S/new/checkct/target" "$S/new/checkct/results" || exit 1
cp -r "$S/new/." "$S/old/" || exit 1
(cd "$S/old" && patch -p1 --no-backup-if-mismatch < "$REPO/$R/to-c53ee71.patch") || { echo "PATCH FAILED"; exit 1; }
python3 -I scripts/check-ct-sweep-claim.py --check --record-file checkct/results/zeroize-stack-c53ee71/src-code.json --src "$S/old/src" \
  | tail -1 | sed 's/^/old: /'
python3 -I scripts/check-ct-sweep-claim.py --check --record-file "$R/src-code.json" --src "$S/new/src" | tail -1 | sed 's/^/new: /'
echo "build inputs that differ between the trees (expect src/verify.rs and src/verify_arith.rs only):"
diff -rq "$S/old" "$S/new" | sed 's/^/  /'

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
    (cd "$S/$tree" && NONEON=1 ONLY='^ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=12 NAME=ct-zs-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/aarch64.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  else
    (cd "$S/$tree" && env "${env[@]}" ONLY='__ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=12 NAME=ct-zs-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/run-select.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  fi
  echo "build $tree $d exit $? :: $(grep -hE '^  driver|^\[build\]|status|build failed|TOOLCHAIN' "$S/logs/build-$tree-$d.log" | head -3 | tr '\n' ' ')"
}
export -f build
export S ALL X86
for tree in old new; do for d in default nearcore nearcore-novec nearcore-exact nearcore-exact-novec avx2 nearcore-avx2 aarch64-noneon \
  default-zeroize nearcore-exact-novec-zeroize; do echo "$tree $d"; done; done | xargs -P 4 -L1 bash -c 'build $0 $1'
echo "== build headers (toolchain lines)"
for f in "$S"/logs/build-*.log; do echo "-- $(basename "$f")"; grep -E '^toolchain|^  rustc |^  LLVM|^x86_64 rustflags|^driver \.comment|^zeroize|^driver package|Finished|build failed' "$f"; done \
  | tee "$S/post/builds.txt"
(cd "$S/out" && find old new -name '*.driver' | sort | xargs sha256sum) | tee "$S/post/rebuilt-driver-sha256.txt"
LLVM_OBJDUMP=$(ls ~/.rustup/toolchains/nightly-2026-10-23-*/lib/rustlib/*/bin/llvm-objdump | head -1) \
  python3 -I "$REPO/$R/cmp-cells.py" "$S/out" "$REPO/checkct/compare_code.py" | tee "$S/post/compare-cells.txt"
journalctl -k --since "$START" -g 'Killed process' --no-pager 2>&1 | sed -E 's/^(\S+ +\S+ +\S+) +\S+ /\1 HOST /' > "$S/post/oom-kills.txt"
echo "== kernel OOM kills since $START: $(grep -c 'Killed process' "$S/post/oom-kills.txt")"
echo "JOB END $(date '+%Y-%m-%d %H:%M:%S')"
