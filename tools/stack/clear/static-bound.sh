#!/usr/bin/env bash
# Static bound check of the stack-clearing wrappers (`zeroize` feature) (Linux; weekly CI). From the repository root:
#   bash tools/stack/clear/static-bound.sh 2>&1 | tee static.log
# For each profile (release, lto = release with fat LTO and one codegen unit, o1, dev, o0nd = opt-level 0 without debug
# assertions) and target (x86_64-unknown-linux-gnu, aarch64-unknown-none), builds tools/stack's stackbin with
# `--features zeroize` and -Zemit-stack-sizes, walks its call graph from the never-inlined shims
# (ml_dsa_lean::api::shims::*) and the zeroize_stack instances, and runs check-bound.py: each clearing frame is at least N
# bytes, N covers the walked depth plus red zone and header with MARGIN to spare, and the walk is sound. Each cell prints a
# `################ walked <cell> <triple>` section; derive-bounds.py --update reads them. Reports go to tools/stack/out/clear/.
# CELLS="release lto" limits the cells; TARGETS="x86_64" the targets.
set -o pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root/tools/stack"
TC=nightly-2026-10-06
# LLVM tools come from the floating nightly (the pinned toolchain does not ship llvm-tools), as in tools/stack/run.sh.
SYSROOT=$(rustc +nightly --print sysroot)
BIN=$SYSROOT/lib/rustlib/x86_64-unknown-linux-gnu/bin
test -x "$BIN/llvm-objdump" || { echo "llvm-objdump not found in $BIN"; exit 1; }
TGT=$(cargo +$TC metadata --no-deps --format-version 1 | python3 -I -c 'import json, sys; print(json.load(sys.stdin)["target_directory"])')
test -n "$TGT" || { echo "cargo metadata gave no target directory"; exit 1; }
cargo +$TC build -q --release -p walker || exit 1
WALKER=$TGT/release/walker
export WALKER_ROOTS="ml_dsa_lean::api::shims::,zeroize::stack::zeroize_stack"
OUT=out/clear; mkdir -p $OUT
echo "toolchain: $(rustc +$TC -V)"
fail=0
for cell in ${CELLS:-release lto o1 dev o0nd}; do
  case $cell in
    release|lto) pflag=--release; dir=release ;;
    dev) pflag=; dir=debug ;;
    *) pflag="--profile $cell"; dir=$cell ;;
  esac
  if [ $cell = lto ]; then export CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
  else unset CARGO_PROFILE_RELEASE_LTO CARGO_PROFILE_RELEASE_CODEGEN_UNITS; fi
  for t in ${TARGETS:-x86_64 aarch64}; do
    case $t in
      x86_64) triple=x86_64-unknown-linux-gnu; arch=x86; extra="-Clinker=rust-lld -Clinker-flavor=ld.lld -Crelocation-model=static -Zplt=yes"; rz=128 ;;
      aarch64) triple=aarch64-unknown-none; arch=aarch64; extra=""; rz=0 ;;
    esac
    echo "################ walked $cell $triple"
    RUSTFLAGS="-Zemit-stack-sizes -Csymbol-mangling-version=v0 $extra" cargo +$TC build -q $pflag -p stackbin --bin stackbin \
      --features zeroize --target "$triple" -Zbuild-std=core,compiler_builtins -Zbuild-std-features=compiler-builtins-mem \
      || { echo "BUILD FAIL $cell $triple"; fail=1; continue; }
    exe=$TGT/$triple/$dir/stackbin
    o=$OUT/$cell-$t
    "$BIN/llvm-readobj" --stack-sizes "$exe" > $o.sizes.txt
    "$BIN/llvm-objdump" -d --no-show-raw-insn "$exe" > $o.dis.txt
    $WALKER elf --arch $arch --sizes $o.sizes.txt --dis $o.dis.txt > $o.report.md || { echo "WALK FAIL $cell $triple"; fail=1; continue; }
    grep -E "^(Reachable|Call-graph)" $o.report.md
    python3 -I "$root/tools/stack/clear/check-bound.py" --report $o.report.md --red-zone $rz --label "walked $cell $triple" || fail=1
    if [ $cell = release ] && [ $t = x86_64 ]; then
      # The result of sk_is_well_formed_44 (a bool) across the clearing call: the code between the shim call and the
      # zeroize_stack call, then up to the return, of its exported caller.
      echo "--- stk_sk_is_well_formed_44 ($cell $triple)"
      awk '/<stk_sk_is_well_formed_44>:/{p=1} p&&/^$/{exit} p' $o.dis.txt
    fi
  done
done
unset CARGO_PROFILE_RELEASE_LTO CARGO_PROFILE_RELEASE_CODEGEN_UNITS
[ $fail = 0 ] && echo "STATIC BOUND OK" || { echo "STATIC BOUND FAIL"; exit 1; }
