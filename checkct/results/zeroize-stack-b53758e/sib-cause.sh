#!/usr/bin/env bash
# Why the nearcore-exact-novec zeroize driver's sample_in_ball has no store wiping its sign bits `s` (Linux build box,
# repository root): bash checkct/results/zeroize-stack-b53758e/sib-cause.sh > sib-cause.log
# 1. In one container set up as checkct/run-select.sh sets up PROFILE=nearcore-exact-novec ZEROIZE=1 (rustc 1.95.0, nearcore's
#    profile and target features, overflow checks for the driver package, the vectorizers off, the zeroize feature):
#    a. `cargo build --release -p driver` for x86_64, compared with the job's ELF (600940e1...);
#    b. the same with `-C save-temps` on the driver crate, and the LLVM IR of sample_in_ball (and of any wipe_bytes) in each
#       saved bitcode file: before optimization, after the per-crate pipeline, after fat LTO;
#    c. the same with `-C llvm-args=-print-changed -C llvm-args=-filter-print-funcs=<sample_in_ball>`: the IR of the function
#       after every pass that changed it, reduced to the number of volatile stores and of `s`-related lines per dump.
# 2. Builds the nearcore-exact (vectorizers on) and default zeroize drivers through run-select.sh and lists the zero stores
#    and frame-address loads of their sample_in_ball.
set -o pipefail
S=$HOME/rx/scratch/zstack5/cause
R=checkct/results/zeroize-stack-b53758e
X86=x86_64-unknown-linux-gnu
echo "sib-cause start $(date '+%Y-%m-%d %H:%M:%S')"
sha256sum -c --strict --quiet "$R/src-b53758e.sha256" || { echo "SRC != b53758e"; exit 1; }
echo "src/, Cargo.toml, Cargo.lock = b53758e"
rm -rf "$S" && mkdir -p "$S/out" && chmod 777 "$S/out" || exit 1
RF="-C linker=rust-lld -C linker-flavor=ld.lld -C relocation-model=static -C target-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -C force-unwind-tables=y -C llvm-args=-vectorize-loops=false -C llvm-args=-vectorize-slp=false"
docker run --rm --name zstack-5-cause --memory 24g --memory-swap 24g --cpus 8 -v "$PWD":/src:ro -v "$S/out":/out \
  -e CARGO_PROFILE_RELEASE_OPT_LEVEL=3 -e CARGO_PROFILE_RELEASE_LTO=fat -e CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 \
  -e CARGO_PROFILE_RELEASE_PANIC=abort -e CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=false -e RUSTC_BOOTSTRAP=1 \
  -e CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="$RF" ct-binsec bash -c '
  set -o pipefail
  X86=x86_64-unknown-linux-gnu
  mkdir /home/opam/w && cp -r /src/src /src/checkct /src/Cargo.toml /home/opam/w/ && rm -rf /home/opam/w/checkct/target &&
  cd /home/opam/w && eval $(opam env) &&
  printf "[toolchain]\nchannel = \"1.95.0\"\nprofile = \"minimal\"\ncomponents = [\"rust-src\"]\n" > checkct/rust-toolchain.toml &&
  printf "\n[profile.release.package.driver]\noverflow-checks = true\n" >> checkct/.cargo/config.toml &&
  zv=$(grep -A1 "^name = \"zeroize\"\$" /src/Cargo.lock | sed -n "s/^version = \"\\(.*\\)\"\$/\\1/p" | head -1) &&
  sed -i "s/^\\[dependencies\\]\$/[dependencies]\nzeroize = { version = \"=$zv\", default-features = false, optional = true }/; s/^experiments = \\[\\]\$/experiments = []\nzeroize = [\"dep:zeroize\"]\ndefault = [\"zeroize\"]/" checkct/driver/Cargo.toml &&
  grep -q "^default = \\[\"zeroize\"\\]\$" checkct/driver/Cargo.toml || { echo "no zeroize feature"; exit 1; }
  cd checkct && rustc -V && echo "zeroize =$zv"
  echo "-- cargo-checkct build command (its src/run.rs):"
  grep -nE "\"build\"|\"--release\"|\"--target\"|\"-p\"|\"--features\"|Command::new" /home/opam/cargo-checkct/src/*.rs | head -12
  SYS=$(rustc --print sysroot); TB=$SYS/lib/rustlib/$X86/bin
  [ -x "$TB/llvm-dis" ] || rustup component add llvm-tools --toolchain 1.95.0 > /dev/null 2>&1
  [ -x "$TB/llvm-dis" ] && echo "llvm-dis: $($TB/llvm-dis --version | grep -i version | head -1)" || { echo "NO llvm-dis"; ls $TB; }
  # driver::sampling::sample_in_ball (v0 mangling: ...6driver8sampling14sample_in_ball), not the probes sample_in_ball_*.
  fn_ll() { awk "/^define .*6driver8sampling14sample_in_ball\\(/ { f=1 } f { print } f && /^}/ { exit }" "$1"; }
  echo "== 1a. plain build"
  cargo build --release -p driver --target $X86 2>&1 | grep -E "^(error|warning: unused)" | head
  echo "ELF $(sha256sum < target/$X86/release/driver | cut -d" " -f1) (job: 600940e121a613bf0e6aa7a248d63802cad636952ead58f6ea3b97013642d7fe)"
  objdump -d --no-show-raw-insn target/$X86/release/driver | grep -cE "movb +\\\$0x0,0x[89a-f]\\(%rsp\\)" | sed "s/^/   movb \$0x0 to 0x8..0xf(%rsp) in the whole ELF: /"
  nm -C target/$X86/release/driver | grep -E "wipe_bytes|sample_in_ball" | sed "s/^/   nm: /"
  echo "== 1b. -C save-temps"
  rm -rf target/$X86/release/deps/driver-*
  cargo rustc --release -p driver --target $X86 -- -C save-temps 2>&1 | grep -E "^error" | head
  echo "ELF with save-temps $(sha256sum < target/$X86/release/driver | cut -d" " -f1)"
  mkdir -p /out/ir && cd target/$X86/release/deps
  ls -la driver-* | awk "{print \"   \" \$5, \$9}"
  for b in driver-*.bc; do
    "$TB/llvm-dis" "$b" -o "/out/ir/$b.ll" || continue
    L=/out/ir/$b.ll
    echo "-- $b ($(wc -l < $L) lines of IR)"
    echo "   functions named *wipe_bytes*: $(grep -cE "^define .*wipe_bytes" $L) defined, $(grep -cE "call .*wipe_bytes" $L) calls"
    grep -E "^define .*(wipe_bytes|8sampling14sample_in_ball\\()" $L | sed -E "s/\\(.*//; s/^/   /"
    fn_ll "$L" > "/out/ir/$b.sample_in_ball.ll"
    F=/out/ir/$b.sample_in_ball.ll
    echo "   sampling::sample_in_ball: $(wc -l < $F) lines, $(grep -c "store volatile" $F) store volatile ($(grep -c "store volatile i8" $F) i8, $(grep -c "store volatile i64" $F) i64), $(grep -c "call .*wipe_bytes" $F) calls of wipe_bytes, $(grep -cE "alloca" $F) allocas"
    grep -E "alloca|store volatile i8|store i64 0|call |invoke |fence|asm |^[0-9a-z_.]+:|ret " $F | grep -vE "llvm.dbg|#dbg" | head -90 | sed -E "s/, !dbg ![0-9]+//; s/ #[0-9]+\$//; s/^/      /"
  done
  cd /home/opam/w/checkct
  MANG=$(grep -hoE "^define [^@]*@[^(]*6driver8sampling14sample_in_ball\\(" /out/ir/*no-opt*.ll | head -1 | sed -E "s/.*@//; s/\\(\$//")
  [ -n "$MANG" ] || { echo "no sample_in_ball in the no-opt IR"; exit 1; }
  echo "== 1c. -print-changed, function $MANG"
  rm -rf target/$X86/release/deps/driver-*
  mkdir -p /out/pc
  cargo rustc --release -p driver --target $X86 -- -C llvm-args=-print-changed -C llvm-args=-filter-print-funcs=$MANG > /out/print-changed.txt 2>&1
  echo "   $(wc -l < /out/print-changed.txt) lines; ELF $(sha256sum < target/$X86/release/driver | cut -d" " -f1)"
  # The dumps of sample_in_ball itself (headers that name it; module-level dumps skipped): one line per dump whose
  # volatile-store count differs from the previous one (plus the first and the last), and the full IR of the function
  # before and after the first dump at which the `store volatile i8` count falls (diff).
  awk -v fn="$MANG" -v dir=/out/pc "
    function flush() { if (hdr == \"\") return; n++; f = sprintf(\"%s/%04d.ll\", dir, n); printf \"%s\", body > f; close(f)
      key = vi8 \" \" v; if (n == 1 || key != prev) printf \"   dump %4d: %3d store volatile i8, %3d store volatile  <- %s\\n\", n, vi8, v, hdr
      if (n > 1 && vi8 < pvi8 && !drop) { drop = n; print n > (dir \"/drop\") }
      prev = key; pvi8 = vi8; last = sprintf(\"   dump %4d: %3d store volatile i8, %3d store volatile  <- %s (last)\", n, vi8, v, hdr) }
    /IR Dump/ { flush(); hdr = \"\"; body = \"\"; if (index(\$0, fn) && \$0 !~ /omitted|filtered out|ignored|invalidated|no change/) { hdr = \$0; vi8 = 0; v = 0 }; next }
    hdr != \"\" { body = body \$0 \"\\n\" }
    hdr != \"\" && /store volatile i8/ { vi8++ } hdr != \"\" && /store volatile/ { v++ }
    END { flush(); print last }
  " /out/print-changed.txt | sed -E "s/ on [(]?_R[^ ]*//; s/ \\*\\*\\*//g; s/<- \\*\\*\\* /<- /" | head -150
  if [ -f /out/pc/drop ]; then d=$(cat /out/pc/drop); pd=$(printf "%04d" $((d - 1))); dd=$(printf "%04d" $d)
    echo "   -- diff of the function IR, dump $((d - 1)) -> dump $d (the first fall of the store volatile i8 count):"
    diff -u /out/pc/$pd.ll /out/pc/$dd.ll | sed -E "s/, !dbg ![0-9]+//; s/^/   /" | head -160
  else echo "   the store volatile i8 count never falls between dumps of the function"; fi
  echo "   distinct dump headers: $(grep -c "IR Dump" /out/print-changed.txt)"
  chmod -R a+rwX /out/* 2>/dev/null
  exit 0'
echo "docker exit $?"
for p in nearcore-exact ""; do
  l=${p:-default}
  PROFILE=$p ZEROIZE=1 ONLY='__shake_wipe$' TARGETS=$X86 JOBS=1 TIMEOUT=60 CT_MEMORY=16g CT_CPUS=8 NAME=zstack-5-cause-$l \
    OUT="$S/out-$l" bash checkct/run-select.sh > "$S/$l.log" 2>&1
  B=$S/out-$l/$X86.driver
  echo "== 2. $l zeroize: run-select exit $?, $(grep -E '^driver \.comment' "$S/$l.log" | cut -c1-80), ELF $(sha256sum < "$B" | cut -d' ' -f1)"
  objdump -d -C --no-show-raw-insn "$B" |
    awk -v fn="<driver::sampling::sample_in_ball>:" 'index($0, fn) && /^[0-9a-f]+ </ { f=1 } f && /^$/ { exit } f' > "$S/sib-$l.txt"
  echo "   $(grep -cE '^ +[0-9a-f]+:' "$S/sib-$l.txt") instructions; frame addresses in registers and zero stores:"
  grep -E 'lea +-?(0x[0-9a-f]+)?\(%rsp\),|mov[bwlq] +\$0x0,|v?movaps.*\(%rsp\)|vmovups.*\(%rsp\)|ret' "$S/sib-$l.txt" | sed 's/^/   /'
done 2>&1 | sed "s|$HOME|~|g"
echo "== containers named zstack-5 still present: $(docker ps -a --filter name=zstack-5 --format '{{.Names}}' | tr '\n' ' ')"
echo "SIB-CAUSE END $(date '+%Y-%m-%d %H:%M:%S')"
