#!/usr/bin/env bash
# Trial of the proposed fix (Linux build box, repository root): bash checkct/results/zeroize-stack-b53758e/sib-cause-fix.sh
# In the container's copy only (src/ of the repository is not changed), wipe_bytes gets `zeroize::optimization_barrier(x)`
# between its assignment of zeros and zeroize's volatile writes (fix.patch below). The nearcore-exact and
# nearcore-exact-novec zeroize drivers (rustc 1.95.0) are built without and with it; the script lists the functions whose
# number of immediate-zero stores differs between the two builds and the zero stores of the patched sample_in_ball.
set -o pipefail
S=$HOME/rx/scratch/zstack5/fix
R=checkct/results/zeroize-stack-b53758e
X86=x86_64-unknown-linux-gnu
sha256sum -c --strict --quiet "$R/src-b53758e.sha256" || { echo "SRC != b53758e"; exit 1; }
rm -rf "$S" && mkdir -p "$S" && chmod 777 "$S" || exit 1
cat > "$S/fix.patch" <<'EOF'
--- a/src/wipe.rs
+++ b/src/wipe.rs
@@ -10,7 +10,10 @@
 pub(crate) fn wipe_bytes<const N: usize>(x: &mut [u8; N]) {
     *x = [0u8; N];
     #[cfg(not(miri))]
-    zeroize::Zeroize::zeroize(x);
+    {
+        zeroize::optimization_barrier(x);
+        zeroize::Zeroize::zeroize(x);
+    }
 }

 /// Writes zeros over every coefficient of the polynomial `x`.
EOF
echo "== fix.patch"; cat "$S/fix.patch"
mkdir -p "$S/fixed" && cp -r src "$S/fixed/" && (cd "$S/fixed" && patch -p1 < ../fix.patch) || { echo "PATCH FAILED"; exit 1; }
BASE="-C linker=rust-lld -C linker-flavor=ld.lld -C relocation-model=static -C target-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -C force-unwind-tables=y"
for prof in nearcore-exact nearcore-exact-novec; do
  RF=$BASE; [ $prof = nearcore-exact-novec ] && RF="$RF -C llvm-args=-vectorize-loops=false -C llvm-args=-vectorize-slp=false"
  docker run --rm --name zstack-5-fix --memory 24g --memory-swap 24g --cpus 8 -v "$PWD":/src:ro -v "$S/fixed/src":/fixsrc:ro -v "$S":/out -e PROF=$prof \
    -e CARGO_PROFILE_RELEASE_OPT_LEVEL=3 -e CARGO_PROFILE_RELEASE_LTO=fat -e CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 \
    -e CARGO_PROFILE_RELEASE_PANIC=abort -e CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=false -e RUSTC_BOOTSTRAP=1 \
    -e CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="$RF" ct-binsec bash -c '
    set -o pipefail
    X86=x86_64-unknown-linux-gnu
    for v in orig fixed; do
      rm -rf /home/opam/w && mkdir /home/opam/w && cp -r /src/src /src/checkct /src/Cargo.toml /home/opam/w/ && rm -rf /home/opam/w/checkct/target &&
      cd /home/opam/w && eval $(opam env) &&
      if [ $v = fixed ]; then rm -rf src && cp -r /fixsrc src; fi &&
      printf "[toolchain]\nchannel = \"1.95.0\"\nprofile = \"minimal\"\ncomponents = [\"rust-src\"]\n" > checkct/rust-toolchain.toml &&
      printf "\n[profile.release.package.driver]\noverflow-checks = true\n" >> checkct/.cargo/config.toml &&
      zv=$(grep -A1 "^name = \"zeroize\"\$" /src/Cargo.lock | sed -n "s/^version = \"\\(.*\\)\"\$/\\1/p" | head -1) &&
      sed -i "s/^\\[dependencies\\]\$/[dependencies]\nzeroize = { version = \"=$zv\", default-features = false, optional = true }/; s/^experiments = \\[\\]\$/experiments = []\nzeroize = [\"dep:zeroize\"]\ndefault = [\"zeroize\"]/" checkct/driver/Cargo.toml &&
      cd checkct && cargo build --release -p driver --target $X86 2>&1 | grep -E "^error" -A5 | head -20
      cp target/$X86/release/driver /out/$PROF-$v.driver && echo "$PROF $v: rustc $(rustc -V | cut -d" " -f2), ELF $(sha256sum < /out/$PROF-$v.driver | cut -d" " -f1)"
    done; chmod a+rw /out/*.driver'
done
zcount() { # ELF -> "function count" of immediate-zero stores
  objdump -d -C --no-show-raw-insn "$1" | awk '/^[0-9a-f]+ <.*>:$/ { fn=$0; sub(/^[0-9a-f]+ </,"",fn); sub(/>:$/,"",fn); next } /mov[bwlq] +\$0x0,/ { n[fn]++ } END { for (f in n) print n[f] "\t" f }' | sort -t"	" -k2
}
for prof in nearcore-exact nearcore-exact-novec; do
  echo "== $prof: functions whose number of immediate-zero stores differs (orig -> fixed)"
  join -t"	" -j2 -a1 -a2 -e0 -o 0,1.1,2.1 <(zcount "$S/$prof-orig.driver" | sort -t"	" -k2) <(zcount "$S/$prof-fixed.driver" | sort -t"	" -k2) |
    awk -F"\t" '$2 != $3 { printf "   %4d -> %4d  %s\n", $2, $3, $1 }'
  echo "-- $prof fixed: sample_in_ball, from the loop exit to ret (zero stores and frame-address loads)"
  objdump -d -C --no-show-raw-insn "$S/$prof-fixed.driver" |
    awk -v fn="<driver::sampling::sample_in_ball>:" 'index($0, fn) && /^[0-9a-f]+ </ { f=1 } f && /^$/ { exit } f' |
    grep -E 'lea +-?(0x[0-9a-f]+)?\(%rsp\),|mov[bwlq] +\$0x0,|ret|^[0-9a-f]+ <' | sed 's/^/   /'
done 2>&1 | sed "s|$HOME|~|g"
echo "== containers named zstack-5 still present: $(docker ps -a --filter name=zstack-5 --format '{{.Names}}' | tr '\n' ' ')"
echo "SIB-CAUSE-FIX END"
