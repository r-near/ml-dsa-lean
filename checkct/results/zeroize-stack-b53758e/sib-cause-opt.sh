#!/usr/bin/env bash
# Minimal LLVM reproducer for sib-cause-dse.log (Linux build box, repository root):
#   bash checkct/results/zeroize-stack-b53758e/sib-cause-opt.sh > sib-cause-opt.log
# The shape of `s` in sample_in_ball after inlining: an 8-byte alloca passed to a call, then `*x = [0u8; 8]` (store i64 0)
# and zeroize's 8 `store volatile i8 0`, then lifetime.end and ret. Each variant changes one thing. Runs `opt -passes=dse`
# and `opt -passes='default<O3>'` of the LLVM shipped with rustc 1.95.0 (nearcore-exact profiles) and with
# nightly-2026-10-06 (the checkct default), and counts the volatile stores left in each function.
set -o pipefail
docker run --rm --name zstack-5-opt --memory 8g --memory-swap 8g --cpus 4 ct-binsec bash -c '
cat > /tmp/r.ll <<"EOF"
declare void @use_nocapture(ptr captures(none))
declare void @use_escape(ptr)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)

; A: as in sample_in_ball: the call does not capture the pointer; plain zero store, then 8 volatile byte stores; lifetime.end.
define void @A_as_sample_in_ball() {
  %s = alloca [8 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  store i64 0, ptr %s, align 1
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  %p2 = getelementptr inbounds nuw i8, ptr %s, i64 2
  store volatile i8 0, ptr %p2, align 1
  %p3 = getelementptr inbounds nuw i8, ptr %s, i64 3
  store volatile i8 0, ptr %p3, align 1
  %p4 = getelementptr inbounds nuw i8, ptr %s, i64 4
  store volatile i8 0, ptr %p4, align 1
  %p5 = getelementptr inbounds nuw i8, ptr %s, i64 5
  store volatile i8 0, ptr %p5, align 1
  %p6 = getelementptr inbounds nuw i8, ptr %s, i64 6
  store volatile i8 0, ptr %p6, align 1
  %p7 = getelementptr inbounds nuw i8, ptr %s, i64 7
  store volatile i8 0, ptr %p7, align 1
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; B: A without the plain zero store (zeroize alone, as `s.zeroize()` at 40a875f).
define void @B_no_plain_store() {
  %s = alloca [8 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; C: A with a call that may capture the pointer.
define void @C_escaping() {
  %s = alloca [8 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_escape(ptr %s)
  store i64 0, ptr %s, align 1
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; D: A without lifetime.end.
define void @D_no_lifetime_end() {
  %s = alloca [8 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  store i64 0, ptr %s, align 1
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  ret void
}

; E: A plus, after the volatile stores, the asm of zeroize::optimization_barrier (input pointer, readonly).
define void @E_barrier_after() {
  %s = alloca [8 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  store i64 0, ptr %s, align 1
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  call void asm sideeffect "# $0", "r"(ptr %s) #0
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; F: A with i64 volatile stores to a larger alloca (the sponge shape, whose wipe survived).
define void @F_sponge_shape() {
  %s = alloca [216 x i8], align 8
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  store volatile i64 0, ptr %s, align 8
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 8
  store volatile i64 0, ptr %p1, align 8
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; G: A with, between the plain store and the volatile stores, the asm of core::hint::black_box (input pointer, memory
; clobber: the asm may write the bytes).
define void @G_black_box_between() {
  %s = alloca [8 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  store i64 0, ptr %s, align 1
  call void asm sideeffect "", "r,~{memory}"(ptr %s)
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; H: A with zeroize::optimization_barrier (readonly asm) between the plain store and the volatile stores.
define void @H_readonly_barrier_between() {
  %s = alloca [8 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  store i64 0, ptr %s, align 1
  call void asm sideeffect "# $0", "r"(ptr %s) #0
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; I: A with the volatile stores first and the plain zero store after them.
define void @I_volatile_first() {
  %s = alloca [8 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  store i64 0, ptr %s, align 1
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; J: A with a nonzero plain store (the volatile zeros are then not a value already in memory).
define void @J_plain_store_nonzero() {
  %s = alloca [8 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  store i64 1, ptr %s, align 1
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; K: A with a memset of zero as the plain store (the shape of `*x = [0u8; 66]` and the larger wipes).
define void @K_memset_then_volatile() {
  %s = alloca [66 x i8], align 1
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  call void @llvm.memset.p0.i64(ptr align 1 %s, i8 0, i64 66, i1 false)
  store volatile i8 0, ptr %s, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 1
  store volatile i8 0, ptr %p1, align 1
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

; L: K with i64 volatile stores (the sponge wipe: `self.state = [0u64; 25]`, then the volatile u64 writes of zeroize).
define void @L_memset_then_volatile_i64() {
  %s = alloca [216 x i8], align 8
  call void @llvm.lifetime.start.p0(ptr %s)
  call void @use_nocapture(ptr %s)
  call void @llvm.memset.p0.i64(ptr align 8 %s, i8 0, i64 200, i1 false)
  store volatile i64 0, ptr %s, align 8
  %p1 = getelementptr inbounds nuw i8, ptr %s, i64 8
  store volatile i64 0, ptr %p1, align 8
  call void @llvm.lifetime.end.p0(ptr %s)
  ret void
}

declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

attributes #0 = { nounwind memory(read) }
EOF
count() { awk "/^define/ { f=\$3; sub(/\\(.*/, \"\", f) } /store volatile/ { n[f]++ } /^define/ { n[f]+=0 } END { for (k in n) printf \"      %-24s %d store volatile\\n\", k, n[k] }" | sort; }
echo "   input:"; count < /tmp/r.ll
for tc in 1.95.0 nightly-2026-10-06; do
  rustup component add llvm-tools --toolchain $tc > /dev/null 2>&1
  B=$(rustup run $tc rustc --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin
  echo "== $tc: $(rustup run $tc rustc -vV | grep -E "^(release|LLVM version)" | tr "\n" " ")"
  [ -x "$B/opt" ] || { echo "   no opt in llvm-tools"; continue; }
  for passes in dse "default<O3>"; do
    echo "   opt -passes=$passes:"
    "$B/opt" -passes="$passes" -S /tmp/r.ll | count
  done
done'
echo "docker exit $?"
echo "== containers named zstack-5 still present: $(docker ps -a --filter name=zstack-5 --format '{{.Names}}' | tr '\n' ' ')"
