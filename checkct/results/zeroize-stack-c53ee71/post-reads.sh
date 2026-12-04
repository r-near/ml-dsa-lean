#!/usr/bin/env bash
# Readings of the ELFs job.sh left on the box, run after it (Linux build box, repository root):
#   bash checkct/results/zeroize-stack-c53ee71/post-reads.sh > post-reads.log
# 1. sample_in_ball of this tree's three zeroize ELFs, from its last call to ret, in full: the sponge wipe (inlined, or a
#    call of `Shake::wipe`) and the sign-bit wipe.
# 2. The out-of-line `Shake::wipe` of the default zeroize ELF (the barrier made it a function of its own there), in full.
set -o pipefail
S=$HOME/rx/scratch/zstack5/job-c53ee71
X86=x86_64-unknown-linux-gnu
fn_listing() { # ELF FUNCTION
  objdump -d -C --no-show-raw-insn "$1" | awk -v fn="<$2>:" 'index($0, fn) && /^[0-9a-f]+ </ { f=1 } f && /^$/ { exit } f'
}
echo "== 1. sample_in_ball, every instruction after the last jump before its ret"
for d in default-zeroize nearcore-exact-zeroize nearcore-exact-novec-zeroize; do
  B=$S/out/new/$d/$X86.driver
  echo "## $d (ELF $(sha256sum < "$B" | cut -d' ' -f1))"
  L=$(fn_listing "$B" "driver::sampling::sample_in_ball")
  r=$(echo "$L" | grep -nE '	ret' | head -1 | cut -d: -f1)
  # The tail: every instruction after the last jump before the first ret (the straight-line code the loop exits to).
  s=$(echo "$L" | head -n "$r" | grep -nE '	j[a-z]+ ' | tail -1 | cut -d: -f1)
  echo "$L" | sed -n "$((s + 1)),${r}p"
done
echo "== 2. <driver::keccak::Shake>::wipe of the default zeroize ELF"
fn_listing "$S/out/new/default-zeroize/$X86.driver" "<driver::keccak::Shake>::wipe"
echo "POST-READS END"
