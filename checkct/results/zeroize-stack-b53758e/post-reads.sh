#!/usr/bin/env bash
# Readings of the ELFs and the kernel log that smoke.sh and job.sh left on the box, run after both (Linux build box,
# repository root): bash checkct/results/zeroize-stack-b53758e/post-reads.sh > post-reads.log
# 1. The symbols of the smoke drivers: which probe functions exist (zeroize_u8_* against wipe_bytes_*).
# 2. Zero-immediate stores in the functions that hold the samplers' wipes, in the job's two zeroize ELFs.
# 3. Every direct stack access (N(%rsp)) of sample_in_ball in those ELFs. An access through a register that holds a frame
#    address does not match; sib-recheck.sh disassembles the function in full (its tail was added to this section of the log).
# 4. Which container's memory cgroup each OOM kill of the job's window was in (oom_memcg of the kill, matched to docker's
#    start event of the container with that ID).
set -o pipefail
SM=$HOME/rx/scratch/zstack5/smoke
J=$HOME/rx/scratch/zstack5/job
X86=x86_64-unknown-linux-gnu
fn_listing() { # ELF FUNCTION
  objdump -d -C --no-show-raw-insn "$1" | awk -v fn="<$2>:" 'index($0, fn) && /^[0-9a-f]+ </ { f=1 } f && /^$/ { exit } f'
}
echo "== 1. smoke drivers: probe functions and entrypoint descriptors of zeroize_u8_* and wipe_bytes_*"
for l in default nearcore-exact-novec; do
  B=$SM/out-$l/$X86.driver
  echo "-- smoke $l (ELF $(sha256sum < "$B" | cut -d' ' -f1))"
  nm "$B" | grep -E 'zeroize_u8_|wipe_bytes_' | sed -E 's/Cs[0-9A-Za-z]+_6driver/Cs<hash>_6driver/'
done
echo "== 2. zero-immediate stores (movb/movw/movl/movq \$0x0 to memory) per function"
for c in x86_64-default-zeroize x86_64-nearcore-exact-novec-zeroize; do
  B=$J/out/run/$c/$X86.driver
  echo "-- $c (ELF $(sha256sum < "$B" | cut -d' ' -f1))"
  for f in "driver::sampling::sample_in_ball" "driver::sampling::rej_bounded_poly" "driver::sampling::expand_s_into::<4, 4>"; do
    L=$(fn_listing "$B" "$f")
    echo "   $f: $(echo "$L" | grep -cE 'mov[bwlq] +\$0x0,') zero stores, of them $(echo "$L" | grep -cE 'movb +\$0x0,') movb; $(echo "$L" | grep -cE '^ +[0-9a-f]+:') instructions"
  done
done
echo "== 3. sample_in_ball: every instruction that addresses the stack frame directly (N(%rsp)); the sponge lanes through (%rsp,%rdi,8) left out"
for c in x86_64-default-zeroize x86_64-nearcore-exact-novec-zeroize; do
  B=$J/out/run/$c/$X86.driver
  echo "## $c (ELF $(sha256sum < "$B" | cut -d' ' -f1))"
  fn_listing "$B" "driver::sampling::sample_in_ball" | grep -E '[^,]\(%rsp\)|^[0-9a-f]+ <|	ret|	call' | grep -v '(%rsp,%rdi,8)'
done
echo "== 4. OOM kills of the job's window (2026-12-04 02:39:37 to 04:48:50, box time) and their containers"
journalctl -k --since "2026-12-04 02:39:37" --until "2026-12-04 04:48:50" --no-pager | grep -o 'oom_memcg=[^,]*' | sort | uniq -c |
  while read -r n m; do
    id=$(echo "$m" | sed -E 's/.*docker-([0-9a-f]{64}).*/\1/')
    name=$(timeout 60 docker events --since 2026-12-04T00:00:00 --until "$(date +%Y-%m-%dT%H:%M:%S)" --filter type=container \
      --filter event=start --format '{{.Actor.ID}} {{.Actor.Attributes.name}}' | awk -v id="$id" '$1 == id { print $2; exit }')
    echo "   $n kills in the memory cgroup of container ${id:0:12}: ${name:-?}"
  done
echo "POST-READS END"
