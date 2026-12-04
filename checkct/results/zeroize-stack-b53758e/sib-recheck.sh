#!/usr/bin/env bash
# Recheck of the sample_in_ball wipes in the x86_64-nearcore-exact-novec-zeroize driver (Linux build box, repository root):
#   bash checkct/results/zeroize-stack-b53758e/sib-recheck.sh > sib-recheck.log
# Section 3 of post-reads.log listed only N(%rsp) operands, so a store through a register that holds an address in the
# frame (`lea 0x10(%rsp),%r15`) did not show. This script:
# 1. Checks src/, Cargo.toml and Cargo.lock against src-b53758e.sha256 and rebuilds the driver of that cell (ZEROIZE=1,
#    PROFILE=nearcore-exact-novec, one short probe so that run-select.sh builds it), then compares its hash with the ELF
#    of the job (600940e1...).
# 2. Disassembles driver::sampling::sample_in_ball in full.
# 3. Lists every instruction that loads a frame address into a register (lea N(%rsp),%reg) and every store of an
#    immediate zero, whatever its base register.
set -o pipefail
S=$HOME/rx/scratch/zstack5/sib
R=checkct/results/zeroize-stack-b53758e
X86=x86_64-unknown-linux-gnu
JOB_ELF=600940e121a613bf0e6aa7a248d63802cad636952ead58f6ea3b97013642d7fe
echo "sib-recheck start $(date '+%Y-%m-%d %H:%M:%S')"
sha256sum -c --strict --quiet "$R/src-b53758e.sha256" || { echo "SRC != b53758e"; exit 1; }
n=$(find src -type f | wc -l); [ "$n" = "$(grep -c ' src/' "$R/src-b53758e.sha256")" ] || { echo "SRC FILE COUNT $n differs"; exit 1; }
echo "src/, Cargo.toml, Cargo.lock = b53758e ($n files under src/)"
rm -rf "$S" && mkdir -p "$S" || exit 1
PROFILE=nearcore-exact-novec ZEROIZE=1 ONLY='__shake_wipe$' TARGETS=$X86 JOBS=1 TIMEOUT=60 CT_MEMORY=16g CT_CPUS=8 \
  NAME=zstack-5-sib OUT="$S/out" bash checkct/run-select.sh > "$S/build.log" 2>&1
echo "run-select exit $?"
grep -E '^(selected|zeroize|driver \.comment|done )' "$S/build.log" | sed "s|$HOME|~|g"
B=$S/out/$X86.driver
[ -f "$B" ] || { echo "NO DRIVER"; exit 1; }
h=$(sha256sum < "$B" | cut -d' ' -f1)
echo "rebuilt ELF $h"
[ "$h" = "$JOB_ELF" ] && echo "= the ELF of job zstack-5 (x86_64-nearcore-exact-novec-zeroize)" || echo "DIFFERS from the job's ELF $JOB_ELF"
L=$(objdump -d -C --no-show-raw-insn "$B" |
  awk -v fn="<driver::sampling::sample_in_ball>:" 'index($0, fn) && /^[0-9a-f]+ </ { f=1 } f && /^$/ { exit } f')
echo "== 1. driver::sampling::sample_in_ball, in full ($(echo "$L" | grep -cE '^ +[0-9a-f]+:') instructions)"
echo "$L"
echo "== 2. frame addresses loaded into registers (lea N(%rsp),%reg)"
echo "$L" | grep -E 'lea +-?(0x[0-9a-f]+)?\(%rsp\),'
echo "== 3. stores of an immediate zero, any base register"
echo "$L" | grep -E 'mov[bwlq] +\$0x0,'
echo "== containers named zstack-5 still present: $(docker ps -a --filter name=zstack-5 --format '{{.Names}}' | tr '\n' ' ')"
echo "SIB-RECHECK END $(date '+%Y-%m-%d %H:%M:%S')"
