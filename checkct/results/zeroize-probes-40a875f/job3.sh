#!/usr/bin/env bash
# Reruns the five probes of the nearcore-exact-novec ZEROIZE=1 cell of job2.sh that ended `error`: BINSEC was killed at the
# container's memory cap (8 parallel instances under one 8 GB cap; job2's oom-kills.txt). Same profile, tree and timeout
# (600 s), one instance per probe with 8 GB each (JOBS=5 under 40 GB). Run on the box from the repository root:
#   bash checkct/results/zeroize-probes-40a875f/job3.sh
set -o pipefail
S=$HOME/rx/scratch/ctz/job3
X86=x86_64-unknown-linux-gnu
l=x86_64-nearcore-exact-novec-zeroize-rerun
START=$(date '+%Y-%m-%d %H:%M:%S')
echo "job3 start $START"
rm -rf "$S" && mkdir -p "$S/post" || exit 1
PROFILE=nearcore-exact-novec ZEROIZE=1 ONLY='__(hint_step_65|hint_step_87|control_early_exit_44|expand_s_into_44|expand_s_into_87)$' \
  TARGETS=$X86 JOBS=5 TIMEOUT=600 CT_MEMORY=40g CT_CPUS=24 NAME=ctz-$l OUT="$S/out" bash checkct/run-select.sh 2>&1 |
  tee "$S/$l.log" | grep --line-buffered -E '^(done|selected|zeroize|toolchain|driver )'
P=$S/post
awk '/^Summary:/{f=1} f' "$S/$l.log" > "$P/$l.summary.txt"
awk '/^Summary:/{exit} {print}' "$S/$l.log" | grep -v '^done \|^ *Compiling\|^ *Downloaded\|^ *Finished' | head -60 > "$P/$l.header.txt"
python3 -I checkct/unknowns.py "$S/out/$X86.driver" "$S/$l.log" > "$P/$l.unknowns.txt" 2> "$P/$l.unknowns.err"
python3 -I checkct/verdicts-tsv.py "$S/$l.log" "$P/$l.unknowns.txt" > "$P/$l.verdicts.tsv"
echo "== $l: $(grep -c '^  driver  ' "$P/$l.summary.txt") probes; $(cut -f2 "$P/$l.verdicts.tsv" | sort | uniq -c | tr '\n' ' ')"
echo "   analyzed ELF $(sha256sum < "$S/out/$X86.driver" | cut -d' ' -f1)"
journalctl -k --since "$START" -g 'Killed process' --no-pager | sed -E 's/^(\w+ +[0-9]+ [0-9:]+) \S+ /\1 <box> /' > "$P/oom-kills.txt" 2>&1
echo "== kernel OOM kills since $START: $(grep -c 'Killed process' "$P/oom-kills.txt")"
echo "== containers named ctz- still present: $(docker ps -a --filter name=ctz- --format '{{.Names}}' | tr '\n' ' ')"
echo "JOB3 END $(date '+%Y-%m-%d %H:%M:%S')"
