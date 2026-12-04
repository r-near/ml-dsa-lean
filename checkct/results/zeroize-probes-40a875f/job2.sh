#!/usr/bin/env bash
# The follow-up job, run after job.sh on the same tree (Linux build box, repository root):
#   bash checkct/results/zeroize-probes-40a875f/job2.sh
# 1. Reruns the two ZEROIZE=1 cells in full on this tree, with the settings of the 7b5485d zeroize cells (ONLY=.,
#    EXCLUDE=census_sign plus the whole-function probes, which run alone). The new probes change the code of existing probes
#    in the zeroize drivers (compare-cells.txt), so the 7b5485d verdicts are for the HEAD drivers, not for these.
# 2. Reruns each whole-function probe alone (one probe per container, JOBS=1) to measure its container's memory peak: job.sh's
#    sampler looked for the cgroup in system.slice and docker/, and the box's systemd cgroup driver puts containers in
#    containers.slice. (A first submission of this script ran whole() in the main shell, where its `wait` also waited for
#    the two cells; it was killed after 22 minutes and resubmitted as it is now.)
# 3. Post-processes as checkct/sweep-post.sh does and compares the cells with ../sweep-7b5485d (checkct/sweep-compare.py).
set -o pipefail
S=$HOME/rx/scratch/ctz/job2
R=checkct/results/zeroize-probes-40a875f
X86=x86_64-unknown-linux-gnu
NCEV=nearcore-exact-novec
START=$(date '+%Y-%m-%d %H:%M:%S')
echo "job2 start $START"
rm -rf "$S"
mkdir -p "$S/out" "$S/logs" "$S/post" || exit 1

peak() { # CONTAINER OUTFILE: the cgroup's memory.peak, read every 5 s while the container runs (docker run --rm drops it)
  local n=$1 f=$2 id="" cg="" last="" v i
  for i in $(seq 1 900); do id=$(docker inspect -f '{{.Id}}' "$n" 2>/dev/null) && [ -n "$id" ] && break; sleep 1; done
  [ -n "$id" ] || { echo "$n: no container seen" > "$f"; return; }
  for cg in "/sys/fs/cgroup/containers.slice/docker-$id.scope" "/sys/fs/cgroup/system.slice/docker-$id.scope"; do
    [ -d "$cg" ] && break; done
  [ -d "$cg" ] || { echo "$n: no cgroup directory for $id" > "$f"; return; }
  while [ -d "$cg" ]; do v=$(cat "$cg/memory.peak" 2>/dev/null) && last=$v; sleep 5; done
  echo "$n memory.peak ${last:-?} bytes ($(( ${last:-0} / 1048576 )) MiB; container-wide, so it includes the driver build; last read at most 5 s before the container exited)" > "$f"
}
run() { # LABEL MEM JOBS TIMEOUT PROFILE TRACE ONLY EXCLUDE
  local l=$1
  PROFILE=$5 ZEROIZE=1 TRACE=$6 ONLY=$7 EXCLUDE=$8 TARGETS=$X86 JOBS=$3 TIMEOUT=$4 CT_MEMORY=$2 CT_CPUS=24 \
    NAME=ctz-$l OUT="$S/out/$l" bash checkct/run-select.sh 2>&1 | tee "$S/logs/$l.log" |
    grep --line-buffered -E '^(done|selected|zeroize|toolchain|x86_64 rustflags|driver )' | sed -u "s/^/[$l] /"
}
whole() { # CELLPROFILE PROBE
  local l=${1:-default}-$2
  peak "ctz-$l" "$S/post/$l.peak.txt" &
  run "$l" 64g 1 3600 "$1" 1 "__$2\$" ""
  wait
  cat "$S/post/$l.peak.txt"
}

# 1. The cells, in parallel (32 GB and 8 GB caps, as at 7b5485d).
run x86_64-default-zeroize 32g 4 3600 "" "" . 'census_sign|whole_' &
PA=$!
run x86_64-$NCEV-zeroize 8g 8 600 $NCEV "" . 'census_sign|whole_' &
PB=$!
# 2. The whole-function probes, in subshells (so that the `wait` of whole() waits for its own sampler only): the pk_from_sk
#    probes one container at a time, then the two KeyGen probes (3600 s each) side by side, one probe per container.
( for c in "" $NCEV; do for p in whole_pk_from_sk_44 whole_pk_from_sk_65 whole_pk_from_sk_87; do whole "$c" $p; done; done
  for c in "" $NCEV; do ( whole "$c" whole_keygen_44 ) & done; wait ) &
PC=$!
wait $PA $PB $PC

# 3. Post-processing.
for f in "$S"/logs/*.log; do
  l=$(basename "$f" .log) P=$S/post
  awk '/^Summary:/{f=1} f' "$f" > "$P/$l.summary.txt"
  awk '/^Summary:/{exit} {print}' "$f" | grep -v '^done \|^ *Compiling\|^ *Downloaded\|^ *Finished' | head -60 > "$P/$l.header.txt"
  BIN=$S/out/$l/$X86.driver
  python3 -I checkct/unknowns.py "$BIN" "$f" > "$P/$l.unknowns.txt" 2> "$P/$l.unknowns.err"
  python3 -I checkct/verdicts-tsv.py "$f" "$P/$l.unknowns.txt" > "$P/$l.verdicts.tsv"
  echo "== $l: $(grep -c '^  driver  ' "$P/$l.summary.txt") probes; $(cut -f2 "$P/$l.verdicts.tsv" | sort | uniq -c | tr '\n' ' ')"
  echo "   analyzed ELF $(sha256sum < "$BIN" | cut -d' ' -f1)"
done
for c in x86_64-default-zeroize x86_64-$NCEV-zeroize; do
  python3 -I checkct/sweep-compare.py "checkct/results/sweep-7b5485d/$c.verdicts.tsv" "$S/post/$c.verdicts.tsv" > "$S/post/$c.compare-7b5485d.txt"
  echo "== $c vs 7b5485d"; tail -3 "$S/post/$c.compare-7b5485d.txt" | sed 's/^/   /'
done
(cd "$S/out" && find . -name '*.driver' | sort | xargs sha256sum) > "$S/post/driver-sha256.txt"
journalctl -k --since "$START" -g 'Killed process' --no-pager | sed -E 's/^(\w+ +[0-9]+ [0-9:]+) \S+ /\1 <box> /' > "$S/post/oom-kills.txt" 2>&1
echo "== kernel OOM kills since $START: $(grep -c 'Killed process' "$S/post/oom-kills.txt")"
echo "== containers named ctz- still present: $(docker ps -a --filter name=ctz- --format '{{.Names}}' | tr '\n' ' ')"
echo "JOB2 END $(date '+%Y-%m-%d %H:%M:%S')"
