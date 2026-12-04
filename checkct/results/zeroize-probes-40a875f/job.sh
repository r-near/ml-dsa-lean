#!/usr/bin/env bash
# The job that produced this directory. Run on the Linux build box from the repository root of this tree (40a875f plus the
# uncommitted driver files that to-HEAD.patch removes):
#   bash checkct/results/zeroize-probes-40a875f/job.sh
# 1. Copies the tree to $S/new and makes $S/old from it with to-HEAD.patch (checkct/driver only), then checks $S/old against
#    ../sweep-7b5485d/inputs-7b5485d.sha256.
# 2. Runs the new probes (driver modules `zeroize_probes` and `keygen::zeroize_probes`) on this tree in the two ZEROIZE=1
#    cells: the leaf probes (runs `*-leaf`), the two samplers with TRACE=1 (`*-samplers`), and each whole-function probe
#    alone in its own container with a 64 GB cap (`*-whole_*`), sampling the container's cgroup memory.peak.
# 3. Builds the driver of every cell of the 1d8b5c5 sweep on both trees, as the 7b5485d job did, and compares them per cell
#    with cmp-cells.py; then runs checkct/compare-code.sh on both trees (default release profile, three targets).
# 4. Post-processes the runs as checkct/sweep-post.sh does, lists the calls the sampler and wipe code makes, and records the
#    kernel OOM kills of the job's window.
set -o pipefail
S=$HOME/rx/scratch/ctz/job
R=checkct/results/zeroize-probes-40a875f
REPO=$PWD
X86=x86_64-unknown-linux-gnu
ALL="riscv32imac-unknown-none-elf thumbv7em-none-eabihf $X86"
START=$(date '+%Y-%m-%d %H:%M:%S')
echo "job start $START"
rm -rf "$S"
mkdir -p "$S/new" "$S/old" "$S/out" "$S/logs" "$S/post" || exit 1
cp -r src checkct Cargo.toml Cargo.lock "$S/new/" && rm -rf "$S/new/checkct/target" "$S/new/checkct/results" || exit 1
cp -r "$S/new/." "$S/old/" || exit 1
(cd "$S/old" && patch -p1 -E --no-backup-if-mismatch < "$REPO/$R/to-HEAD.patch") || { echo "PATCH FAILED"; exit 1; }
rmdir "$S/old/checkct/driver/src/keygen" 2>/dev/null
for f in checkct/driver/build.rs checkct/driver/src/zeroize_probes.rs checkct/driver/src/keygen; do
  [ ! -e "$S/old/$f" ] || { echo "HEAD TREE STILL HAS $f"; exit 1; }
done
(cd "$S/old" && sha256sum -c --strict --quiet "$REPO/checkct/results/sweep-7b5485d/inputs-7b5485d.sha256") || { echo "HEAD TREE != 7b5485d INPUTS"; exit 1; }
echo "HEAD tree: the $(wc -l < checkct/results/sweep-7b5485d/inputs-7b5485d.sha256) inputs of 7b5485d OK"
(cd "$S/new" && find checkct/driver checkct/checkct_macros -type f | sort | xargs sha256sum) > "$S/post/driver-inputs-this-tree.sha256"
echo "docker cgroups: $(ls -d /sys/fs/cgroup/system.slice 2>/dev/null) $(ls -d /sys/fs/cgroup/docker 2>/dev/null)"

# memory.peak of a container's cgroup, read every 5 s while the container runs (docker run --rm drops the cgroup).
peak() { # CONTAINER OUTFILE
  local n=$1 f=$2 id="" cg="" last="" v i
  for i in $(seq 1 900); do id=$(docker inspect -f '{{.Id}}' "$n" 2>/dev/null) && [ -n "$id" ] && break; sleep 1; done
  [ -n "$id" ] || { echo "$n: no container seen" > "$f"; return; }
  for cg in "/sys/fs/cgroup/system.slice/docker-$id.scope" "/sys/fs/cgroup/docker/$id"; do [ -d "$cg" ] && break; done
  [ -d "$cg" ] || { echo "$n: no cgroup directory for $id" > "$f"; return; }
  while [ -d "$cg" ]; do v=$(cat "$cg/memory.peak" 2>/dev/null) && last=$v; sleep 5; done
  echo "$n memory.peak ${last:-?} bytes ($(( ${last:-0} / 1048576 )) MiB; container-wide, so it includes the driver build; last read at most 5 s before the container exited)" > "$f"
}
export -f peak

# 2. The probe runs on this tree. RUN LABEL MEM JOBS TIMEOUT PROFILE TRACE ONLY EXCLUDE
run() {
  local l=$1
  (cd "$S/new" && PROFILE=$5 ZEROIZE=1 TRACE=$6 ONLY=$7 EXCLUDE=$8 TARGETS=$X86 JOBS=$3 TIMEOUT=$4 CT_MEMORY=$2 CT_CPUS=24 \
    NAME=ctz-$l OUT="$S/out/run/$l" bash checkct/run-select.sh) 2>&1 | tee "$S/logs/$l.log" |
    grep --line-buffered -E '^(done|selected|zeroize|toolchain|x86_64 rustflags|driver )' | sed -u "s/^/[$l] /"
}
NCEV=nearcore-exact-novec
SAMPLERS='zeroize_probes__(sample_in_ball|expand_s_into)_'
# Leaf probes and samplers: x86_64 default with the timeout of the 7b5485d zeroize cell (3600 s, 8 GB per BINSEC instance:
# 32 GB for 4 jobs, 48 GB for the 6 samplers at once); nearcore-exact-novec with its 600 s, 8 jobs, 8 GB.
( run default-leaf 32g 4 3600 "" "" zeroize_probes__ "whole_|$SAMPLERS"
  run default-samplers 48g 6 3600 "" 1 "$SAMPLERS" "" ) &
PA=$!
( run $NCEV-leaf 8g 8 600 $NCEV "" zeroize_probes__ "whole_|$SAMPLERS"
  run $NCEV-samplers 8g 8 600 $NCEV 1 "$SAMPLERS" "" ) &
PB=$!
# Whole-function probes: each alone (JOBS=1) in its own container with a 64 GB cap, 3600 s as for the Sign censuses, TRACE=1.
whole() { # CELLPROFILE PROBE
  local c=${1:-default} l
  l=$c-$2
  peak "ctz-$l" "$S/post/$l.peak.txt" &
  run "$l" 64g 1 3600 "$1" 1 "__$2\$" ""
  wait
  cat "$S/post/$l.peak.txt"
}
WHOLE="whole_pk_from_sk_44 whole_pk_from_sk_65 whole_pk_from_sk_87 whole_keygen_44"
# x86_64 default now; nearcore-exact-novec after the driver builds of step 3, so that fewer containers run at once.
( for p in $WHOLE; do whole "" $p; done ) &
PC=$!

# 3. Driver builds, three at a time (as the 7b5485d job built them).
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
    (cd "$S/$tree" && NONEON=1 ONLY='^ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=12 NAME=ctz-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/aarch64.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  else
    (cd "$S/$tree" && env "${env[@]}" ONLY='__ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=12 NAME=ctz-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/run-select.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  fi
  echo "build $tree $d exit $? :: $(grep -hE '^  driver|^\[build\]|status|build failed|TOOLCHAIN' "$S/logs/build-$tree-$d.log" | head -3 | tr '\n' ' ')"
}
export -f build
export S ALL X86
for tree in old new; do for d in default nearcore nearcore-novec nearcore-exact nearcore-exact-novec avx2 nearcore-avx2 aarch64-noneon \
  default-zeroize nearcore-exact-novec-zeroize; do echo "$tree $d"; done; done | xargs -P 3 -L1 bash -c 'build $0 $1'
echo "== build headers (toolchain lines)"
for f in "$S"/logs/build-*.log; do echo "-- $(basename "$f")"; grep -E '^toolchain|^  rustc |^  LLVM|^x86_64 rustflags|^driver \.comment|^zeroize|^driver package|Finished|build failed' "$f"; done
(cd "$S/out" && find old new -name '*.driver' | sort | xargs sha256sum) > "$S/post/rebuilt-driver-sha256.txt"
OBJ=$(ls ~/.rustup/toolchains/nightly-2026-10-23-*/lib/rustlib/*/bin/llvm-objdump | head -1)
LLVM_OBJDUMP=$OBJ python3 -I "$REPO/$R/cmp-cells.py" "$S/out" "$REPO/checkct/results/sweep-7b5485d/rebuilt-driver-sha256.txt" \
  "$REPO/checkct/compare_code.py" | tee "$S/post/compare-cells.txt"
echo "== checkct/compare-code.sh (default release profile, riscv32imac, thumbv7em, x86_64), HEAD vs this tree"
echo "cargo: $(command -v cargo)"
export CMP_DIR=$S/cmp LLVM_OBJDUMP=$OBJ
# In copies of the two trees: compare-code.sh builds in checkct/target, and the probe runs copy checkct/ from $S/new.
rm -rf "$S/cc-old" "$S/cc-new" && cp -r "$S/old" "$S/cc-old" && cp -r "$S/new" "$S/cc-new" || exit 1
{ (cd "$S/cc-old" && bash checkct/compare-code.sh build head) && (cd "$S/cc-new" && bash checkct/compare-code.sh build this) &&
  bash checkct/compare-code.sh compare head this; echo "compare-code exit $?"; } 2>&1 | grep -vE '^ *(Compiling|Downloaded|Downloading)' |
  sed "s|$HOME|~|g" | tee "$S/post/compare-code.txt"

( for p in $WHOLE; do whole $NCEV $p; done ) &
PD=$!

# 4. Wait for the probe runs, then post-process.
wait $PA $PB $PC $PD
for f in "$S"/logs/*.log; do
  l=$(basename "$f" .log); case $l in build-*) continue ;; esac
  P=$S/post
  awk '/^Summary:/{f=1} f' "$f" > "$P/$l.summary.txt"
  awk '/^Summary:/{exit} {print}' "$f" | grep -v '^done \|^ *Compiling\|^ *Downloaded\|^ *Finished' | head -60 > "$P/$l.header.txt"
  BIN=$S/out/run/$l/$X86.driver
  python3 -I checkct/unknowns.py "$BIN" "$f" > "$P/$l.unknowns.txt" 2> "$P/$l.unknowns.err"
  python3 -I checkct/verdicts-tsv.py "$f" "$P/$l.unknowns.txt" > "$P/$l.verdicts.tsv"
  echo "== $l: $(grep -c '^  driver  ' "$P/$l.summary.txt") probes; $(cut -f2 "$P/$l.verdicts.tsv" | sort | uniq -c | tr '\n' ' ')"
  echo "   analyzed ELF $(sha256sum < "$BIN" | cut -d' ' -f1)"
done
# The calls of every function whose name mentions the sampler or wipe code (which wipes are out-of-line calls).
for c in default-samplers $NCEV-samplers; do
  echo "== $c: functions and their call targets"
  objdump -d -C --no-show-raw-insn "$S/out/run/$c/$X86.driver" | awk '
    /^[0-9a-f]+ <.*>:$/ { fn=$0; sub(/^[0-9a-f]+ </,"",fn); sub(/>:$/,"",fn)
      want = (fn ~ /sample_in_ball|rej_bounded_poly|expand_s_into|Shake::wipe|shake_wipe|zeroize_u8|Zeroize/); if (want) print fn; next }
    want && /\tcall/ { t=$0; sub(/.*\tcall[q]? +/,"",t); sub(/^[0-9a-f]+ /,"",t); if (!seen[fn SUBSEP t]++) print "    calls " t }'
done > "$S/post/calls.txt"
(cd "$S/out" && find run -name '*.driver' | sort | xargs sha256sum) > "$S/post/driver-sha256.txt"
journalctl -k --since "$START" -g 'Killed process' --no-pager | sed -E 's/^(\w+ +[0-9]+ [0-9:]+) \S+ /\1 <box> /' > "$S/post/oom-kills.txt" 2>&1
echo "== kernel OOM kills since $START: $(grep -c 'Killed process' "$S/post/oom-kills.txt")"
echo "== containers named ctz- still present: $(docker ps -a --filter name=ctz- --format '{{.Names}}' | tr '\n' ' ')"
echo "JOB END $(date '+%Y-%m-%d %H:%M:%S')"
