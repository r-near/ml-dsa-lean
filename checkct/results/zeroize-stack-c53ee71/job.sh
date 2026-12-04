#!/usr/bin/env bash
# The job that produced this directory. Run on the Linux build box from the repository root of this tree (src/ of c53ee71,
# checkct/ of c53ee71, which is that of e56fce7):
#   bash checkct/results/zeroize-stack-c53ee71/job.sh
# 1. Checks src/, Cargo.toml and Cargo.lock against src-c53ee71.sha256. Copies the tree to $S/new; makes $S/old (7b5485d) from
#    it with to-7b5485d.patch, checked against ../sweep-7b5485d/inputs-7b5485d.sha256 (and that it has no other file), and
#    $S/bz (src/ of b53758e, the source of ../zeroize-stack-b53758e) with to-b53758e.patch.
# 2. Builds the driver of every cell of the 1d8b5c5 sweep from old and new, as the 7b5485d job did, and compares them per cell
#    with cmp-cells.py; runs checkct/compare-code.sh on old and new (default release profile, three targets). Builds the
#    default, nearcore-exact and nearcore-exact-novec zeroize drivers from bz and new (nearcore-exact only for this
#    comparison) and compares them function by function with cmp-zeroize.py; reads the sign-bit wipe of sample_in_ball in
#    the three new ELFs.
# 3. Reruns the two ZEROIZE=1 x86_64 cells in full on this tree (ONLY=., EXCLUDE='census_sign|whole_'), and each
#    whole-function probe alone in its own container (TRACE=1), sampling the container's cgroup memory.peak.
# 4. Post-processes as checkct/sweep-post.sh does, compares with ../zeroize-stack-b53758e, lists the calls and the samplers'
#    in-context wipe code, and records the kernel OOM kills of the job's window with the container of each.
# Box budget (shared with other jobs): at most 40 CPUs (docker --cpus) and about 62 GB of container memory at any time.
set -o pipefail
S=$HOME/rx/scratch/zstack5/job-c53ee71
R=checkct/results/zeroize-stack-c53ee71
Z=checkct/results/zeroize-probes-40a875f
B=checkct/results/zeroize-stack-b53758e
REPO=$PWD
X86=x86_64-unknown-linux-gnu
ALL="riscv32imac-unknown-none-elf thumbv7em-none-eabihf $X86"
NCEV=nearcore-exact-novec
START=$(date '+%Y-%m-%d %H:%M:%S')
echo "job start $START"

# 1. The trees.
sha256sum -c --strict --quiet "$R/src-c53ee71.sha256" || { echo "SRC != c53ee71"; exit 1; }
n=$(find src -type f | wc -l); [ "$n" = "$(grep -c ' src/' "$R/src-c53ee71.sha256")" ] || { echo "SRC FILE COUNT $n differs"; exit 1; }
echo "this tree: src/, Cargo.toml, Cargo.lock = c53ee71 ($n files under src/)"
rm -rf "$S"
mkdir -p "$S/new" "$S/old" "$S/bz" "$S/out" "$S/logs" "$S/post" || exit 1
cp -r src checkct Cargo.toml Cargo.lock "$S/new/" && rm -rf "$S/new/checkct/target" "$S/new/checkct/results" || exit 1
cp -r "$S/new/." "$S/old/" && cp -r "$S/new/." "$S/bz/" || exit 1
(cd "$S/old" && patch -p1 -E --no-backup-if-mismatch < "$REPO/$R/to-7b5485d.patch") > "$S/post/patch.txt" || { echo "PATCH FAILED"; exit 1; }
rmdir "$S/old/checkct/driver/src/keygen" 2>/dev/null
(cd "$S/old" && sha256sum -c --strict --quiet "$REPO/checkct/results/sweep-7b5485d/inputs-7b5485d.sha256") || { echo "OLD TREE != 7b5485d INPUTS"; exit 1; }
extra=$(cd "$S/old" && find src checkct/driver checkct/checkct_macros -type f | sort |
  comm -23 - <(awk '{print $2}' "$REPO/checkct/results/sweep-7b5485d/inputs-7b5485d.sha256" | sort))
[ -z "$extra" ] || { echo "OLD TREE HAS FILES 7b5485d DID NOT: $extra"; exit 1; }
echo "7b5485d tree: the $(wc -l < checkct/results/sweep-7b5485d/inputs-7b5485d.sha256) inputs of 7b5485d OK, no other file under src/, checkct/driver, checkct/checkct_macros"
(cd "$S/bz" && patch -p1 -E --no-backup-if-mismatch < "$REPO/$R/to-b53758e.patch") >> "$S/post/patch.txt" || { echo "PATCH b53758e FAILED"; exit 1; }
(cd "$S/bz" && sha256sum -c --strict --quiet "$REPO/$B/src-b53758e.sha256") || { echo "BZ TREE != b53758e"; exit 1; }
echo "b53758e tree: src/, Cargo.toml, Cargo.lock = b53758e (src-b53758e.sha256 of ../zeroize-stack-b53758e)"
(cd "$S/new" && find checkct/driver checkct/checkct_macros -type f | sort | xargs sha256sum) > "$S/post/driver-inputs-this-tree.sha256"

# 2. Driver builds, three at a time, 8 CPUs and 16 GB each (as the 7b5485d job built them).
build() { # TREE DIR
  tree=$1 d=$2 env=()
  case $d in
    default) env=(TARGETS="$ALL") ;;
    default-zeroize) env=(TARGETS=$X86 ZEROIZE=1) ;;
    nearcore-exact-novec-zeroize) env=(TARGETS=$X86 PROFILE=nearcore-exact-novec ZEROIZE=1) ;;
    nearcore-exact-zeroize) env=(TARGETS=$X86 PROFILE=nearcore-exact ZEROIZE=1) ;;
    aarch64-noneon) ;;
    *) env=(TARGETS=$X86 PROFILE=$d) ;;
  esac
  if [ "$d" = aarch64-noneon ]; then
    (cd "$S/$tree" && NONEON=1 ONLY='^ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=8 NAME=zstack-5-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/aarch64.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  else
    (cd "$S/$tree" && env "${env[@]}" ONLY='__ct_select$' TIMEOUT=60 JOBS=1 CT_MEMORY=16g CT_CPUS=8 NAME=zstack-5-b-$tree-$d \
      OUT="$S/out/$tree/$d" bash checkct/run-select.sh) > "$S/logs/build-$tree-$d.log" 2>&1
  fi
  echo "build $tree $d exit $? :: $(grep -hE '^  driver|^\[build\]|status|build failed|TOOLCHAIN' "$S/logs/build-$tree-$d.log" | head -3 | tr '\n' ' ')"
}
export -f build
export S ALL X86
for tree in old new; do for d in default nearcore nearcore-novec nearcore-exact nearcore-exact-novec avx2 nearcore-avx2 aarch64-noneon \
  default-zeroize nearcore-exact-novec-zeroize; do echo "$tree $d"; done; done > "$S/post/builds.txt"
for d in default-zeroize nearcore-exact-zeroize nearcore-exact-novec-zeroize; do echo "bz $d"; done >> "$S/post/builds.txt"
echo "new nearcore-exact-zeroize" >> "$S/post/builds.txt"
xargs -P 3 -L1 bash -c 'build $0 $1' < "$S/post/builds.txt"
echo "== build headers (toolchain lines)"
for f in "$S"/logs/build-*.log; do echo "-- $(basename "$f")"; grep -E '^toolchain|^  rustc |^  LLVM|^x86_64 rustflags|^driver \.comment|^zeroize|^driver package|Finished|build failed' "$f"; done
(cd "$S/out" && find old new bz -name '*.driver' | sort | xargs sha256sum) > "$S/post/rebuilt-driver-sha256.txt"
OBJ=$(ls ~/.rustup/toolchains/nightly-2026-10-23-*/lib/rustlib/*/bin/llvm-objdump | head -1)
LLVM_OBJDUMP=$OBJ python3 -I "$REPO/$R/cmp-cells.py" "$S/out" "$REPO/checkct/results/sweep-7b5485d/rebuilt-driver-sha256.txt" \
  "$REPO/checkct/compare_code.py" | tee "$S/post/compare-cells.txt" | grep -E '^==|CELL|^   functions|^   (recorded|7b5485d|this tree)|^CELLS'
echo "== checkct/compare-code.sh (default release profile, riscv32imac, thumbv7em, x86_64), 7b5485d vs this tree"
echo "cargo: $(command -v cargo | sed "s|$HOME|~|")"
export CMP_DIR=$S/cmp LLVM_OBJDUMP=$OBJ
# In copies of the two trees: compare-code.sh builds in checkct/target, and the probe runs copy checkct/ from $S/new.
rm -rf "$S/cc-old" "$S/cc-new" && cp -r "$S/old" "$S/cc-old" && cp -r "$S/new" "$S/cc-new" || exit 1
{ (cd "$S/cc-old" && bash checkct/compare-code.sh build b7b5485d) && (cd "$S/cc-new" && bash checkct/compare-code.sh build this) &&
  bash checkct/compare-code.sh compare b7b5485d this; echo "compare-code exit $?"; } 2>&1 | grep -vE '^ *(Compiling|Downloaded|Downloading|Locking|Adding|Updating)' |
  sed "s|$HOME|~|g" | tee "$S/post/compare-code.txt" | grep -E 'COMPARE|exit|^==|functions'
echo "== the zeroize drivers of b53758e (bz) and of this tree (new), function by function"
LLVM_OBJDUMP=$OBJ python3 -I "$REPO/$R/cmp-zeroize.py" "$S/out" "$REPO/checkct/compare_code.py" | tee "$S/post/compare-zeroize.txt" |
  grep -E '^==|^   (b53758e|this tree|functions|ZEROIZE)|differs|only in|^ZEROIZE'
echo "== the sign-bit wipe of sample_in_ball in this tree's three zeroize ELFs"
for d in default-zeroize nearcore-exact-zeroize nearcore-exact-novec-zeroize; do
  BIN=$S/out/new/$d/$X86.driver
  echo "## $d (ELF $(sha256sum < "$BIN" | cut -d' ' -f1))"
  objdump -d -C --no-show-raw-insn "$BIN" |
    awk -v fn="<driver::sampling::sample_in_ball>:" 'index($0, fn) && /^[0-9a-f]+ </ { f=1 } f && /^$/ { exit } f' > "$S/post/sib-$d.txt"
  echo "   $(grep -cE '^ +[0-9a-f]+:' "$S/post/sib-$d.txt") instructions; frame addresses loaded into registers, zero stores, ret:"
  grep -E 'lea +-?(0x[0-9a-f]+)?\(%rsp\),|mov[bwlq] +\$0x0,|	ret' "$S/post/sib-$d.txt" | sed 's/^/   /'
  # After the last run of movq $0x0 (the sponge's lanes and position): how many movb $0x0, and to which offsets.
  awk '/mov[bwlq] +\$0x0,/ { z[++n] = $0 } END {
      last = 0; for (i = 1; i <= n; i++) if (z[i] ~ /movq/) last = i
      run = 0; for (i = last; i >= 1 && z[i] ~ /movq/; i--) run++
      nb = 0; offs = ""; for (i = last + 1; i <= n; i++) if (z[i] ~ /movb/) { nb++; o = z[i]; sub(/.*\$0x0,/, "", o); offs = offs " " o }
      printf "   SIGN-BIT WIPE: %d movq $0x0 in the last run, then %d movb $0x0 to%s\n", run, nb, offs }' "$S/post/sib-$d.txt"
done | tee "$S/post/sib-wipe.txt"

# 3. The probe runs on this tree.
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
run() { # LABEL MEM CPUS JOBS TIMEOUT PROFILE TRACE ONLY EXCLUDE
  local l=$1
  (cd "$S/new" && PROFILE=$6 ZEROIZE=1 TRACE=$7 ONLY=$8 EXCLUDE=$9 TARGETS=$X86 JOBS=$4 TIMEOUT=$5 CT_MEMORY=$2 CT_CPUS=$3 \
    NAME=zstack-5-$l OUT="$S/out/run/$l" bash checkct/run-select.sh) 2>&1 | tee "$S/logs/$l.log" |
    grep --line-buffered -E '^(done|selected|zeroize|toolchain|x86_64 rustflags|driver )' | sed -u "s/^/[$l] /"
}
whole() { # CELLPROFILE PROBE
  local l=${1:-default}-$2
  peak "zstack-5-$l" "$S/post/$l.peak.txt" &
  run "$l" 6g 2 1 3600 "$1" 1 "__$2\$" ""
  wait
  cat "$S/post/$l.peak.txt"
}
# The cells: the timeouts of the b53758e job (3600 s and 600 s), 6 GB and 3.3 GB per BINSEC instance (the b53758e cells ran 8 GB
# and 3 GB per instance with no probe lost; the box is shared now, so the totals are smaller). The whole-function probes peaked
# at 1.7 to 3.1 GiB in the b53758e job; 6 GB each.
run x86_64-default-zeroize 30g 12 5 3600 "" "" . 'census_sign|whole_' &
PA=$!
run x86_64-$NCEV-zeroize 20g 12 6 600 $NCEV "" . 'census_sign|whole_' &
PB=$!
# The whole-function probes, one container at a time per profile (subshells, so that whole()'s `wait` waits for its own
# sampler only).
WHOLE="whole_pk_from_sk_44 whole_pk_from_sk_65 whole_pk_from_sk_87 whole_keygen_44"
( for p in $WHOLE; do whole "" $p; done ) &
PC=$!
( for p in $WHOLE; do whole $NCEV $p; done ) &
PD=$!
wait $PA $PB $PC $PD

# 4. Post-processing.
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
for c in x86_64-default-zeroize x86_64-$NCEV-zeroize; do
  python3 -I checkct/sweep-compare.py "$B/cells/$c.verdicts.tsv" "$S/post/$c.verdicts.tsv" > "$S/post/$c.compare-b53758e.txt"; done
for c in default $NCEV; do for p in $WHOLE; do
  python3 -I checkct/sweep-compare.py "$B/whole/$c-$p.verdicts.tsv" "$S/post/$c-$p.verdicts.tsv" > "$S/post/$c-$p.compare-b53758e.txt"; done; done
for f in "$S"/post/*.compare-b53758e.txt; do echo "== $(basename "$f" .compare-b53758e.txt) vs b53758e"; grep -E '^VERDICT|^ONLY' "$f" | sed 's/^/   /'; tail -1 "$f" | sed 's/^/   /'; done
# Calls of the KeyGen, sampler, wipe and api-wrapper code (which functions are out of line, and that each wrapper calls its
# shim and then zeroize_stack).
for c in x86_64-default-zeroize x86_64-$NCEV-zeroize; do
  echo "== $c: functions and their call targets"
  objdump -d -C --no-show-raw-insn "$S/out/run/$c/$X86.driver" | awk '
    /^[0-9a-f]+ <.*>:$/ { fn=$0; sub(/^[0-9a-f]+ </,"",fn); sub(/>:$/,"",fn)
      want = (fn ~ /keygen_internal|pk_from_sk|pk_check|compute_t_into|vec_power2round_into|sample_in_ball|rej_bounded_poly|expand_s_into|Shake>::wipe|driver::wipe::|zeroize_stack|api::shims|sk_is_well_formed_|signing_key_|zeroize_probes|keygen::zeroize_probes/); if (want) print fn; next }
    want && /\tcall/ { t=$0; sub(/.*\tcall[q]? +/,"",t); sub(/^[0-9a-f]+ /,"",t); if (!seen[fn SUBSEP t]++) print "    calls " t }'
done > "$S/post/calls.txt"
# The samplers' in-context wipe code (as ../zeroize-probes-40a875f/job1/wipe-code.txt; the loop lines of this src/).
for c in x86_64-default-zeroize x86_64-$NCEV-zeroize; do
  BIN=$S/out/run/$c/$X86.driver
  echo "## $c (ELF $(sha256sum < "$BIN" | cut -d' ' -f1))"
  while IFS=';' read -r fn re what; do
    out=$(bash "$Z/wipe-code.sh" "$BIN" "$fn" "$re")
    if [ -n "$out" ]; then echo "== $fn, after its last instruction from $what"; echo "$out"
    else echo "== $fn: no out-of-line copy (inlined into its probe)"; fi
  done <<'EOF'
driver::sampling::sample_in_ball;sampling\.rs:(3[0-9]|4[0-4])$;sampling.rs:30-44 (the rejection loop)
driver::sampling::rej_bounded_poly;sampling\.rs:(52[2-9]|53[0-9]|54[0-3])$;sampling.rs:522-543 (the rejection loop)
driver::sampling::expand_s_into::<4, 4>;sampling\.rs:(60[89]|61[0-9]|62[0-7])$;sampling.rs:608-627 (the sampling loops)
driver::sampling::expand_s_into::<6, 5>;sampling\.rs:(60[89]|61[0-9]|62[0-7])$;sampling.rs:608-627 (the sampling loops)
driver::sampling::expand_s_into::<8, 7>;sampling\.rs:(60[89]|61[0-9]|62[0-7])$;sampling.rs:608-627 (the sampling loops)
EOF
done > "$S/post/wipe-code.txt" 2>&1
(cd "$S/out" && find run -name '*.driver' | sort | xargs sha256sum) > "$S/post/driver-sha256.txt"
journalctl -k --since "$START" -g 'Killed process' --no-pager | sed -E 's/^(\w+ +[0-9]+ [0-9:]+) \S+ /\1 <box> /' > "$S/post/oom-kills.txt" 2>&1
echo "== kernel OOM kills since $START: $(grep -c 'Killed process' "$S/post/oom-kills.txt")"
# The container of each kill: the oom_memcg of the kill, matched to docker's start event of the container with that ID.
journalctl -k --since "$START" --no-pager | grep -o 'oom_memcg=[^,]*' | sort | uniq -c | while read -r n m; do
  id=$(echo "$m" | sed -E 's/.*docker-([0-9a-f]{64}).*/\1/')
  name=$(timeout 60 docker events --since "$(date -d "$START" +%Y-%m-%dT%H:%M:%S)" --until "$(date +%Y-%m-%dT%H:%M:%S)" \
    --filter type=container --filter event=start --format '{{.Actor.ID}} {{.Actor.Attributes.name}}' | awk -v id="$id" '$1 == id { print $2; exit }')
  echo "   $n kills in the memory cgroup of container ${id:0:12}: ${name:-?}"
done | tee "$S/post/oom-containers.txt"
echo "== containers named zstack-5 still present: $(docker ps -a --filter name=zstack-5 --format '{{.Names}}' | tr '\n' ' ')"
echo "JOB END $(date '+%Y-%m-%d %H:%M:%S')"
