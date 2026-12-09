#!/usr/bin/env bash
# Independent kernel replay, on the lean/ tree that scripts/lean-check.sh (or `lake build Impl Spec Proofs ImplZ ProofsZ`) has
# already built. It never builds lean/, never copies it and never edits lean/lakefile.toml. Ported from the 2026-12-08 spike
# (bench/results/2026-12-08-kernel-replay.md, measured on an older base) and extended to the zeroize build.
#
# Default mode (the CI step; see .github/workflows/ci.yml or lean.yml for where it runs):
#   1. tools    fetch and pin every tool first, so a pin mismatch fails before any export or checker:
#                 lean4export at a pinned commit (git fetch of the exact SHA, `git rev-parse HEAD` checked, its lean-toolchain
#                 must equal lean/lean-toolchain), built with `lake build`;
#                 nanoda_lib at a pinned commit (same check), built with `cargo +$KR_RUST_TOOLCHAIN build --release --locked`
#                 (rustup installs that toolchain when rustup is present, as on ubuntu-latest; without rustup the plain
#                 `cargo` is used); either way `cargo --version` must name exactly that version, or the run fails;
#                 con-ron, the binary of the Lean v4.35.0 release: the release archive is downloaded directly, its sha256
#                 checked against the pin (the same value GitHub's release API lists as the asset digest), and the extracted
#                 bin/con-ron checked against a second pin (also the one elan installs for the Lean v4.35.0
#                 toolchain). The binary records no source commit; the sha256 is its only pin.
#               Every run fetches and builds into a fresh directory: nothing is reused from an earlier run.
#   2. roots    every name scripts/check-axioms.sh checks in scripts/lean-check.sh's runs. The runs are read from the
#               `scripts/check-axioms.sh ...` lines of scripts/lean-check.sh (on this base four: the default list with the
#               extracted defs of lean/Impl/Funs.lean, keccak4-theorems.txt, fast-verify-theorems.txt, and
#               headline-theorems-zeroize.txt with the extracted defs of lean/ImplZ/Funs.lean), so a new run there is
#               picked up here. When the axiom gate's own input files (lean/.lake/axioms-check-<list>-<impl dir>.lean) are
#               present, as after lean-check.sh in the same job, each run's names must equal the names that file checks.
#   3. export   `lake build --no-build Impl Spec Proofs ImplZ ProofsZ` (fails if lean/ is not built or is stale), then one
#               lean4export NDJSON export of the roots and their transitive dependencies; lean4export imports the runs'
#               `<impl dir>.Funs` modules and the lists' `import` modules. Fails unless every root is declared in the export
#               and its axioms are within propext, Classical.choice and Quot.sound.
#   4. control  a small export rooted at Proofs.add_spec (lean/Proofs/Field.lean). Its clean copy must be accepted by both
#               checkers; a copy where add_spec's proof is replaced by the proof of the first theorem of the export with
#               another statement and the same universe parameters (exactly one line differs) must be rejected by both,
#               with their rejection messages: nanoda exit 101 and "assertion failed: self.def_eq", con-ron exit 1 and
#               "con-ron: rejected: type mismatch in theorem [at theorem Proofs.add_spec,". A decline (con-ron exit 2), a
#               timeout (124) or an out-of-memory kill (137) is not a rejection. The control runs before the long checks
#               and fails the run at once: a checker that accepts a tampered proof says nothing by accepting the export.
#               --full-control also runs the spike's control: the whole export with Proofs.verify_65_correct's proof
#               replaced (about as costly as steps 5 and 6 together).
#   5. nanoda   permitted axioms exactly propext, Classical.choice, Quot.sound (unpermitted_axiom_hard_error: true). Pass
#               needs exit 0 and "Checked N declarations with no errors" with N the export's declaration count.
#   6. con-ron  --verified (admits only the three standard axioms). Pass needs exit 0 and "con-ron: accepted N declarations
#               (--verified)" with N the export's record count (an inductive block is one record).
#   The checkers run one after another, never at the same time (each needs about 10 GB at the default threads and jobs).
#
# --olean mode (weekly, .github/workflows/lean.yml job kernel-replay-olean): lean4lean (a kernel written in Lean, by a
#   different author than Lean's C++ kernel, nanoda and con-ron) at a pinned commit, built from source with `lake build`,
#   replays the .olean files, which the default mode does not read, so it also covers the internal auxiliary constants
#   (`_proof_1`, `_simp_1`, ...) that lean4export leaves out. The targets are exactly those of scripts/kernel-recheck.sh
#   (`--targets`: the import closure of Impl Spec Proofs ImplZ ProofsZ read from the .olean headers, plus every other built
#   workspace module), which replays them with Lean's own kernel; this mode does not repeat that replay. lean4lean takes a
#   module name as a prefix and replays every module below it, so a target that is a prefix of another target (the five
#   roots) cannot be replayed alone: such a module must declare no constant of its own (scripts/kernel-replay/
#   OwnConstants.lean), else the run fails. Every other target is replayed on top of its imports, one process per module,
#   KR_JOBS at a time, with 100 times lean4lean's default fuel (10 times for recDepth): at the default fuel it stops on
#   Proofs.ScalarVectorNTT_eq with "(kernel) deterministic timeout" (2026-12-08, and again on 2026-12-09 on this base, after
#   7 s). Fuel only bounds the work, so more fuel cannot make a
#   failing check pass. A module passes only with exit 0 and lean4lean's "checked N declarations" line.
#   --lean-dir DIR points this mode at another Lake workspace with the same root names (scripts/kernel-replay-selftest.sh
#   uses the fixtures of scripts/lean/kernel-recheck-fixtures).
#
# The last line is "KERNEL REPLAY OK" (exit 0) or "KERNEL REPLAY FAIL: <reason>" (exit 1); every early exit prints the FAIL
# line too. Callers accept the last line, not the exit code.
#
# Fault injection (scripts/kernel-replay-selftest.sh runs each one and checks the FAIL line). KR_SELFTEST=
#   pin-lean4export | pin-nanoda | pin-conron-archive | pin-conron | pin-lean4lean   flips the last hex digit of that pin;
#                       the run must fail on the mismatch before any export or checker;
#   pin-rust            flips the last digit of the Rust version `cargo --version` must report; same;
#   gate-mismatch       leaves out the last name of the keccak4-theorems.txt run (needs its axiom-gate input file
#                       lean/.lake/axioms-check-keccak4-theorems-Impl.lean); the run must fail on the comparison with it;
#   missing-root        deletes the declaration of one root (the first name of headline-theorems-zeroize.txt that no other
#                       run names) from the export before it is analyzed; the run must fail on the missing root;
#   control-untampered  the "tampered" control is a byte copy of the clean one; the run must fail because the checkers
#                       accept it.
#   Any run with KR_SELFTEST set fails, even if every check passed.
#
# Env: KR_WORK (work directory, default $RUNNER_TEMP/ml-dsa-kernel-replay, else ~/.cache/ml-dsa-kernel-replay; not inside
#      the checkout, whose Cargo workspace would capture nanoda's build; its tools/, out/ and root/ are deleted at the start),
#      KR_RUST_TOOLCHAIN (default 1.95.0), KR_NANODA_THREADS (default 4), KR_CONRON_JOBS (default 2), KR_JOBS (lean4lean
#      processes at once in --olean mode, default 1; the largest is about 10 GB), KR_TIMEOUT (seconds per lean4lean process,
#      default 7200).
#
# Measurements (bench/results/2026-12-09-kernel-replay.md), 2026-12-09:
#   default mode, cold, in a container shaped like the free runner (docker --memory 16g --memory-swap 16g --cpus 4, Ubuntu
#     24.04, fresh elan, Lake packages, rustup and cargo home; scripts/kernel-replay-sim.sh) after a cold build of the five
#     roots (1349 s, at most 12.95 GiB anonymous): 632 s, at most 9.24 GiB anonymous, no out-of-memory kill. 4 runs of
#     scripts/check-axioms.sh, 1,983 roots, 28,180 declarations (27,084 records). By step: tool builds 33 s, `--no-build`
#     check 11 s, exports 17 s + 3 s (3.81 GiB), control 4 runs of 1 s or less, nanoda at 4 threads 287 s (9.67 GiB),
#     con-ron at 2 jobs 259 s (10.29 GiB). Scaled by 1.27 (the first GitHub run of the `lean` job against the same kind of
#     container measurement): about 13.4 min added to the `lean` job of ci.yml.
#   --olean in the same container, after scripts/kernel-replay-selftest.sh (both groups, 17 runs, 533 s): 98 targets, 6
#     prefix modules with no constant, 92 lean4lean runs, 16,740 declarations, 2731 s, largest process 9.77 GiB
#     (Proofs.Witnesses, 988 s), at most 8.01 GiB anonymous, no out-of-memory kill. On the box without a container: 2022 s.
#
# Usage: scripts/kernel-replay-ci.sh [--full-control]
#        scripts/kernel-replay-ci.sh --olean [--lean-dir DIR]
set -euo pipefail
REPO="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_DIR="$REPO/lean"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"

MODE="export"
FULL_CONTROL=0
while [ $# -gt 0 ]; do
  case "$1" in
    --olean) MODE=olean ;;
    --full-control) FULL_CONTROL=1 ;;
    --lean-dir) [ $# -ge 2 ] || { echo "usage: $0 [--full-control] | --olean [--lean-dir DIR]" >&2; exit 2; }; LEAN_DIR="$(cd "$2" && pwd)"; shift ;;
    -h|--help) sed -n '2,/^# Usage:/p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "usage: $0 [--full-control] | --olean [--lean-dir DIR]" >&2; exit 2 ;;
  esac
  shift
done

VERDICT_DONE=0
fail() { VERDICT_DONE=1; echo "KERNEL REPLAY FAIL: $*"; exit 1; }
trap 'rc=$?; if [ "$VERDICT_DONE" = 0 ]; then echo "KERNEL REPLAY FAIL: exited with code $rc before the verdict"; exit 1; fi' EXIT

# ------------------------------------------------------------------------------------------------------------------ pins
LEAN4EXPORT_URL=https://github.com/leanprover/lean4export
LEAN4EXPORT_REV=8554815c2dc6b7abe99ec1f08849c9759ba77947   # tag v4.31.0, export format 3.1.0
NANODA_URL=https://github.com/ammkrn/nanoda_lib
NANODA_REV=7aa17cf6d5aca6a298db935f5a317076db2d1e25        # nanoda_lib 0.4.33; reads export format [3.1.0, 3.2.0)
LEAN4LEAN_URL=https://github.com/digama0/lean4lean
LEAN4LEAN_REV=ef849dfbd94ab5a6f3ad2793a57b8a1cbe19d923     # last commit on toolchain v4.31.0
CONRON_URL=https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst
CONRON_ARCHIVE_SHA256=7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d   # 594,481,375 bytes
CONRON_SHA256=60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec           # bin/con-ron in that archive
RUST_TOOLCHAIN="${KR_RUST_TOOLCHAIN:-1.95.0}"
RUST_PIN="$RUST_TOOLCHAIN"   # the version `cargo --version` must report
NANODA_THREADS="${KR_NANODA_THREADS:-4}"
CONRON_JOBS="${KR_CONRON_JOBS:-2}"
JOBS="${KR_JOBS:-1}"
L4_TIMEOUT="${KR_TIMEOUT:-7200}"
[[ "$JOBS" =~ ^[1-9][0-9]*$ ]] || fail "KR_JOBS must be a positive integer, not '$JOBS'"
[[ "$L4_TIMEOUT" =~ ^[1-9][0-9]*$ ]] || fail "KR_TIMEOUT must be a positive number of seconds, not '$L4_TIMEOUT'"
CONTROL_TARGET=Proofs.add_spec

SELFTEST="${KR_SELFTEST:-}"
flip() { local s=$1 last=${1: -1}; [ "$last" = 0 ] && last=1 || last=0; echo "${s%?}$last"; }
case "$MODE:$SELFTEST" in
  *:) ;;
  export:pin-lean4export) LEAN4EXPORT_REV=$(flip "$LEAN4EXPORT_REV") ;;
  export:pin-nanoda) NANODA_REV=$(flip "$NANODA_REV") ;;
  export:pin-conron-archive) CONRON_ARCHIVE_SHA256=$(flip "$CONRON_ARCHIVE_SHA256") ;;
  export:pin-conron) CONRON_SHA256=$(flip "$CONRON_SHA256") ;;
  export:pin-rust) RUST_PIN=$(flip "$RUST_PIN") ;;
  export:missing-root|export:control-untampered|export:gate-mismatch) ;;
  olean:pin-lean4lean) LEAN4LEAN_REV=$(flip "$LEAN4LEAN_REV") ;;
  *) fail "KR_SELFTEST=$SELFTEST is not a fault of the $MODE mode" ;;
esac
[ -z "$SELFTEST" ] || echo "self-test: fault $SELFTEST injected; this run must end with KERNEL REPLAY FAIL"

W="${KR_WORK:-${RUNNER_TEMP:-$HOME/.cache}/ml-dsa-kernel-replay}"
T="$W/tools"; O="$W/out"; R="$W/root"
rm -rf "$T" "$O" "$R"
mkdir -p "$T" "$O" "$R"
SUMMARY="$O/summary.txt"; : > "$SUMMARY"
load() { cut -d' ' -f1-3 /proc/loadavg 2>/dev/null || uptime; }
echo "kernel-replay-ci ($MODE): $(date -u +%FT%TZ) load: $(load) nproc: $(nproc) mem: $(free -g 2>/dev/null | awk '/Mem:/{print $2" GiB total, "$7" GiB available"}')"

# step NAME CMD...: run CMD (under GNU time -v when it exists), log to $O/NAME.log, print its tail and a STEP line.
step() {
  local name=$1; shift
  local rc=0 t0=$SECONDS rss=
  echo "=== step $name: $*" | cut -c1-300
  if [ -x /usr/bin/time ]; then
    /usr/bin/time -v -o "$O/$name.time" "$@" > "$O/$name.log" 2>&1 || rc=$?
    rss=$(awk -F': ' '/Maximum resident set size/{printf "%.2f GiB", $2/1048576}' "$O/$name.time" 2>/dev/null || true)
  else
    "$@" > "$O/$name.log" 2>&1 || rc=$?
  fi
  tail -n 12 "$O/$name.log" | cut -c1-400
  echo "STEP $name rc=$rc wall=$((SECONDS - t0))s maxrss=${rss:-n/a} load=$(load)" | tee -a "$SUMMARY"
  return $rc
}
# rc_of NAME: the rc a step recorded.
rc_of() { awk -v n="$1" '$1=="STEP" && $2==n {sub("rc=", "", $3); r=$3} END{print r}' "$SUMMARY"; }

# git_pinned DIR URL REV: a fresh clone of exactly REV, or fail.
git_pinned() {
  local d=$1 url=$2 rev=$3 n head
  n=$(basename "$d")
  rm -rf "$d"; mkdir -p "$d"
  if ! { git -C "$d" init -q && git -C "$d" remote add origin "$url" && git -C "$d" fetch -q --depth 1 origin "$rev" \
         && git -C "$d" -c advice.detachedHead=false checkout -q --detach FETCH_HEAD; }; then
    fail "$n: cannot fetch the pinned commit $rev from $url"
  fi
  head=$(git -C "$d" rev-parse HEAD)
  [ "$head" = "$rev" ] || fail "$n: HEAD $head is not the pinned commit $rev"
  echo "$n: HEAD $head is the pinned commit"
}
same_toolchain() { # DIR: its lean-toolchain must be lean/'s (the .olean format is per Lean version)
  local a b; a=$(tr -d '[:space:]' < "$1/lean-toolchain"); b=$(tr -d '[:space:]' < "$LEAN_DIR/lean-toolchain")
  [ "$a" = "$b" ] || fail "$(basename "$1") is on toolchain $a, $LEAN_DIR on $b"
}
sha_pinned() { # FILE PIN WHAT
  local got; got=$(sha256sum "$1" | cut -d' ' -f1)
  [ "$got" = "$2" ] || fail "$3: sha256 $got does not match the pin $2"
  echo "$3: sha256 $got matches the pin"
}

# ------------------------------------------------------------------------------------------------------------- 1. tools
if [ "$MODE" = export ]; then
  git_pinned "$T/lean4export" "$LEAN4EXPORT_URL" "$LEAN4EXPORT_REV"
  same_toolchain "$T/lean4export"
  git_pinned "$T/nanoda_lib" "$NANODA_URL" "$NANODA_REV"
  command -v zstd >/dev/null || fail "zstd is needed to unpack the con-ron archive"
  mkdir -p "$T/con-ron/x"
  step fetch-conron curl -fsSL --retry 3 -o "$T/con-ron/lean.tar.zst" "$CONRON_URL" || fail "cannot download $CONRON_URL"
  sha_pinned "$T/con-ron/lean.tar.zst" "$CONRON_ARCHIVE_SHA256" "con-ron archive $(basename "$CONRON_URL")"
  tar --zstd -xf "$T/con-ron/lean.tar.zst" -C "$T/con-ron/x" --wildcards '*/bin/con-ron' || fail "no bin/con-ron in the archive"
  mapfile -t found < <(find "$T/con-ron/x" -type f -name con-ron)
  [ "${#found[@]}" = 1 ] || fail "expected one bin/con-ron in the archive, found ${#found[@]}"
  mv "${found[0]}" "$T/con-ron/con-ron"; rm -rf "$T/con-ron/x" "$T/con-ron/lean.tar.zst"
  CONRON="$T/con-ron/con-ron"
  sha_pinned "$CONRON" "$CONRON_SHA256" "con-ron"
  chmod +x "$CONRON"
  echo "pins: lean4export, nanoda_lib and con-ron (archive and binary) match"

  (cd "$T/lean4export" && step build-lean4export lake build lean4export) || fail "lean4export did not build"
  LE="$T/lean4export/.lake/build/bin/lean4export"
  if command -v rustup >/dev/null; then
    step rust-toolchain rustup toolchain install "$RUST_TOOLCHAIN" --profile minimal || fail "rustup could not install $RUST_TOOLCHAIN"
    CARGO=(cargo "+$RUST_TOOLCHAIN")
  else
    CARGO=(cargo)
  fi
  cargo_version=$("${CARGO[@]}" --version) || fail "cargo does not run"
  [[ "$cargo_version" == "cargo $RUST_PIN "* ]] || fail "Rust: '$cargo_version' is not the pinned version $RUST_PIN"
  echo "Rust: '$cargo_version' is the pinned version"
  (cd "$T/nanoda_lib" && step build-nanoda "${CARGO[@]}" build --release --locked) || fail "nanoda did not build"
  NA_TARGET=$(cd "$T/nanoda_lib" && "${CARGO[@]}" metadata --format-version 1 --no-deps | python3 -I -c 'import json,sys; print(json.load(sys.stdin)["target_directory"])')
  NANODA="$NA_TARGET/release/nanoda_bin"
  [ -x "$NANODA" ] || fail "no nanoda_bin at $NANODA"
  echo "nanoda: $("$NANODA" --help 2>&1 | head -1)"
else
  git_pinned "$T/lean4lean" "$LEAN4LEAN_URL" "$LEAN4LEAN_REV"
  same_toolchain "$T/lean4lean"
  echo "pins: lean4lean matches"
  (cd "$T/lean4lean" && step build-lean4lean lake build lean4lean) || fail "lean4lean did not build"
  L4="$T/lean4lean/.lake/build/bin/lean4lean"
  [ -x "$L4" ] || fail "no lean4lean binary at $L4"
fi

ROOT_MODULES=(Impl Spec Proofs ImplZ ProofsZ)

if [ "$MODE" = export ]; then
  # ------------------------------------------------------------------------------------------ lean/ must be built
  (cd "$LEAN_DIR" && step built-check lake build --no-build "${ROOT_MODULES[@]}") \
    || fail "lean/ is not built or is stale: run scripts/lean-check.sh first"

  # ------------------------------------------------------------------------------------------------------- 2. roots
  # The runs of scripts/check-axioms.sh in scripts/lean-check.sh, one per line: LIST IMPL(0|1) IMPL_DIR.
  grep -E '^[[:space:]]*scripts/check-axioms\.sh([[:space:]]|$)' "$REPO/scripts/lean-check.sh" | python3 -I -c '
import shlex, sys
for line in sys.stdin:
    a = shlex.split(line, comments=True)[1:]
    lst, impl, d = "headline-theorems.txt", 1, "Impl"
    while a:
        f = a.pop(0)
        if f == "--list": lst = a.pop(0)
        elif f == "--no-impl": impl = 0
        elif f == "--impl-dir": d = a.pop(0)
        else: sys.exit(f"unexpected argument {f!r} of scripts/check-axioms.sh in scripts/lean-check.sh")
    print(lst, impl, d)
' > "$O/runs.txt" || fail "could not read the scripts/check-axioms.sh runs of scripts/lean-check.sh"
  [ -s "$O/runs.txt" ] || fail "no scripts/check-axioms.sh run found in scripts/lean-check.sh"
  : > "$O/all-roots.txt"; : > "$O/imports.txt"
  cd "$LEAN_DIR"
  while read -r list impl dir; do
    [ -f "$list" ] || fail "list $list (a scripts/check-axioms.sh run of lean-check.sh) does not exist"
    case "$dir" in Impl|ImplZ) ;; *) fail "unexpected --impl-dir $dir" ;; esac
    tag="$(basename "$list" .txt)-$dir"
    {
      if [ "$impl" = 1 ]; then
        grep -oE '^(@\[[^]]*\] *)?(divergent )?def [A-Za-z0-9_.]+' "$dir/Funs.lean" | awk -v d="$dir" '{print d"."$NF}'
      fi
      grep -vE '^(import |#|[[:space:]]*$)' "$list" | awk '{print $1}'
    } > "$O/roots-$tag.txt"
    if [ "$SELFTEST" = gate-mismatch ] && [ "$tag" = keccak4-theorems-Impl ]; then
      echo "self-test: leaving out the last name of the run $tag ($(tail -n 1 "$O/roots-$tag.txt"))"
      sed -i '$d' "$O/roots-$tag.txt"
      [ -f ".lake/axioms-check-$tag.lean" ] || fail "self-test: gate-mismatch needs .lake/axioms-check-$tag.lean (run scripts/check-axioms.sh --list keccak4-theorems.txt --no-impl)"
    fi
    { [ "$impl" = 1 ] && echo "$dir.Funs"; grep -E '^import ' "$list" | awk '{print $2}'; } >> "$O/imports.txt" || true
    n_def=0; [ "$impl" = 1 ] && n_def=$(grep -c "^$dir\." "$O/roots-$tag.txt" || true)
    n_all=$(wc -l < "$O/roots-$tag.txt")
    [ "$n_all" -gt "$n_def" ] || fail "the run $tag names no theorem"
    [ "$impl" = 0 ] || [ "$n_def" -gt 0 ] || fail "the run $tag has no extracted defs in $dir/Funs.lean"
    # The axiom gate's own input file of this run, if lean-check.sh made one: the same names, in any order.
    gate=".lake/axioms-check-$tag.lean"
    if [ -f "$gate" ]; then
      if ! diff <(sort -u "$O/roots-$tag.txt") <(awk '/^#print axioms /{print $3}' "$gate" | sort -u) > "$O/gate-diff-$tag.txt"; then
        head -n 20 "$O/gate-diff-$tag.txt"
        fail "the names of the run $tag differ from those scripts/check-axioms.sh checked ($gate)"
      fi
      gate_note="equal to the names in $gate"
    else
      gate_note="no $gate to compare with (scripts/lean-check.sh did not run in this tree)"
    fi
    echo "axiom-gate run $tag: $n_all names ($n_def extracted defs); $gate_note"
    cat "$O/roots-$tag.txt" >> "$O/all-roots.txt"
  done < "$O/runs.txt"
  sort -u "$O/all-roots.txt" > "$O/roots.txt"
  IMPORTS=$(awk '!seen[$0]++' "$O/imports.txt" | tr '\n' ' ')
  n_roots=$(wc -l < "$O/roots.txt")
  echo "roots: $n_roots distinct names from $(wc -l < "$O/runs.txt") axiom-gate runs; imports ($(wc -w <<< "$IMPORTS")): $IMPORTS"

  # ------------------------------------------------------------------------------------------------------ 3. export
  # analyze FILE ROOTS_FILE TAG: declarations, records and axioms of an export; fails on a missing root or a fourth axiom.
  analyze() {
  python3 -I - "$1" "$2" "$O/$3.counts" <<'PY'
import json, sys, collections
path, roots_f, counts_f = sys.argv[1:4]
names = {0: ''}
kinds = collections.Counter(); declared = {}; records = 0
with open(path) as f:
    for line in f:
        o = json.loads(line)
        if 'in' in o and ('str' in o or 'num' in o):
            p, s = (o['str']['pre'], o['str']['str']) if 'str' in o else (o['num']['pre'], str(o['num']['i']))
            names[o['in']] = s if p == 0 else names[p] + '.' + s
            continue
        hit = False
        for k in ('axiom', 'def', 'opaque', 'thm', 'quot'):
            if k in o: kinds[k] += 1; declared[names[o[k]['name']]] = k; hit = True
        if 'inductive' in o:
            hit = True
            for part, key in (('types', 'ind'), ('ctors', 'ctor'), ('recs', 'rec')):
                for v in o['inductive'].get(part, []):
                    kinds[key] += 1; declared[names[v['name']]] = key
        records += hit
roots = [l.strip() for l in open(roots_f) if l.strip()]
missing = [r for r in roots if r not in declared]
axioms = sorted(n for n, k in declared.items() if k == 'axiom')
print(f'EXPORT {path.rsplit("/", 1)[-1]}: declarations={len(declared)} records={records} kinds={dict(kinds)} '
      f'roots={len(roots)} roots_missing={len(missing)} axioms={axioms}')
for r in missing[:20]: print('  missing root:', r)
open(counts_f, 'w').write(f'{len(declared)} {records}\n')
bad = set(axioms) - {'propext', 'Classical.choice', 'Quot.sound'}
if not roots or missing or bad or not declared:
    print('EXPORT REJECTED:', 'no roots' if not roots else '', f'{len(missing)} roots missing' if missing else '',
          f'axioms outside the three: {sorted(bad)}' if bad else '')
    sys.exit(1)
PY
  }
  # drop_decl FILE NAME: fault injection, delete the record that declares NAME (exactly one record).
  drop_decl() {
  python3 -I - "$1" "$2" <<'PY'
import json, sys
path, target = sys.argv[1:3]
lines = open(path).read().splitlines()
names = {0: ''}; hit = []
for i, line in enumerate(lines):
    o = json.loads(line)
    if 'in' in o and ('str' in o or 'num' in o):
        p, s = (o['str']['pre'], o['str']['str']) if 'str' in o else (o['num']['pre'], str(o['num']['i']))
        names[o['in']] = s if p == 0 else names[p] + '.' + s
        continue
    for k in ('axiom', 'def', 'opaque', 'thm', 'quot'):
        if k in o and names[o[k]['name']] == target: hit.append(i)
if len(hit) != 1: sys.exit(f'expected one record declaring {target}, found {len(hit)}')
del lines[hit[0]]
open(path, 'w').write('\n'.join(lines) + '\n')
print(f'self-test: deleted the declaration of {target} (line {hit[0] + 1}) from {path.rsplit("/", 1)[-1]}')
PY
  }

  # shellcheck disable=SC2086
  step export-restricted bash -c "lake env '$LE' $IMPORTS -- \$(cat '$O/roots.txt') > '$O/restricted.ndjson'" || fail "lean4export failed"
  echo "restricted export: $(wc -c < "$O/restricted.ndjson") bytes, sha256 $(sha256sum "$O/restricted.ndjson" | cut -d' ' -f1)"
  if [ "$SELFTEST" = missing-root ]; then
    # The first name of the zeroize build's list that no other run names, so the run shows that list is in scope.
    zl="$O/roots-headline-theorems-zeroize-ImplZ.txt"
    [ -f "$zl" ] || fail "self-test: no run of headline-theorems-zeroize.txt with ImplZ in scripts/lean-check.sh"
    victim=$(for f in "$O"/roots-*.txt; do [ "$f" = "$zl" ] || cat "$f"; done \
      | awk 'FNR == NR { other[$0] = 1; next } !($0 in other) && $0 !~ /^ImplZ\./ { print; exit }' - "$zl")
    [ -n "$victim" ] || fail "self-test: every name of headline-theorems-zeroize.txt is also in another run"
    drop_decl "$O/restricted.ndjson" "$victim" || fail "self-test: could not delete the declaration of $victim"
  fi
  analyze "$O/restricted.ndjson" "$O/roots.txt" restricted || fail "the restricted export is incomplete or has another axiom"
  read -r DECLS RECORDS < "$O/restricted.counts"

  printf '%s\n' "$CONTROL_TARGET" > "$O/control-roots.txt"
  # shellcheck disable=SC2086
  step export-control bash -c "lake env '$LE' $IMPORTS -- $CONTROL_TARGET > '$O/control.ndjson'" || fail "lean4export failed (control)"
  analyze "$O/control.ndjson" "$O/control-roots.txt" control || fail "the control export is incomplete"
  read -r C_DECLS C_RECORDS < "$O/control.counts"
  cd "$REPO"

  # tamper SRC DST TARGET: DST is SRC with TARGET's proof replaced by that of the first earlier theorem with the same
  # universe parameters and a different statement. Exactly one line differs. With KR_SELFTEST=control-untampered DST is a
  # byte copy of SRC instead (the fault the control must catch).
  tamper() {
  python3 -I - "$@" "$SELFTEST" <<'PY'
import json, sys, shutil
src, dst, target, selftest = sys.argv[1:5]
if selftest == 'control-untampered':
    shutil.copyfile(src, dst)
    print(f'self-test: the tampered control of {target} is a byte copy of the clean one')
    sys.exit(0)
lines = open(src).read().splitlines()
names = {0: ''}; thms = []
for i, line in enumerate(lines):
    o = json.loads(line)
    if 'in' in o and ('str' in o or 'num' in o):
        p, t = (o['str']['pre'], o['str']['str']) if 'str' in o else (o['num']['pre'], str(o['num']['i']))
        names[o['in']] = t if p == 0 else names[p] + '.' + t
    elif 'thm' in o:
        thms.append((i, names[o['thm']['name']], o))
ti, _, to = next(t for t in thms if t[1] == target)
cands = [t for t in thms if t[0] < ti and t[2]['thm']['type'] != to['thm']['type']
         and t[2]['thm']['levelParams'] == to['thm']['levelParams']]
if not cands: sys.exit(f'no donor theorem for {target}')
_, dn, do = cands[0]
to['thm']['value'] = do['thm']['value']
lines[ti] = json.dumps(to, separators=(',', ':'))
open(dst, 'w').write('\n'.join(lines) + '\n')
new = open(dst).read().splitlines(); old = open(src).read().splitlines()
diff = sum(a != b for a, b in zip(old, new)) + abs(len(old) - len(new))
if diff != 1: sys.exit(f'tampered copy differs in {diff} lines, expected 1')
print(f'tampered: {target} now carries the proof of {dn} (line {ti + 1} of {len(lines)}; the only line that differs)')
PY
  }

  nanoda_cfg() { # FILE THREADS > json
    cat <<JSON
{ "export_file_path": "$1", "use_stdin": false, "num_threads": $2, "stack_size_bytes": 536870912,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true, "print_success_message": true,
  "pp_declars": [], "pp_to_stdout": true, "pp_options": { "proofs": false, "width": 120 } }
JSON
  }
  # accept NAME KIND N: the step passed (rc 0) and printed the checker's success line for N declarations.
  accept() {
    local rc; rc=$(rc_of "$1")
    local line
    if [ "$2" = nanoda ]; then line="Checked $3 declarations with no errors"; else line="con-ron: accepted $3 declarations (--verified)"; fi
    if [ "$rc" = 0 ] && grep -qF "$line" "$O/$1.log"; then echo "PASS $1: $line"; else echo "NOT PASSED $1: rc=$rc, no line \"$line\""; return 1; fi
  }
  # reject NAME KIND TARGET: the checker rejected the tampered declaration with its own rejection message.
  reject() {
    local rc; rc=$(rc_of "$1")
    if [ "$2" = nanoda ]; then
      if [ "$rc" = 101 ] && grep -qF 'assertion failed: self.def_eq(' "$O/$1.log"; then
        echo "REJECTED $1: $(grep -m1 -F 'panicked at' "$O/$1.log") $(grep -m1 -F 'assertion failed: self.def_eq(' "$O/$1.log") (exit 101)"; return 0; fi
    else
      if [ "$rc" = 1 ] && grep -qF "con-ron: rejected: type mismatch in theorem [at theorem $3," "$O/$1.log"; then
        echo "REJECTED $1: $(grep -m1 -F 'con-ron: rejected:' "$O/$1.log") (exit 1)"; return 0; fi
    fi
    echo "NOT REJECTED $1: rc=$rc and no rejection message (a decline, timeout or kill is not a rejection)"; return 1
  }

  # ------------------------------------------------------------------------------------------------------ 4. control
  tamper "$O/control.ndjson" "$O/control-tampered.ndjson" "$CONTROL_TARGET" || fail "could not build the control"
  nanoda_cfg "$O/control.ndjson" 1 > "$O/nanoda-control-clean.json"
  nanoda_cfg "$O/control-tampered.ndjson" 1 > "$O/nanoda-control-tampered.json"
  step control-clean-nanoda timeout 3600 "$NANODA" "$O/nanoda-control-clean.json" || true
  step control-clean-conron timeout 3600 "$CONRON" --verified --jobs=1 "$O/control.ndjson" || true
  step control-tampered-nanoda timeout 3600 "$NANODA" "$O/nanoda-control-tampered.json" || true
  step control-tampered-conron timeout 3600 "$CONRON" --verified --jobs=1 "$O/control-tampered.ndjson" || true
  echo "--- control"
  ok=1
  accept control-clean-nanoda nanoda "$C_DECLS" || ok=0
  accept control-clean-conron conron "$C_RECORDS" || ok=0
  reject control-tampered-nanoda nanoda "$CONTROL_TARGET" || ok=0
  reject control-tampered-conron conron "$CONTROL_TARGET" || ok=0
  [ "$ok" = 1 ] || { cat "$SUMMARY"; fail "the control failed: a checker did not accept the clean control or did not reject the tampered one (see above)"; }

  # ------------------------------------------------------------------------------------------- 5. and 6. the checkers
  nanoda_cfg "$O/restricted.ndjson" "$NANODA_THREADS" > "$O/nanoda-restricted.json"
  step nanoda-restricted timeout 10800 "$NANODA" "$O/nanoda-restricted.json" || true
  step conron-restricted timeout 10800 "$CONRON" --verified --jobs="$CONRON_JOBS" "$O/restricted.ndjson" || true
  if [ "$FULL_CONTROL" = 1 ]; then
    tamper "$O/restricted.ndjson" "$O/restricted-tampered.ndjson" Proofs.verify_65_correct || fail "could not build the full control"
    nanoda_cfg "$O/restricted-tampered.ndjson" "$NANODA_THREADS" > "$O/nanoda-full-control.json"
    step full-control-nanoda timeout 10800 "$NANODA" "$O/nanoda-full-control.json" || true
    step full-control-conron timeout 10800 "$CONRON" --verified --jobs="$CONRON_JOBS" "$O/restricted-tampered.ndjson" || true
  fi

  echo "--- verdict"
  ok=1
  accept nanoda-restricted nanoda "$DECLS" || ok=0
  accept conron-restricted conron "$RECORDS" || ok=0
  if [ "$FULL_CONTROL" = 1 ]; then
    reject full-control-nanoda nanoda Proofs.verify_65_correct || ok=0
    reject full-control-conron conron Proofs.verify_65_correct || ok=0
  fi
  cat "$SUMMARY"
  rm -f "$O"/*.ndjson
  [ "$ok" = 1 ] || fail "a checker did not accept the export (see above)"
  echo "kernel replay: $n_roots roots, $DECLS declarations ($RECORDS records) accepted by nanoda and con-ron --verified with only propext, Classical.choice and Quot.sound; the tampered control was rejected by both"
else
  # ------------------------------------------------------------------------------------------------------ --olean mode
  # The targets of scripts/kernel-recheck.sh (it also fails closed on a missing or stale build).
  KR_DEPS='' bash "$REPO/scripts/kernel-recheck.sh" --targets --lean-dir "$LEAN_DIR" > "$O/targets.out" 2>&1 \
    || { tail -n 20 "$O/targets.out"; fail "scripts/kernel-recheck.sh --targets failed"; }
  mapfile -t targets < <(awk '/^TARGET /{print $2}' "$O/targets.out")
  grep -qxF "TARGETS END ${#targets[@]}" "$O/targets.out" || { tail -n 5 "$O/targets.out"; fail "the target list is truncated (no 'TARGETS END ${#targets[@]}' line)"; }
  [ "${#targets[@]}" -gt 0 ] || fail "no targets"
  grep -E '^(note|kernel re-check):' "$O/targets.out" || true
  # The targets that are a prefix of another target (lean4lean would replay those too) must declare no constant.
  mapfile -t prefixes < <(printf '%s\n' "${targets[@]}" | python3 -I -c 'import sys; ms=[l.strip() for l in sys.stdin if l.strip()]; [print(a) for a in ms if any(b.startswith(a + ".") for b in ms)]')
  replay=()
  for m in "${targets[@]}"; do printf '%s\n' "${prefixes[@]}" | grep -qxF "$m" || replay+=("$m"); done
  if [ "${#prefixes[@]}" -gt 0 ]; then
    (cd "$LEAN_DIR" && lake env lean --run "$REPO/scripts/kernel-replay/OwnConstants.lean" "${prefixes[@]}") > "$O/own.out" 2>&1 \
      || { cat "$O/own.out"; fail "could not count the constants of the prefix modules"; }
    nonzero=()
    for m in "${prefixes[@]}"; do
      n=$(awk -v m="$m" '$1=="OWN" && $2==m {print $3}' "$O/own.out")
      [[ "$n" =~ ^[0-9]+$ ]] || { cat "$O/own.out"; fail "no constant count for $m"; }
      [ "$n" = 0 ] || nonzero+=("$m ($n)")
    done
    [ "${#nonzero[@]}" -eq 0 ] || fail "module(s) that are a prefix of other modules declare constants, which lean4lean cannot replay alone: ${nonzero[*]}"
    echo "prefix modules (only import, no constant of their own, so not replayed): ${prefixes[*]}"
  fi
  echo "lean4lean targets: ${#replay[@]} of ${#targets[@]} modules (the rest are the prefix modules above), $JOBS at a time"

  L4_FUEL="--config:whnf=10000000 --config:whnfEager=100000000 --config:lazyDelta=100000 --config:etaExpand=100000 --config:recDepth=100000 --config:inductiveFuel=100000"
  mkdir -p "$O/l4"
  # One target: its result line `L4 <module> <seconds> <max RSS KB> <status> <declarations>` in $O/l4/<module>.r. The status
  # is 0 only if lean4lean exited 0 and printed "checked N declarations".
  cat > "$O/one.sh" <<'SH'
#!/usr/bin/env bash
m="$1"; d="$L4_OUT"; out="$d/$m.out"; tf="$d/$m.time"
if [ -x /usr/bin/time ]; then
  /usr/bin/time -f '%e %M' -o "$tf" timeout "$L4_TIMEOUT" "$L4" $L4_FUEL "$m" > "$out" 2>&1; rc=$?
  read -r secs rss < <(tail -n 1 "$tf" 2>/dev/null) || true
else
  s0=$SECONDS; timeout "$L4_TIMEOUT" "$L4" $L4_FUEL "$m" > "$out" 2>&1; rc=$?; secs=$((SECONDS - s0)); rss=0
fi
[[ "${secs:-}" =~ ^[0-9]+(\.[0-9]+)?$ && "${rss:-}" =~ ^[0-9]+$ ]] || { secs=-1; rss=-1; [ "$rc" -eq 0 ] && rc=1; }
n=$(grep -cE '^checked [0-9]+ declarations$' "$out")
if [ "$rc" -eq 0 ] && [ "$n" != 1 ]; then rc=1; fi
decls=$(awk '/^checked [0-9]+ declarations$/{print $2}' "$out" | tail -n 1)
echo "L4 $m $secs $rss $rc ${decls:--1}" | tee "$d/$m.r"
SH
  t0=$SECONDS
  # shellcheck disable=SC2016
  printf '%s\n' "${replay[@]}" | (cd "$LEAN_DIR" && L4="$L4" L4_FUEL="$L4_FUEL" L4_TIMEOUT="$L4_TIMEOUT" L4_OUT="$O/l4" \
    lake env xargs -P "$JOBS" -n 1 bash "$O/one.sh") | tee "$O/lean4lean.log" || true
  l4_wall=$((SECONDS - t0))

  echo "--- verdict"
  bad=(); missing=(); total=0
  for m in "${replay[@]}"; do
    f="$O/l4/$m.r"
    if [ ! -f "$f" ] || [ "$(wc -l < "$f")" -ne 1 ] || ! grep -qE "^L4 ${m//./\\.} -?[0-9.]+ -?[0-9]+ [0-9]+ -?[0-9]+$" "$f"; then
      missing+=("$m"); continue
    fi
    read -r _ _ _ _ st n < "$f"
    if [ "$st" = 0 ]; then total=$((total + n)); else bad+=("$m (exit $st)"); fi
  done
  for b in ${bad[@]+"${bad[@]}"}; do
    m=${b%% *}; echo "--- $m (last lines)"; tail -n 12 "$O/l4/$m.out" | cut -c1-400
  done
  nres=$(find "$O/l4" -name '*.r' | wc -l)
  awk '{ s += $3; if ($4 > mx) { mx = $4; mm = $2 } } END { printf "lean4lean: %d processes, summed process time %.0f s, largest resident set %.2f GiB (%s)\n", NR, s, mx / 1048576, mm }' "$O"/l4/*.r 2>/dev/null || true
  echo "slowest modules (seconds, max RSS KB):"; sort -k3,3 -g -r "$O"/l4/*.r 2>/dev/null | awk 'NR <= 5 { print "  " $2 " " $3 " s " $4 " KB" }' || true
  echo "lean4lean wall time: $l4_wall s"
  [ "${#missing[@]}" -eq 0 ] || fail "no single valid lean4lean result for ${#missing[@]} module(s): ${missing[*]}"
  [ "$nres" -eq "${#replay[@]}" ] || fail "$nres lean4lean results for ${#replay[@]} targets"
  [ "${#bad[@]}" -eq 0 ] || fail "lean4lean rejected or did not finish ${#bad[@]} module(s): ${bad[*]}"
  echo "lean4lean: ${#replay[@]} module runs, checked $total declarations in total (${#targets[@]} targets of scripts/kernel-recheck.sh; ${#prefixes[@]} prefix modules with no constant of their own)"
fi

[ -z "$SELFTEST" ] || fail "self-test: the fault $SELFTEST was injected, but the run passed"
VERDICT_DONE=1
echo "kernel-replay-ci done: $(date -u +%FT%TZ) load: $(load)"
echo "KERNEL REPLAY OK"
