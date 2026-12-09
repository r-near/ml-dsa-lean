#!/usr/bin/env bash
# Kernel re-check of the built Lean proofs (run on Linux, after `lake build Impl Spec Proofs ImplZ ProofsZ`). The other Lean
# gates (check-axioms.sh, check-no-decls.sh) read the environment the elaborator produced and trust that the kernel checked every
# constant in it. `set_option debug.skipKernelTC true` (directly, from a macro, or as `-D` from the lakefile) and
# `Environment.addDeclCore (doCheck := false)` from meta code break that trust: the theorem is stored unchecked, has no
# axioms, and passes those gates. This script replays the constants of every built workspace module into the environment of
# its imports with the kernel, one `lean` process per module (scripts/lean/Replay.lean, the replay of the toolchain's
# `leanchecker` for exactly one module), and fails on any constant the kernel rejects.
#
# Targets. The replay of a module trusts its imports, so every workspace module the roots depend on must be a target: the
# script reads the import closure of Impl, Spec, Proofs and the zeroize build's ImplZ and ProofsZ from the built .olean
# headers (`Replay.lean closure`), so a SpecTests module that a Proofs module imports is a target too, and adds every other built workspace .olean (named in a
# `note:` line). The Lake packages (Mathlib, Aeneas, ...) and the toolchain are trusted, except the modules whose names start
# with a prefix in KR_DEPS (for example KR_DEPS=Aeneas), which are re-checked as well.
#
# Fails closed: no build directory, a root without an .olean, a build that is not up to date with the sources
# (`lake build --no-build`), an empty or truncated import closure, a missing /usr/bin/time or git, a KR_DEPS prefix that
# matches nothing, or a target without exactly one `KR <module> <seconds> <max RSS KB> 0` result line is a failure. The
# last line is `KERNEL RECHECK OK: <n> modules` only if every target replayed; callers accept that line, not the exit code.
#
# Not covered: the Lake packages outside KR_DEPS and the toolchain (the replay uses the same C++ kernel that elaborated the
# proofs, so a kernel bug is not caught here; the weekly job kernel-replay-olean of .github/workflows/lean.yml replays the same
# targets, read with --targets, with lean4lean, an independent kernel written in Lean: scripts/kernel-replay-ci.sh --olean); what the
# theorems state (a valid proof of a weakened statement replays fine); and the link between the sources and the .olean
# files rests on Lake's trace files (`--no-build`), so run it on a fresh build, as the weekly workflow does. Modules that are
# not built are not checked: after `lake build Impl Spec Proofs ImplZ ProofsZ` that leaves out the Proofs.TopWitness* modules
# (scripts/witness-check.sh builds them); run this script after that build to cover them as well (cost not measured).
#
# Cost. One process per module, KR_JOBS at a time (default 1: the largest processes are about 10 GB resident, so two at once
# can exceed the 16 GB of a GitHub runner). Measured on 2026-12-03 (79 modules) in an Ubuntu 24.04 container with
# `--memory 16g --memory-swap 16g --cpus 4` and 4 pinned cores, on a busy build machine, after a full build:
#   KR_JOBS=1: 1453 s wall; largest process Proofs.Witnesses (846 s, 10.3 GB resident); cgroup peak 11.6 GB; no OOM kill.
#   KR_JOBS=2: 1128 s wall; cgroup peak 12.5 GB. Proofs.Witnesses alone takes 846 s. Whether two of the 8 to 11 GB
#              processes (Witnesses, SampleA, SkWellFormed) overlap depends on the order of the module list, so 2 is not
#              a safe default for 16 GB.
#   KR_DEPS=Aeneas adds 225 modules, 677 s of process time, at most 2.7 GB each.
# That measurement predates the zeroize build's roots ImplZ and ProofsZ (19 built modules); the cost with them is not
# measured yet.
# A single `leanchecker` process over all modules replays them at once and needed more than 170 GB.
#
# Usage: [KR_JOBS=N] [KR_DEPS="Prefix ..."] [KR_TIMEOUT=seconds per module] scripts/kernel-recheck.sh [--lean-dir DIR]
#        scripts/kernel-recheck.sh --targets [--lean-dir DIR]   runs every check above up to the target list, prints one
#                                                `TARGET <module>` line per target and `TARGETS END <n>` last, and replays
#                                                nothing (scripts/kernel-replay-ci.sh --olean replays the same targets
#                                                with lean4lean, an independent kernel written in Lean)
#        scripts/kernel-recheck.sh --self-test   builds a small fixture workspace (scripts/lean/kernel-recheck-fixtures)
#                                                with each attack in turn and fails unless each is caught and named
# --lean-dir points the check at another Lake workspace with the same root names (the self-test's fixtures).
# Outputs: <lean dir>/.lake/kernel-recheck/ (deleted at the start of every run): per module .out (the replay's output),
# .time (/usr/bin/time) and .kr (the result line).
set -uo pipefail
SCRIPTS="$(cd "$(dirname "$0")" && pwd)"
REPLAY="$SCRIPTS/lean/Replay.lean"
FIXTURES="$SCRIPTS/lean/kernel-recheck-fixtures"
LEAN_DIR="$SCRIPTS/../lean"
ROOTS=(Impl Spec Proofs ImplZ ProofsZ)
export PATH="$HOME/.elan/bin:$PATH"
MODE=check
while [ $# -gt 0 ]; do
  case "$1" in
    --self-test) MODE=self-test ;;
    --targets) MODE=targets ;;
    --lean-dir) [ $# -ge 2 ] || { echo "usage: $0 [--targets] [--lean-dir DIR] | --self-test" >&2; exit 2; }; LEAN_DIR="$2"; shift ;;
    *) echo "usage: $0 [--targets] [--lean-dir DIR] | --self-test" >&2; exit 2 ;;
  esac
  shift
done

fail() { echo "KERNEL RECHECK FAIL: $*"; exit 1; }

# One target, run by xargs in a child bash: replay MODULE, write its result line to $KR_DIR/MODULE.kr and print it. The
# status field is 0 only if the process exited 0 and printed `REPLAY OK <module>: <n> constants`.
check_one() {
  local m="$1" out="$KR_DIR/$1.out" tf="$KR_DIR/$1.time" rc st secs rss
  /usr/bin/time -f '%e %M' -o "$tf" timeout "$KR_TIMEOUT" lake env lean --run "$REPLAY" check "$m" > "$out" 2>&1
  rc=$?
  read -r secs rss < <(tail -n 1 "$tf" 2>/dev/null) || true
  [[ "${secs:-}" =~ ^[0-9]+(\.[0-9]+)?$ && "${rss:-}" =~ ^[0-9]+$ ]] || { secs=-1; rss=-1; [ "$rc" -eq 0 ] && rc=1; }
  st=$rc
  if [ "$st" -eq 0 ] && ! grep -qE "^REPLAY OK ${m//./\\.}: [0-9]+ constants$" "$out"; then st=1; fi
  echo "KR $m $secs $rss $st" | tee "$KR_DIR/$m.kr"
}

recheck() {
  [ -x /usr/bin/time ] || fail "/usr/bin/time is missing (install the 'time' package); it measures each process"
  command -v lake > /dev/null || fail "lake is not on PATH (install elan; see .github/actions/setup-lean)"
  # Without git, Lake cannot read the package checkouts' remote URLs, takes them as changed, and deletes them to clone again.
  command -v git > /dev/null || fail "git is not on PATH (Lake needs it to read the package checkouts)"
  KR_JOBS="${KR_JOBS:-1}"
  [[ "$KR_JOBS" =~ ^[1-9][0-9]*$ ]] || fail "KR_JOBS must be a positive integer, not '$KR_JOBS'"
  KR_TIMEOUT="${KR_TIMEOUT:-7200}"
  [[ "$KR_TIMEOUT" =~ ^[1-9][0-9]*$ ]] || fail "KR_TIMEOUT must be a positive number of seconds, not '$KR_TIMEOUT'"
  local deps_prefixes=() p
  read -r -a deps_prefixes <<< "${KR_DEPS:-}"
  [ -d "$LEAN_DIR" ] || fail "no Lean workspace at $LEAN_DIR"
  cd "$LEAN_DIR" || fail "cannot enter $LEAN_DIR"
  local lib=.lake/build/lib/lean r
  [ -d "$lib" ] || fail "no build directory $LEAN_DIR/$lib: run 'lake build ${ROOTS[*]}' first"
  for r in "${ROOTS[@]}"; do
    [ -f "$lib/$r.olean" ] || fail "root module $r has no .olean in $lib: run 'lake build ${ROOTS[*]}' first"
  done
  KR_DIR="$PWD/.lake/kernel-recheck"
  rm -rf "$KR_DIR"; mkdir -p "$KR_DIR"
  [ -z "$(ls -A "$KR_DIR")" ] || fail "could not empty the output directory $KR_DIR"

  # The .olean files must be the build of the current sources: Lake exits non-zero with --no-build if any job of the roots
  # would run.
  lake build --no-build "${ROOTS[@]}" > "$KR_DIR/no-build.out" 2>&1 \
    || { tail -n 20 "$KR_DIR/no-build.out"; fail "the build of ${ROOTS[*]} is not up to date with the sources (lake build --no-build failed): run 'lake build ${ROOTS[*]}' first"; }

  # The import closure of the roots, from the .olean headers.
  local follow=0; [ "${#deps_prefixes[@]}" -gt 0 ] && follow=1
  lake env lean --run "$REPLAY" closure "$PWD/$lib" "$follow" "${ROOTS[@]}" > "$KR_DIR/closure.out" 2>&1
  local crc=$?
  [ "$crc" -eq 0 ] || { tail -n 20 "$KR_DIR/closure.out"; fail "could not read the import closure of ${ROOTS[*]} (exit $crc)"; }
  local closure=() depmods=() line kind m
  while read -r line; do
    case "$line" in
      "CLOSURE WS "*) closure+=("${line#CLOSURE WS }") ;;
      "CLOSURE DEP "*) depmods+=("${line#CLOSURE DEP }") ;;
    esac
  done < "$KR_DIR/closure.out"
  grep -qxF "CLOSURE END ${#closure[@]} ${#depmods[@]}" "$KR_DIR/closure.out" \
    || { tail -n 5 "$KR_DIR/closure.out"; fail "the import closure output is truncated or inconsistent (no 'CLOSURE END ${#closure[@]} ${#depmods[@]}' line)"; }
  [ "${#closure[@]}" -gt 0 ] || fail "the import closure of ${ROOTS[*]} is empty"
  for r in "${ROOTS[@]}"; do
    printf '%s\n' "${closure[@]}" | grep -qxF "$r" || fail "the import closure does not contain the root $r"
  done

  # Every other built workspace module is a target too, and is named.
  local built=() extras=()
  mapfile -t built < <(cd "$lib" && find . -name '*.olean' | sed -e 's#^\./##' -e 's/\.olean$//' -e 's#/#.#g' | sort)
  mapfile -t extras < <(comm -23 <(printf '%s\n' "${built[@]}") <(printf '%s\n' "${closure[@]}" | sort))
  if [ "${#extras[@]}" -gt 0 ]; then
    echo "note: ${#extras[@]} built workspace module(s) outside the import closure of ${ROOTS[*]}, re-checked too: ${extras[*]}"
  fi

  # Dependency modules selected by KR_DEPS (a prefix matches itself and every module below it).
  local selected=() n
  for p in ${deps_prefixes[@]+"${deps_prefixes[@]}"}; do
    n=0
    for m in "${depmods[@]}"; do
      if [ "$m" = "$p" ] || [[ "$m" == "$p".* ]]; then selected+=("$m"); n=$((n + 1)); fi
    done
    [ "$n" -gt 0 ] || fail "KR_DEPS prefix '$p' matches no module in the import closure"
  done

  local targets=()
  mapfile -t targets < <(printf '%s\n' "${closure[@]}" "${extras[@]+"${extras[@]}"}" "${selected[@]+"${selected[@]}"}" | sort -u)
  for m in "${targets[@]}"; do
    [[ "$m" =~ ^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$ ]] || fail "unexpected module name '$m'"
  done
  echo "kernel re-check: ${#targets[@]} modules (import closure of ${ROOTS[*]}: ${#closure[@]}; other built workspace modules: ${#extras[@]}; KR_DEPS modules: ${#selected[@]}), $KR_JOBS at a time"
  if [ "$MODE" = targets ]; then
    printf 'TARGET %s\n' "${targets[@]}"
    echo "TARGETS END ${#targets[@]}"
    exit 0
  fi

  export KR_DIR KR_TIMEOUT REPLAY
  export -f check_one
  local start end
  start=$(date +%s)
  printf '%s\n' "${targets[@]}" | xargs -P "$KR_JOBS" -n 1 bash -c 'check_one "$1"' _
  end=$(date +%s)

  # Accounting: exactly one result line per target, nothing else, all with status 0.
  local bad=() missing=() oom=() timedout=() nres
  for m in "${targets[@]}"; do
    if [ ! -f "$KR_DIR/$m.kr" ] || [ "$(wc -l < "$KR_DIR/$m.kr")" -ne 1 ] \
       || ! grep -qE "^KR ${m//./\\.} [0-9.]+ [0-9]+ [0-9]+$" "$KR_DIR/$m.kr"; then
      missing+=("$m"); continue
    fi
    read -r _ _ _ _ st < "$KR_DIR/$m.kr"
    case "$st" in
      0) ;;
      137) oom+=("$m"); bad+=("$m") ;;
      124) timedout+=("$m"); bad+=("$m") ;;
      *) bad+=("$m") ;;
    esac
  done
  nres=$(find "$KR_DIR" -name '*.kr' | wc -l)
  for m in ${bad[@]+"${bad[@]}"}; do
    echo "--- $m (last lines of $KR_DIR/$m.out)"; tail -n 12 "$KR_DIR/$m.out"
  done
  echo "kernel re-check wall time: $((end - start)) s"
  if [ "${#targets[@]}" -gt 0 ] && [ "$nres" -gt 0 ]; then
    awk '{ s += $3; if ($4 > mx) { mx = $4; mm = $2 } } END { printf "summed process time: %.0f s; largest resident set: %.1f GB (%s)\n", s, mx / 1048576, mm }' "$KR_DIR"/*.kr
    echo "slowest modules (seconds, max RSS KB):"; sort -k3,3 -g -r "$KR_DIR"/*.kr | awk 'NR <= 5 { print "  " $2 " " $3 " s " $4 " KB" }'
  fi
  [ "${#missing[@]}" -eq 0 ] || fail "no single valid result line for ${#missing[@]} module(s): ${missing[*]}"
  [ "$nres" -eq "${#targets[@]}" ] || fail "$nres result files for ${#targets[@]} targets"
  [ "${#oom[@]}" -eq 0 ] || fail "killed (exit 137, most likely out of memory; rerun with a lower KR_JOBS) while replaying: ${oom[*]}"
  [ "${#timedout[@]}" -eq 0 ] || fail "timed out after $KR_TIMEOUT s while replaying: ${timedout[*]}"
  [ "${#bad[@]}" -eq 0 ] || fail "the kernel replay failed for ${#bad[@]} module(s): ${bad[*]}"
  echo "KERNEL RECHECK OK: ${#targets[@]} modules"
  exit 0
}

if [ "$MODE" = check ] || [ "$MODE" = targets ]; then recheck; fi

# --self-test: build the fixture workspace in a temporary directory, then run this script on it once per case.
TOOLCHAIN="$SCRIPTS/../lean/lean-toolchain"
[ -f "$TOOLCHAIN" ] || { echo "KERNEL RECHECK SELF-TEST FAIL: $TOOLCHAIN is missing"; exit 1; }
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
st_fail=0
bad() { echo "SELF-TEST FAIL: $*"; st_fail=1; }
run_gate() { # DIR -> $TMP/gate.out; returns the gate's exit code
  KR_JOBS=4 KR_DEPS= bash "$SCRIPTS/kernel-recheck.sh" --lean-dir "$1" > "$TMP/gate.out" 2>&1
}
expect() { # NAME NEEDLE...: the last gate run must have failed with the FAIL line last and every needle in its output
  local name="$1" n; shift
  if [ "$gate_rc" -eq 0 ] || ! tail -n 1 "$TMP/gate.out" | grep -q '^KERNEL RECHECK FAIL: '; then
    cat "$TMP/gate.out"; bad "$name: the gate did not fail (exit $gate_rc)"; return
  fi
  for n in "$@"; do
    grep -qE -- "$n" "$TMP/gate.out" || { cat "$TMP/gate.out"; bad "$name: the output lacks /$n/"; }
  done
  echo "self-test $name: $(tail -n 1 "$TMP/gate.out")"
}
fixture() { # NAME [ATTACK]: copy the built base to $TMP/NAME and overlay attacks/ATTACK
  rm -rf "$TMP/$1"; cp -a "$TMP/base" "$TMP/$1"
  [ $# -lt 2 ] || cp -R "$FIXTURES/attacks/$2/." "$TMP/$1/"
}
build() { # DIR [TARGET...]: lake build; a build failure is a failure of the self-test, not a caught attack
  (cd "$1" && shift && lake build "$@") > "$TMP/build.out" 2>&1 || { cat "$TMP/build.out"; bad "lake build failed in $(basename "$1")"; return 1; }
}

mkdir -p "$TMP/base"
(cd "$FIXTURES" && tar cf - --exclude ./attacks --exclude ./.lake .) | (cd "$TMP/base" && tar xf -)
cp "$TOOLCHAIN" "$TMP/base/lean-toolchain"
start=$(date +%s)

# Fail closed before any build exists.
fixture nobuild; run_gate "$TMP/nobuild"; gate_rc=$?
expect "no build directory" "KERNEL RECHECK FAIL: no build directory"
build "$TMP/base" || { echo "KERNEL RECHECK SELF-TEST FAIL: the clean fixture does not build"; exit 1; }

# The clean fixture passes, with exactly its ten modules, and a stale result file from an earlier run does not count.
mkdir -p "$TMP/base/.lake/kernel-recheck"; echo "KR Proofs.Stale 1 1 0" > "$TMP/base/.lake/kernel-recheck/Proofs.Stale.kr"
run_gate "$TMP/base"; gate_rc=$?
if [ "$gate_rc" -ne 0 ] || [ "$(tail -n 1 "$TMP/gate.out")" != "KERNEL RECHECK OK: 10 modules" ]; then
  cat "$TMP/gate.out"; bad "clean fixture: expected 'KERNEL RECHECK OK: 10 modules' (exit $gate_rc)"
else
  for m in Impl Impl.Basic Spec Spec.Basic Proofs Proofs.Basic ImplZ ImplZ.Basic ProofsZ ProofsZ.Basic; do
    grep -qE "^KR ${m//./\\.} [0-9.]+ [0-9]+ 0$" "$TMP/gate.out" || bad "clean fixture: no 'KR $m ... 0' line"
  done
  echo "self-test clean fixture: $(tail -n 1 "$TMP/gate.out")"
fi
rm -rf "$TMP/base/.lake/kernel-recheck"

# Fail closed: a root without an .olean, sources newer than the build, a bad KR_JOBS.
fixture noroot; rm -f "$TMP/noroot/.lake/build/lib/lean/Proofs.olean"; run_gate "$TMP/noroot"; gate_rc=$?
expect "missing root .olean" "KERNEL RECHECK FAIL: root module Proofs has no \.olean"
fixture stale; echo 'def zzSpecLater : Nat := 2' >> "$TMP/stale/Spec/Basic.lean"; run_gate "$TMP/stale"; gate_rc=$?
expect "stale build" "KERNEL RECHECK FAIL: the build of Impl Spec Proofs ImplZ ProofsZ is not up to date"
KR_JOBS=0 bash "$SCRIPTS/kernel-recheck.sh" --lean-dir "$TMP/base" > "$TMP/gate.out" 2>&1; gate_rc=$?
expect "KR_JOBS=0" "KERNEL RECHECK FAIL: KR_JOBS must be a positive integer"

# The attacks. Each must build, and the gate must fail on the kernel's rejection of exactly the attack module.
attack() { # CASE MODULE THEOREM [BUILD-TARGET...]
  local c="$1" m="$2" t="$3"; shift 3
  fixture "$c" "$c"; build "$TMP/$c" "$@" || return
  run_gate "$TMP/$c"; gate_rc=$?
  expect "$c" "^KR ${m//./\\.} [0-9.]+ [0-9]+ 1$" "^REPLAY FAIL ${m//./\\.}: while replaying declaration '$t'" \
    "^\(kernel\) declaration type mismatch, '$t'" "KERNEL RECHECK FAIL: the kernel replay failed for 1 module\(s\): ${m//./\\.}$"
}
attack hole1 Proofs.ZZHole1 zzFalse        # set_option debug.skipKernelTC + run_tac
attack hole2 Proofs.ZZHole2 zzFalse2       # #eval addDeclCore (doCheck := false)
attack hole3 Proofs.ZZHole3 zzFalse3       # the option from a macro, its name built from strings
attack hole6 Proofs.ZZHole6 zzFalse6       # attribute [command_elab ...] on a plain def
attack hole7 Proofs.ZZHole7 zzFalse7       # -Ddebug.skipKernelTC=true from the lakefile, nothing in the source
attack root Proofs zzRootFalse             # the hole in the root module itself
attack holeO SpecTests.ZZOutThm zzOutFalse # unchecked SpecTests theorem used by a Proofs module
if [ -d "$TMP/holeO/.lake" ]; then
  grep -qE '^KR Proofs\.ZZUseOutThm [0-9.]+ [0-9]+ 0$' "$TMP/gate.out" || bad "holeO: the importing module Proofs.ZZUseOutThm should replay cleanly (its imports are trusted)"
  # The attack is real: replaying only the importing module passes.
  (cd "$TMP/holeO" && lake env lean --run "$REPLAY" check Proofs.ZZUseOutThm) > "$TMP/one.out" 2>&1 \
    && grep -q '^REPLAY OK Proofs.ZZUseOutThm: ' "$TMP/one.out" \
    || { cat "$TMP/one.out"; bad "holeO: replaying Proofs.ZZUseOutThm alone should pass"; }
fi
attack holeZ ProofsZ.ZZHoleZ zzFalseZ      # hole 1 in a module of the zeroize build's proofs
attack extra SpecTests.ZZExtra zzExtraFalse Impl Spec Proofs ImplZ ProofsZ SpecTests.ZZExtra   # built, outside the import closure
grep -q '^note: 1 built workspace module(s) outside the import closure of Impl Spec Proofs ImplZ ProofsZ, re-checked too: SpecTests.ZZExtra$' "$TMP/gate.out" \
  || bad "extra: the module outside the import closure was not named"

echo "self-test time: $(( $(date +%s) - start )) s"
[ "$st_fail" -eq 0 ] || { echo "KERNEL RECHECK SELF-TEST FAIL"; exit 1; }
echo "KERNEL RECHECK SELF-TEST OK: the clean fixture passes; no build directory, a missing root .olean, a stale build and KR_JOBS=0 fail; holes 1, 2, 3, 6, 7, a root-module hole, hole O (SpecTests module imported by Proofs), hole 1 in a ProofsZ module and a built module outside the closure each fail and are named"
