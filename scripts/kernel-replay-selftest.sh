#!/usr/bin/env bash
# Self-test of scripts/kernel-replay-ci.sh: injects each fault and fails unless the run fails with the expected
# "KERNEL REPLAY FAIL: ..." last line (the exit code alone is not accepted), at the expected point.
#
# Group `export` (needs lean/ built: scripts/lean-check.sh or `lake build Impl Spec Proofs ImplZ ProofsZ`):
#   pin-lean4export, pin-nanoda, pin-conron-archive, pin-conron, pin-rust   a flipped pin fails before any export or
#                       checker;
#   gate-mismatch       a root list that lacks one name of the axiom gate's keccak4 run fails on the comparison with the
#                       gate's input file, before any export (the file is made with scripts/check-axioms.sh if missing);
#   missing-root        an export without one root's declaration (the first name of headline-theorems-zeroize.txt that no
#                       other list names) fails before any checker, naming the root;
#   control-untampered  a "tampered" control that is a copy of the clean one is accepted by both checkers, so the run
#                       fails at the control, before the long checks.
# Group `olean` (needs no build of lean/; uses the fixture workspace of scripts/kernel-recheck.sh's self-test,
# scripts/lean/kernel-recheck-fixtures, built in a temporary directory):
#   pin-lean4lean       fails before lean4lean is built;
#   clean fixture       passes: its 10 targets, 5 of them roots that only import, so 5 lean4lean runs;
#   hole1 hole2 hole3 hole6 hole7 holeZ holeO extra   an unchecked false theorem (debug.skipKernelTC by option, macro,
#                       lakefile -D or command_elab, addDeclCore without check, in a ProofsZ module, in a SpecTests module a
#                       Proofs module imports, in a built module outside the import closure): lean4lean must reject
#                       exactly that module;
#   root                the unchecked theorem in the root module Proofs, which lean4lean cannot replay alone: the run must
#                       fail on the prefix module's constants.
# The last line is "KERNEL REPLAY SELF-TEST OK: ..." only if every case behaves.
# Usage: scripts/kernel-replay-selftest.sh [export] [olean]   (default: both)
set -uo pipefail
SCRIPTS="$(cd "$(dirname "$0")" && pwd)"
CI="$SCRIPTS/kernel-replay-ci.sh"
FIXTURES="$SCRIPTS/lean/kernel-recheck-fixtures"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
GROUPS_=("$@"); [ "${#GROUPS_[@]}" -gt 0 ] || GROUPS_=(export olean)
for g in "${GROUPS_[@]}"; do case "$g" in export|olean) ;; *) echo "usage: $0 [export] [olean]" >&2; exit 2 ;; esac; done
TMP="$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/kr-selftest.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
st_fail=0; n_cases=0
bad() { echo "SELF-TEST FAIL: $*"; st_fail=1; }
start=$SECONDS

# run NAME FAULT ARGS...: kernel-replay-ci.sh with KR_SELFTEST=FAULT (may be empty) into $TMP/NAME.out; sets $rc.
run() {
  local name="$1" fault="$2"; shift 2
  KR_WORK="$TMP/work" KR_SELFTEST="$fault" bash "$CI" "$@" > "$TMP/$name.out" 2>&1; rc=$?
  n_cases=$((n_cases + 1))
}
# expect_fail NAME LAST-LINE-REGEX [NEEDLE-REGEX...] [-- FORBIDDEN-REGEX...]: the run failed, its last line matches, every
# needle is in the output and no forbidden line is.
expect_fail() {
  local name="$1" last="$2" n forbid=0 ok=1; shift 2
  if [ "$rc" -eq 0 ] || ! tail -n 1 "$TMP/$name.out" | grep -qE -- "^KERNEL REPLAY FAIL: $last"; then
    tail -n 40 "$TMP/$name.out"; bad "$name: expected a last line /KERNEL REPLAY FAIL: $last/ (exit $rc)"; return
  fi
  for n in "$@"; do
    if [ "$n" = -- ]; then forbid=1; continue; fi
    if [ "$forbid" = 0 ]; then
      grep -qE -- "$n" "$TMP/$name.out" || { ok=0; bad "$name: the output lacks /$n/"; }
    else
      ! grep -qE -- "$n" "$TMP/$name.out" || { ok=0; bad "$name: the output has /$n/"; }
    fi
  done
  [ "$ok" = 1 ] || tail -n 40 "$TMP/$name.out"
  echo "self-test $name: $(tail -n 1 "$TMP/$name.out")"
}
NO_CHECKER='^=== step (export|control|nanoda|conron|full-control)'

for g in "${GROUPS_[@]}"; do
  if [ "$g" = export ]; then
    run pin-lean4export pin-lean4export
    expect_fail pin-lean4export "lean4export: cannot fetch the pinned commit [0-9a-f]{40} " -- "$NO_CHECKER"
    run pin-nanoda pin-nanoda
    expect_fail pin-nanoda "nanoda_lib: cannot fetch the pinned commit [0-9a-f]{40} " -- "$NO_CHECKER"
    run pin-conron-archive pin-conron-archive
    expect_fail pin-conron-archive "con-ron archive lean-4\.35\.0-linux\.tar\.zst: sha256 [0-9a-f]{64} does not match the pin [0-9a-f]{64}$" -- "$NO_CHECKER"
    run pin-conron pin-conron
    expect_fail pin-conron "con-ron: sha256 [0-9a-f]{64} does not match the pin [0-9a-f]{64}$" \
      "con-ron archive lean-4\.35\.0-linux\.tar\.zst: sha256 [0-9a-f]{64} matches the pin" -- "$NO_CHECKER"
    run pin-rust pin-rust
    expect_fail pin-rust "Rust: 'cargo [0-9.]+ .*' is not the pinned version [0-9.]+$" -- "$NO_CHECKER" '^=== step build-nanoda'
    gate="$SCRIPTS/../lean/.lake/axioms-check-keccak4-theorems-Impl.lean"
    if [ ! -f "$gate" ]; then
      "$SCRIPTS/check-axioms.sh" --list keccak4-theorems.txt --no-impl > "$TMP/gate.out" 2>&1 \
        || { cat "$TMP/gate.out"; bad "gate-mismatch: scripts/check-axioms.sh --list keccak4-theorems.txt --no-impl failed"; }
    fi
    run gate-mismatch gate-mismatch
    expect_fail gate-mismatch "the names of the run keccak4-theorems-Impl differ from those scripts/check-axioms\.sh checked " \
      "^> Proofs\." -- "$NO_CHECKER"
    run missing-root missing-root
    victim=$(sed -n 's/^self-test: deleted the declaration of \([^ ]*\) (line .*/\1/p' "$TMP/missing-root.out")
    expect_fail missing-root "the restricted export is incomplete or has another axiom$" \
      "^  missing root: ${victim//./\\.}$" "roots_missing=1 " -- '^=== step (export-control|control|nanoda|conron)'
    # The deleted root is a name of the zeroize build's list that no other list names.
    lean_dir="$SCRIPTS/../lean"
    if [ -z "$victim" ] || ! grep -qE "^${victim//./\\.}([[:space:]]|$)" "$lean_dir/headline-theorems-zeroize.txt" \
       || grep -qE "^${victim//./\\.}([[:space:]]|$)" "$lean_dir/headline-theorems.txt" "$lean_dir/keccak4-theorems.txt" "$lean_dir/fast-verify-theorems.txt"; then
      bad "missing-root: the deleted root '$victim' is not a name of headline-theorems-zeroize.txt alone"
    fi
    run control-untampered control-untampered
    expect_fail control-untampered "the control failed" "^NOT REJECTED control-tampered-nanoda: rc=0 " \
      "^NOT REJECTED control-tampered-conron: rc=0 " "^PASS control-clean-nanoda: " "^PASS control-clean-conron: " \
      -- '^=== step (nanoda|conron)-restricted'
  else
    run pin-lean4lean pin-lean4lean --olean
    expect_fail pin-lean4lean "lean4lean: cannot fetch the pinned commit [0-9a-f]{40} " -- '^=== step build-lean4lean'

    # The fixture workspace, built once; each attack is a copy with the attack's files laid over it.
    TOOLCHAIN="$SCRIPTS/../lean/lean-toolchain"
    mkdir -p "$TMP/base"
    (cd "$FIXTURES" && tar cf - --exclude ./attacks --exclude ./.lake .) | (cd "$TMP/base" && tar xf -)
    cp "$TOOLCHAIN" "$TMP/base/lean-toolchain"
    if ! (cd "$TMP/base" && lake build) > "$TMP/build.out" 2>&1; then
      cat "$TMP/build.out"; bad "the clean fixture does not build"
    else
      run clean "" --olean --lean-dir "$TMP/base"
      if [ "$rc" -ne 0 ] || [ "$(tail -n 1 "$TMP/clean.out")" != "KERNEL REPLAY OK" ] \
         || ! grep -qE '^lean4lean: 5 module runs, checked [0-9]+ declarations in total \(10 targets of scripts/kernel-recheck\.sh; 5 prefix modules' "$TMP/clean.out"; then
        tail -n 40 "$TMP/clean.out"; bad "clean fixture: expected 5 lean4lean runs over 10 targets and KERNEL REPLAY OK (exit $rc)"
      else
        echo "self-test clean fixture: $(grep '^lean4lean: 5 module runs' "$TMP/clean.out") / $(tail -n 1 "$TMP/clean.out")"
      fi
      # attack CASE MODULE [BUILD-TARGET...]: lean4lean must reject exactly MODULE.
      attack() {
        local c="$1" m="$2"; shift 2
        rm -rf "${TMP:?}/$c"; cp -a "$TMP/base" "$TMP/$c"; cp -R "$FIXTURES/attacks/$c/." "$TMP/$c/"
        if ! (cd "$TMP/$c" && lake build "$@") > "$TMP/build.out" 2>&1; then cat "$TMP/build.out"; bad "$c: the fixture does not build"; return; fi
        run "$c" "" --olean --lean-dir "$TMP/$c"
        expect_fail "$c" "lean4lean rejected or did not finish 1 module\(s\): ${m//./\\.} \(exit [1-9][0-9]*\)$" \
          "^L4 ${m//./\\.} [0-9.]+ [0-9]+ [1-9][0-9]* " "lean4lean found a problem in ${m//./\\.}"
        rm -rf "${TMP:?}/$c"
      }
      attack hole1 Proofs.ZZHole1
      attack hole2 Proofs.ZZHole2
      attack hole3 Proofs.ZZHole3
      attack hole6 Proofs.ZZHole6
      attack hole7 Proofs.ZZHole7
      attack holeZ ProofsZ.ZZHoleZ
      attack holeO SpecTests.ZZOutThm
      attack extra SpecTests.ZZExtra Impl Spec Proofs ImplZ ProofsZ SpecTests.ZZExtra
      # The root module itself: lean4lean cannot replay it alone, so the run must fail on its constants.
      rm -rf "$TMP/root"; cp -a "$TMP/base" "$TMP/root"; cp -R "$FIXTURES/attacks/root/." "$TMP/root/"
      if ! (cd "$TMP/root" && lake build) > "$TMP/build.out" 2>&1; then cat "$TMP/build.out"; bad "root: the fixture does not build"
      else
        run root "" --olean --lean-dir "$TMP/root"
        expect_fail root "module\(s\) that are a prefix of other modules declare constants, which lean4lean cannot replay alone: Proofs \([1-9][0-9]*\)$" \
          -- '^L4 '
      fi
    fi
  fi
done

echo "self-test time: $((SECONDS - start)) s, $n_cases runs"
[ "$st_fail" -eq 0 ] || { echo "KERNEL REPLAY SELF-TEST FAIL"; exit 1; }
echo "KERNEL REPLAY SELF-TEST OK: ${GROUPS_[*]}: every injected fault failed the run at the expected point ($n_cases runs)"
