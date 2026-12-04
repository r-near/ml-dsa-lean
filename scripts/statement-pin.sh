#!/usr/bin/env bash
# Statement pin: fails when the statement of a listed theorem changed, or a Spec/Proofs/ProofsZ definition that statement
# reaches.
#
# Why. The axiom gate and the environment scan check that each listed theorem is proved from the standard axioms; they do not
# look at WHAT it states. A pull request that weakens `Proofs.verify_prepared_44_exact` to `(never fails) ∧ True ∧ True`, or
# redefines a Spec function its statement uses, keeps the name, the module and the axioms, and passes every other gate.
#
# How. scripts/lean/StatementPin.lean dumps a canonical serialization of the kernel type of every name in
# lean/headline-theorems.txt, lean/keccak4-theorems.txt, lean/fast-verify-theorems.txt and the zeroize build's
# lean/headline-theorems-zeroize.txt, and of every Spec, Proofs, ProofsZ or SpecTests constant those types reach through
# definitions; scripts/statement_pin.py hashes it and compares the digests with lean/statement-pins.txt. A name in two lists
# (the zeroize list repeats the specification-only theorems of the default lists) is pinned once; a name listed twice in
# one list fails. A difference prints the theorem, what changed (the statement, or the definitions it reaches, by
# name) and the pretty-printed new statement, and fails. After review, `--update` rewrites the pin file; the diff of that
# file is part of the pull request.
# The dump (lean/.lake/statement-pin/dump.tsv) and its sha256 stamp are deleted before each run, and the stamp is written
# only when every pin matched, so scripts/check-api-theorems.py, which reads the dump, never reads one from an earlier run.
#
# --witness pins lean/witness-theorems.txt instead, against lean/statement-pins-witness.txt (its own work directory). Those
# theorems live in the Proofs.TopWitness* modules, which only scripts/witness-check.sh builds (about two hours), so PR CI does
# not run it and the witness pins are not committed yet: generate them with `--witness --update` after a witness build.
#
# Needs the Lean libraries built (scripts/lean-check.sh builds them first). The last line is `STATEMENT PIN OK: ...` only on
# success; callers accept that line, not the exit status alone.
# Usage: scripts/statement-pin.sh [--witness] [--update]
#        scripts/statement-pin.sh --self-test   fixture modules (compiled into a temporary tree): an unchanged statement, a
#                                               weakened one, a changed Spec definition, a theorem missing from the pins and
#                                               a pin missing from the lists, an unknown name, a stale dump, and a second
#                                               (zeroize) list: a name it shares with the first passes, a weakened ProofsZ
#                                               statement or a changed ProofsZ definition fails, a name twice in one list fails
set -uo pipefail
SCRIPTS="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPTS/../lean" || exit 1
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p .lake
# Module roots whose constants are pinned with their definitions, and roots whose constants are leaves (named only).
# ProofsZ (the zeroize build's proofs) is pinned like Proofs; ImplZ (its extraction) is a leaf like Impl.
DEEP='["Spec", "Proofs", "SpecTests", "ProofsZ"]'
LEAF='["Init", "Std", "Lean", "Lake", "Impl", "ImplZ", "Aeneas", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Cli"]'
BODY="$SCRIPTS/lean/StatementPin.lean"
LISTS=(headline-theorems.txt keccak4-theorems.txt fast-verify-theorems.txt headline-theorems-zeroize.txt)
PINS=statement-pins.txt
WORK=.lake/statement-pin
MODE=check
for a in "$@"; do
  case "$a" in
    --witness) LISTS=(witness-theorems.txt); PINS=statement-pins-witness.txt; WORK=.lake/statement-pin-witness ;;
    --update) MODE=update ;;
    --self-test) MODE=self-test ;;
    *) echo "usage: $0 [--witness] [--update] | --self-test" >&2; exit 2 ;;
  esac
done

# run_lean PREFIX DRIVER: `lake env lean DRIVER`, with the library directory PREFIX (a fixture tree) first on the search path.
run_lean() {
  if [ -z "$1" ]; then timeout 1800 lake env lean "$2"
  else LEAN_PATH="$1:$(lake env printenv LEAN_PATH)" timeout 1800 lean "$2"; fi
}

# pin MODE LISTDIR PINS WORK BODY PREFIX LIST...: one run (MODE check or update). Prints the gate's output; returns 0 only
# when the last line printed is `STATEMENT PIN OK` (check) or `PIN UPDATED` (update).
pin() {
  local mode="$1" listdir="$2" pins="$3" work="$4" body="$5" prefix="$6"; shift 6
  local names="$work/names.txt" dump="$work/dump.tsv" stamp="$work/dump.sha256" out="$work/lean.out" l rc imports
  rm -rf "$work" && mkdir -p "$work" || { echo "STATEMENT PIN FAIL: cannot reset $work"; return 1; }
  : > "$names"
  for l in "$@"; do
    [ -f "$listdir/$l" ] || { echo "STATEMENT PIN FAIL: theorem list $listdir/$l not found"; return 1; }
    # A name already taken from an earlier list is not repeated (the zeroize list repeats the specification-only theorems);
    # a name twice in this list stays twice, and statement_pin.py fails on it.
    grep -vE '^(import |#|[[:space:]]*$)' "$listdir/$l" | awk '{print $1}' | grep -vxF -f "$names" >> "$names.new"
    cat "$names.new" >> "$names"; rm -f "$names.new"
  done
  [ -s "$names" ] || { echo "STATEMENT PIN FAIL: the theorem lists ($*) name no theorem"; return 1; }
  imports="$(for l in "$@"; do grep -E '^import ' "$listdir/$l"; done | sort -u)"
  { echo 'import Lean'; echo "$imports"; cat "$body"; echo "#eval StatementPin.run \"$names\" \"$dump\" $DEEP $LEAF"; } > "$work/driver.lean"
  run_lean "$prefix" "$work/driver.lean" > "$out" 2>&1; rc=$?
  cat "$out"
  if [ "$rc" -ne 0 ] || ! grep -qx 'PIN DUMP OK' "$out" || grep -qE '(^|[^a-z])error:' "$out" || [ ! -s "$dump" ]; then
    echo "STATEMENT PIN FAIL: the Lean dump did not complete (lean exit $rc; its output must hold the line PIN DUMP OK and no error, and $dump must have been written by this run)"
    return 1
  fi
  if [ "$mode" = update ]; then
    python3 -I "$SCRIPTS/statement_pin.py" update "$dump" "$names" "$pins" "$stamp" > "$work/py.out" 2>&1; rc=$?
    cat "$work/py.out"
    [ "$rc" -eq 0 ] && tail -n1 "$work/py.out" | grep -q '^PIN UPDATED: ' && return 0
    echo "STATEMENT PIN FAIL: the update did not complete"; return 1
  fi
  python3 -I "$SCRIPTS/statement_pin.py" check "$dump" "$names" "$pins" "$stamp" "$work/changed.txt" > "$work/py.out" 2>&1; rc=$?
  cat "$work/py.out"
  if [ "$rc" -eq 0 ] && tail -n1 "$work/py.out" | grep -q '^STATEMENT PIN OK: '; then return 0; fi
  rm -f "$stamp"
  # Show the new statement of each changed theorem: a second pass over those names only (paid only on a failure).
  if [ -s "$work/changed.txt" ]; then
    { echo 'import Lean'; echo "$imports"; cat "$body"; echo "#eval StatementPin.pp \"$work/changed.txt\" \"$work/pp.tsv\""; } > "$work/pp-driver.lean"
    if run_lean "$prefix" "$work/pp-driver.lean" > "$work/pp.out" 2>&1 && grep -qx 'PIN PP OK' "$work/pp.out"; then
      python3 -I "$SCRIPTS/statement_pin.py" show "$work/pp.tsv"
    else
      cat "$work/pp.out"; echo "(could not pretty-print the changed statements)"
    fi
  fi
  echo "STATEMENT PIN FAIL: $(grep -c '^PIN FAIL' "$work/py.out") difference(s) from $pins; if the change is intended, review it and rerun with --update"
  return 1
}

self_test() {
  local fx lp rc=0 out
  fx="$(mktemp -d)" || return 1
  trap 'rm -rf "$fx"' EXIT
  mkdir -p "$fx/src/Spec" "$fx/src/Proofs" "$fx/src/ProofsZ" "$fx/lib/Spec" "$fx/lib/Proofs" "$fx/lib/ProofsZ" "$fx/lists"
  lp="$(lake env printenv LEAN_PATH)" || { echo "STATEMENT PIN SELF-TEST FAIL: lake env failed"; return 1; }
  # build SPEC PROOFS [PROOFSZ]: write the fixture modules Spec.ZZPin and Proofs.ZZPin (and ProofsZ.ZZPin, a module of the
  # zeroize build's proofs) and compile them into the fixture library.
  build() {
    printf '%s\n' "$1" > "$fx/src/Spec/ZZPin.lean"; printf '%s\n' "$2" > "$fx/src/Proofs/ZZPin.lean"
    rm -f "$fx"/lib/Spec/ZZPin.* "$fx"/lib/Proofs/ZZPin.* "$fx"/lib/ProofsZ/ZZPin.*
    LEAN_PATH="$fx/lib:$lp" lean -R "$fx/src" -o "$fx/lib/Spec/ZZPin.olean" "$fx/src/Spec/ZZPin.lean" > "$fx/build.out" 2>&1 &&
      LEAN_PATH="$fx/lib:$lp" lean -R "$fx/src" -o "$fx/lib/Proofs/ZZPin.olean" "$fx/src/Proofs/ZZPin.lean" >> "$fx/build.out" 2>&1 ||
      { cat "$fx/build.out"; echo "STATEMENT PIN SELF-TEST FAIL: could not compile the fixture modules"; exit 1; }
    if [ -n "${3:-}" ]; then
      printf '%s\n' "$3" > "$fx/src/ProofsZ/ZZPin.lean"
      LEAN_PATH="$fx/lib:$lp" lean -R "$fx/src" -o "$fx/lib/ProofsZ/ZZPin.olean" "$fx/src/ProofsZ/ZZPin.lean" >> "$fx/build.out" 2>&1 ||
        { cat "$fx/build.out"; echo "STATEMENT PIN SELF-TEST FAIL: could not compile the fixture module ProofsZ.ZZPin"; exit 1; }
    fi
  }
  list() { printf 'import Proofs.ZZPin\n'; printf '%s\n' "$@"; }
  listz() { printf 'import ProofsZ.ZZPin\n'; printf '%s\n' "$@"; }
  # expect NAME OK|FAIL NEEDLE... -- MODE LIST-FILES BODY: one run of pin on the fixture (LIST-FILES: one or more list files,
  # separated by spaces); the last line must be the verdict and the output must contain every needle.
  expect() {
    local name="$1" want="$2" needles=() n
    shift 2
    while [ "$1" != -- ]; do needles+=("$1"); shift; done
    shift
    # shellcheck disable=SC2086 # LIST-FILES is a space-separated list of file names
    out="$(pin "$1" "$fx/lists" "$fx/pins.txt" "$fx/work" "$3" "$fx/lib" $2 2>&1)"
    local last; last="$(printf '%s\n' "$out" | tail -n1)"
    case "$want" in
      OK) [[ "$last" == "STATEMENT PIN OK: "* || "$last" == "PIN UPDATED: "* ]] || { printf '%s\n' "$out" | tail -15; echo "STATEMENT PIN SELF-TEST FAIL: $name: expected success, last line: $last"; rc=1; return; } ;;
      FAIL) [[ "$last" == "STATEMENT PIN FAIL: "* ]] || { printf '%s\n' "$out" | tail -15; echo "STATEMENT PIN SELF-TEST FAIL: $name: expected a failure, last line: $last"; rc=1; return; } ;;
    esac
    for n in ${needles[@]+"${needles[@]}"}; do
      printf '%s\n' "$out" | grep -qF -- "$n" || { printf '%s\n' "$out" | tail -15; echo "STATEMENT PIN SELF-TEST FAIL: $name: the output does not contain: $n"; rc=1; }
    done
    echo "statement-pin self-test: $name: $last"
  }
  local spec1='def zzSpecF (n : Nat) : Nat := n + 1
def zzSpecG (n : Nat) : Nat := n'
  local proofs1='import Spec.ZZPin
theorem zzPinA (n : Nat) : zzSpecF n = n + 1 := rfl
theorem zzPinB (n : Nat) : zzSpecG n = n := rfl
theorem zzPinC : True := trivial'
  build "$spec1" "$proofs1"
  list zzPinA zzPinB > "$fx/lists/zz.txt"
  expect "update" OK "PIN UPDATED: 2 theorems and 2 closure constants" -- update zz.txt "$BODY"
  expect "unchanged" OK -- check zz.txt "$BODY"
  [ -s "$fx/work/dump.sha256" ] || { echo "STATEMENT PIN SELF-TEST FAIL: a passing run wrote no stamp"; rc=1; }
  # A weakened statement: the same name, now stating True.
  build "$spec1" "${proofs1/theorem zzPinA (n : Nat) : zzSpecF n = n + 1 := rfl/theorem zzPinA (n : Nat) : True := trivial}"
  expect "weakened statement" FAIL "PIN FAIL: zzPinA: STATEMENT changed" "--- new statement of zzPinA:" "∀ (n : Nat), True" -- check zz.txt "$BODY"
  [ -e "$fx/work/dump.sha256" ] && { echo "STATEMENT PIN SELF-TEST FAIL: a failing run left a stamp"; rc=1; }
  # A changed Spec definition under an unchanged statement.
  build "${spec1/n + 1/1 + n}" "${proofs1/zzSpecF n = n + 1 := rfl/zzSpecF n = n + 1 := Nat.add_comm 1 n}"
  expect "changed Spec definition" FAIL "PIN FAIL: zzPinA: a Spec/Proofs definition the statement uses changed (changed: zzSpecF)" -- check zz.txt "$BODY"
  build "$spec1" "$proofs1"
  list zzPinA zzPinB zzPinC > "$fx/lists/zz.txt"
  expect "listed but not pinned" FAIL "PIN FAIL: zzPinC: in the theorem lists but not pinned" -- check zz.txt "$BODY"
  list zzPinA > "$fx/lists/zz.txt"
  expect "pinned but not listed" FAIL "PIN FAIL: zzPinB: pinned but not in the theorem lists" -- check zz.txt "$BODY"
  list zzPinA zzPinB zzPinMissing > "$fx/lists/zz.txt"
  expect "unknown name" FAIL "PIN FAIL: unknown constant zzPinMissing" "the Lean dump did not complete" -- check zz.txt "$BODY"
  # A stale dump: a passing run leaves a dump and a stamp; a run whose Lean step writes nothing (a body that does nothing,
  # then one that only prints the OK line) must fail and must not leave the stamp behind.
  list zzPinA zzPinB > "$fx/lists/zz.txt"
  expect "unchanged again" OK -- check zz.txt "$BODY"
  [ -s "$fx/work/dump.tsv" ] && [ -s "$fx/work/dump.sha256" ] || { echo "STATEMENT PIN SELF-TEST FAIL: no dump to go stale"; rc=1; }
  printf 'namespace StatementPin\ndef run (_ _ : String) (_ _ : List String) : Lean.CoreM Unit := pure ()\nend StatementPin\n' > "$fx/quiet.lean"
  expect "stale dump, silent Lean step" FAIL "the Lean dump did not complete" -- check zz.txt "$fx/quiet.lean"
  printf 'namespace StatementPin\ndef run (_ _ : String) (_ _ : List String) : Lean.CoreM Unit := IO.println "PIN DUMP OK"\nend StatementPin\n' > "$fx/liar.lean"
  expect "stale dump, Lean step claims OK" FAIL "the Lean dump did not complete" -- check zz.txt "$fx/liar.lean"
  [ -e "$fx/work/dump.tsv" ] || [ -e "$fx/work/dump.sha256" ] && { echo "STATEMENT PIN SELF-TEST FAIL: a stale dump or stamp survived a run"; rc=1; }
  # A second list, as lean/headline-theorems-zeroize.txt: its ProofsZ module is pinned deep like Proofs, and a name it shares
  # with the first list (zzPinA, as the zeroize list repeats the specification-only theorems) is pinned once.
  local proofsz1='import Proofs.ZZPin
def zzZDef (n : Nat) : Nat := zzSpecF n
theorem zzZPinA (n : Nat) : zzZDef n = n + 1 := rfl'
  build "$spec1" "$proofs1" "$proofsz1"
  list zzPinA zzPinB > "$fx/lists/zz.txt"
  listz zzPinA zzZPinA > "$fx/lists/zzz.txt"
  expect "two lists, update" OK "PIN UPDATED: 3 theorems and 3 closure constants" -- update "zz.txt zzz.txt" "$BODY"
  expect "two lists, unchanged" OK -- check "zz.txt zzz.txt" "$BODY"
  build "$spec1" "$proofs1" "${proofsz1/zzZDef n = n + 1 := rfl/zzZDef n = n + 1 ∨ True := Or.inl rfl}"
  expect "weakened zeroize statement" FAIL "PIN FAIL: zzZPinA: STATEMENT changed" "--- new statement of zzZPinA:" -- check "zz.txt zzz.txt" "$BODY"
  build "$spec1" "$proofs1" "${proofsz1/:= zzSpecF n/:= zzSpecF n + 0}"
  expect "changed ProofsZ definition" FAIL "PIN FAIL: zzZPinA: a Spec/Proofs definition the statement uses changed (changed: zzZDef)" -- check "zz.txt zzz.txt" "$BODY"
  build "$spec1" "$proofs1" "$proofsz1"
  listz zzPinA zzZPinA zzZPinA > "$fx/lists/zzz.txt"
  expect "a name twice in one list" FAIL "listed twice ['zzZPinA']" -- check "zz.txt zzz.txt" "$BODY"
  rm -rf "$fx"; trap - EXIT
  [ "$rc" -eq 0 ] || { echo "STATEMENT PIN SELF-TEST FAIL"; return 1; }
  echo "STATEMENT PIN SELF-TEST OK: unchanged passes; a weakened statement, a changed Spec definition, a theorem missing from the pins, a pin missing from the lists, an unknown name and a stale dump each fail for their own reason; with a second (zeroize) list a shared name passes, and a weakened ProofsZ statement, a changed ProofsZ definition and a name twice in one list fail"
}

case "$MODE" in
  self-test) self_test; exit $? ;;
  *) pin "$MODE" . "$PINS" "$WORK" "$BODY" "" "${LISTS[@]}"; exit $? ;;
esac
