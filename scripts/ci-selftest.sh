#!/usr/bin/env bash
# Self-test of the Lean path of scripts/ci.sh and scripts/lean-check.sh: did the feature-independence check run when it had to?
#
# Why. ci.sh used to pass ML_DSA_FEATURE_INDEPENDENCE_DONE=1 to lean-check.sh unconditionally, so `--lean --only lean` (which
# filters the feature-independence step out) skipped the check in both places and still reported all steps passed. The flag is now
# set only after the step passed in the same invocation. This script proves it, with the real ci.sh and the real lean-check.sh
# copied into a scratch tree whose other scripts are stubs that record when they run (no Lean, no Rust and no extraction tools
# are needed):
#   A  --strict --lean --only lean                          the check runs once, inside lean-check.sh
#   B  --strict --only feature-independence,lean            the check runs once, as its own step; lean-check.sh does not repeat it
#   C  the same, with the check failing                     the step fails, lean-check.sh runs the check again, the exit status is nonzero
#   D  the tools missing (the step SKIPs)                   lean-check.sh runs the check; with --strict the skip fails the run
#   E  a flag inherited from the caller's environment       is ignored: the check runs
#   F  lean-check.sh with a module argument                 says PARTIAL; without a flag a full run runs the check
#   G  a copy of ci.sh with the old unconditional flag      case A must fail on it (the self-test catches the bug it is about)
#   H  a gate of lean-check.sh that exits 0 without its OK line (stubbed statement-pin.sh)   lean-check.sh fails
#   I  LEAN_CHECK_SKIP_SELFTESTS: without it (or with any value but 1) the statement-pin and no-decls self-tests run; with 1
#      they do not, every gate still runs, and the final line is not the done-gate's plain "LEAN CHECK OK: "
# Usage: bash scripts/ci-selftest.sh   (exit 0 and a final "ci-selftest OK" line only if every case behaves)
set -uo pipefail
cd "$(dirname "$0")/.."
REPO="$PWD"
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
fails=0
note() { echo "ci-selftest: $*"; }
bad() { echo "ci-selftest FAIL: $*"; fails=$((fails + 1)); }

# mktree DIR CI_SH: a scratch tree with the real lean-check.sh, CI_SH as scripts/ci.sh and recording stubs for the rest.
mktree() {
  local d="$1" ci="$2" n
  mkdir -p "$d/scripts" "$d/lean" "$d/fuzz/fuzz_targets" "$d/home/.elan/bin" "$d/bin" "$d/tools/bin" "$d/notools"
  cp "$ci" "$d/scripts/ci.sh"
  cp "$REPO/scripts/lean-check.sh" "$d/scripts/lean-check.sh"
  for n in check-axioms.sh reachable-defs.sh check-zeroize-statements.sh; do
    printf '#!/usr/bin/env bash\necho "%s $*" >> "$CI_SELFTEST_REC"\nexit 0\n' "$n" > "$d/scripts/$n"
  done
  for n in cfg_inventory.py check-readme-counts.py gen-zeroize-eqs.py check-zeroize-headlines.py; do
    printf 'import os\nopen(os.environ["CI_SELFTEST_REC"], "a").write("%s\\n")\n' "$n" > "$d/scripts/$n"
  done
  # Gates whose final OK line lean-check.sh requires: the stub prints the line the real gate prints on success (NAME, the line
  # for a plain run, the line for --self-test).
  stub_sh() { printf '#!/usr/bin/env bash\necho "%s $*" >> "$CI_SELFTEST_REC"\nif [ "${1:-}" = --self-test ]; then echo "%s"; else echo "%s"; fi\n' "$1" "$3" "$2" > "$d/scripts/$1"; }
  stub_py() { printf 'import os, sys\nopen(os.environ["CI_SELFTEST_REC"], "a").write("%s " + " ".join(sys.argv[1:]) + "\\n")\nprint("%s" if sys.argv[1:] == ["--self-test"] else "%s")\n' "$1" "$3" "$2" > "$d/scripts/$1"; }
  stub_sh check-no-decls.sh "NO-DECLS GATE OK" "no-decls self-test OK (stub)"
  stub_sh statement-pin.sh "STATEMENT PIN OK: (stub)" "STATEMENT PIN SELF-TEST OK (stub)"
  stub_sh vacuity-witness-files.sh "VACUITY WITNESS FILES OK: (stub)" "VACUITY WITNESS FILES OK: (stub)"
  stub_sh vacuity-gate.sh "VACUITY GATE OK: (stub)" "VACUITY SELF-TEST OK: (stub)"
  stub_py check-api-theorems.py "API THEOREMS OK: (stub)" "API THEOREMS SELF-TEST OK (stub)"
  stub_py check-lake-config.py "LAKE CONFIG OK (stub)" "LAKE CONFIG SELF-TEST OK (stub)"
  # The check under test: records each run, and fails when FI_RC says so.
  printf '#!/usr/bin/env bash\necho "FI-RAN" >> "$CI_SELFTEST_REC"\nexit "${FI_RC:-0}"\n' > "$d/scripts/check-feature-independence.sh"
  # lake and timeout stubs (lean-check.sh puts $HOME/.elan/bin first on its PATH; macOS has no timeout).
  printf '#!/usr/bin/env bash\ncase "$1" in exe) exit 0 ;; build) echo "Build completed successfully (stub)"; exit 0 ;; esac\nexit 0\n' > "$d/home/.elan/bin/lake"
  printf '#!/usr/bin/env bash\nshift\nexec "$@"\n' > "$d/bin/timeout"
  printf '#!/usr/bin/env bash\nexit 0\n' > "$d/tools/bin/cargo-hax"
  chmod +x "$d"/scripts/*.sh "$d"/scripts/*.py "$d/home/.elan/bin/lake" "$d/bin/timeout" "$d/tools/bin/cargo-hax"
}

# run_in DIR ENV... -- CMD...: runs CMD in DIR with the recording file fresh; prints nothing, leaves DIR/out and DIR/rec.
run_in() {
  local d="$1"; shift
  local envs=()
  while [ "$1" != "--" ]; do envs+=("$1"); shift; done
  shift
  : > "$d/rec"
  # The self-test switch of lean-check.sh is never inherited from the caller (case I sets it explicitly).
  (cd "$d" && env -u LEAN_CHECK_SKIP_SELFTESTS "CI_SELFTEST_REC=$d/rec" "HOME=$d/home" "PATH=$d/bin:$PATH" "ML_DSA_TOOLS=$d/tools" ${envs[@]+"${envs[@]}"} "$@") > "$d/out" 2>&1
  return $?
}
fi_runs() { grep -c '^FI-RAN$' "$1/rec" || true; }

# case_a TREE: the lean step alone must run the check exactly once.
case_a() {
  local d="$1" rc=0 n
  run_in "$d" -- bash scripts/ci.sh --strict --lean --only lean || rc=$?
  n="$(fi_runs "$d")"
  [ "$rc" -eq 0 ] && [ "$n" -eq 1 ] && ! grep -q 'already checked' "$d/out" && grep -q 'CI SUMMARY: 1 passed, 0 failed, 0 skipped' "$d/out"
}

mktree "$T/real" "$REPO/scripts/ci.sh"

# A
if case_a "$T/real"; then note "A ok: --lean --only lean runs the feature-independence check (once, inside lean-check.sh)"
else bad "A: --lean --only lean did not run the feature-independence check exactly once (see below)"; cat "$T/real/out" | tail -8; fi

# B
rc=0; run_in "$T/real" -- bash scripts/ci.sh --strict --only feature-independence,lean || rc=$?
if [ "$rc" -eq 0 ] && [ "$(fi_runs "$T/real")" -eq 1 ] && grep -q 'already checked' "$T/real/out" \
   && grep -q 'CI SUMMARY: 2 passed, 0 failed, 0 skipped' "$T/real/out"; then
  note "B ok: with its own step the check runs once and lean-check.sh does not repeat it"
else bad "B: rc=$rc, check runs=$(fi_runs "$T/real")"; tail -8 "$T/real/out"; fi

# C
rc=0; run_in "$T/real" FI_RC=1 -- bash scripts/ci.sh --strict --only feature-independence,lean || rc=$?
if [ "$rc" -ne 0 ] && [ "$(fi_runs "$T/real")" -eq 2 ] && ! grep -q 'already checked' "$T/real/out"; then
  note "C ok: a failing step does not set the flag; lean-check.sh runs the check again; the run fails"
else bad "C: rc=$rc, check runs=$(fi_runs "$T/real") (want nonzero and 2)"; tail -8 "$T/real/out"; fi

# D
rc=0; run_in "$T/real" "ML_DSA_TOOLS=$T/real/notools" -- bash scripts/ci.sh --lean --only feature-independence,lean || rc=$?
if [ "$rc" -eq 0 ] && [ "$(fi_runs "$T/real")" -eq 1 ] && grep -q 'STEP-RESULT feature-independence SKIP' "$T/real/out" \
   && ! grep -q 'already checked' "$T/real/out"; then
  note "D ok: a skipped step does not set the flag; lean-check.sh runs the check"
else bad "D: rc=$rc, check runs=$(fi_runs "$T/real")"; tail -8 "$T/real/out"; fi
rc=0; run_in "$T/real" "ML_DSA_TOOLS=$T/real/notools" -- bash scripts/ci.sh --strict --lean --only feature-independence,lean || rc=$?
if [ "$rc" -ne 0 ] && [ "$(fi_runs "$T/real")" -eq 1 ]; then note "D ok: with --strict the skip fails the run"
else bad "D (strict): rc=$rc, check runs=$(fi_runs "$T/real")"; tail -8 "$T/real/out"; fi

# E
rc=0; run_in "$T/real" ML_DSA_FEATURE_INDEPENDENCE_DONE=1 -- bash scripts/ci.sh --strict --only lean || rc=$?
if [ "$rc" -eq 0 ] && [ "$(fi_runs "$T/real")" -eq 1 ]; then note "E ok: an inherited flag is ignored"
else bad "E: rc=$rc, check runs=$(fi_runs "$T/real")"; tail -8 "$T/real/out"; fi

# F
rc=0; run_in "$T/real" -- bash scripts/lean-check.sh Proofs.Something || rc=$?
if [ "$rc" -eq 0 ] && [ "$(fi_runs "$T/real")" -eq 0 ] && grep -q 'LEAN CHECK OK (PARTIAL' "$T/real/out"; then
  note "F ok: lean-check.sh with a module argument says PARTIAL"
else bad "F (module argument): rc=$rc"; tail -4 "$T/real/out"; fi
rc=0; run_in "$T/real" -- bash scripts/lean-check.sh || rc=$?
if [ "$rc" -eq 0 ] && [ "$(fi_runs "$T/real")" -eq 1 ] && grep -qx 'LEAN CHECK OK: ' "$T/real/out"; then
  note "F ok: a full lean-check.sh without the flag runs the check"
else bad "F (full run): rc=$rc, check runs=$(fi_runs "$T/real")"; tail -4 "$T/real/out"; fi

# H: a gate that exits 0 without its OK line (a stale or truncated run) must fail lean-check.sh.
cp "$T/real/scripts/statement-pin.sh" "$T/real/pin.ok"
printf '#!/usr/bin/env bash\necho "STATEMENT PIN FAIL: stub"\nexit 0\n' > "$T/real/scripts/statement-pin.sh"
rc=0; run_in "$T/real" -- bash scripts/lean-check.sh || rc=$?
if [ "$rc" -ne 0 ] && grep -q "LEAN CHECK FAIL: the last line of scripts/statement-pin.sh" "$T/real/out" && ! grep -q 'LEAN CHECK OK' "$T/real/out"; then
  note "H ok: lean-check.sh fails on a gate that exits 0 without its OK line"
else bad "H: rc=$rc"; tail -4 "$T/real/out"; fi
mv "$T/real/pin.ok" "$T/real/scripts/statement-pin.sh"

# I: the self-test switch of lean-check.sh (PR CI sets it when scripts/selftest_scope.py finds no relevant change).
selftests_run() { grep -cE '^(statement-pin\.sh|check-no-decls\.sh) --self-test$' "$1/rec" || true; }
gates_run() { grep -cE '^(statement-pin\.sh|check-no-decls\.sh) $' "$1/rec" || true; }
rc=0; run_in "$T/real" -- bash scripts/lean-check.sh || rc=$?
if [ "$rc" -eq 0 ] && [ "$(selftests_run "$T/real")" -eq 2 ] && grep -qx 'LEAN CHECK OK: ' "$T/real/out"; then
  note "I ok: without LEAN_CHECK_SKIP_SELFTESTS both self-tests run"
else bad "I (unset): rc=$rc, self-tests run=$(selftests_run "$T/real")"; tail -4 "$T/real/out"; fi
rc=0; run_in "$T/real" LEAN_CHECK_SKIP_SELFTESTS=true -- bash scripts/lean-check.sh || rc=$?
if [ "$rc" -eq 0 ] && [ "$(selftests_run "$T/real")" -eq 2 ] && grep -qx 'LEAN CHECK OK: ' "$T/real/out"; then
  note "I ok: LEAN_CHECK_SKIP_SELFTESTS=true (not 1) does not skip them"
else bad "I (true): rc=$rc, self-tests run=$(selftests_run "$T/real")"; tail -4 "$T/real/out"; fi
rc=0; run_in "$T/real" LEAN_CHECK_SKIP_SELFTESTS=1 -- bash scripts/lean-check.sh || rc=$?
if [ "$rc" -eq 0 ] && [ "$(selftests_run "$T/real")" -eq 0 ] && [ "$(gates_run "$T/real")" -eq 2 ] \
   && grep -q '^LEAN CHECK OK (SELF-TESTS NOT RUN: statement pin, no-decls;' "$T/real/out" && ! grep -qx 'LEAN CHECK OK: ' "$T/real/out"; then
  note "I ok: LEAN_CHECK_SKIP_SELFTESTS=1 skips both self-tests, runs both gates and says so in the final line"
else bad "I (1): rc=$rc, self-tests run=$(selftests_run "$T/real"), gates run=$(gates_run "$T/real")"; tail -4 "$T/real/out"; fi

# G: the old behaviour (an unconditional flag) must be caught by case A.
python3 -I - "$REPO/scripts/ci.sh" "$T/old-ci.sh" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
a = s.index('step_lean() {')
b = s.index('step_ci_selftest()')
s = s[:a] + 'step_lean() { ML_DSA_FEATURE_INDEPENDENCE_DONE=1 scripts/lean-check.sh; }\n' + s[b:]
open(sys.argv[2], 'w').write(s)
PY
mktree "$T/old" "$T/old-ci.sh"
if case_a "$T/old"; then bad "G: case A passed on a ci.sh with the unconditional flag, so the self-test cannot see the bug"
else note "G ok: case A fails on a ci.sh with the old unconditional flag"; fi

if [ "$fails" -eq 0 ]; then echo "ci-selftest OK"; exit 0; fi
echo "ci-selftest FAILED: $fails case(s)"; exit 1
