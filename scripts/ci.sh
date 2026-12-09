#!/usr/bin/env bash
# Check script for the Rust crate (no GitHub Actions). Run it on a Linux x86_64 machine with rustup:
#
#   bash scripts/ci.sh
#
# (the whole run takes tens of minutes on a cold build cache. A warm cache, for example from a compiler wrapper that
# shares compiled crates, makes the build steps finish in seconds, so a short step time is not evidence that a step did
# nothing.)
#
# Usage: scripts/ci.sh [--lean] [--fuzz-secs N] [--only step[,step...]] [--strict]
#   --lean         also run scripts/lean-check.sh (the Lean done-gate; slow, heavy, off by default)
#   --fuzz-secs N  seconds per fuzz target for the smoke runs (default 60)
#   --only a,b     run only the named steps; an unknown step name is an error (exit 2), and a run in which no step ran
#                  fails
#   --strict       a SKIP (missing tool or toolchain that cannot be installed) counts as a failure
#
# Steps run one after another and never stop at the first failure; every step prints a STEP-RESULT line and the
# last lines are a summary table plus "CI SUMMARY: ...". Exit status is 0 only if no step failed (and, with
# --strict, none was skipped).
#
# Steps: test-default, test-zeroize, test-zeroize-release, test-stack-clear, test-avx2, avx2-inlining, thumbv7em, msrv-1.86,
# nearcore-build, nearcore-test, nearcore-test-avx2, nearcore-test-zeroize, nearcore-test-stack-clear, wasm32, wasm32-zeroize,
# diff-awslc, fuzz-<target> (one per target in fuzz/fuzz_targets), deny, lockfiles, extract-hash, axiom-gate-selftest,
# no-decls-text, cfg-inventory, cfg-expanded, cfg-expanded-selftest, stack-clear-inventory, manifest-policy, release-path-selftest,
# lake-config, xspec-sync, spec-trailer, spec-trailer-selftest, readme-counts, assurance-counts, ct-sweep-claim, ci-selftest,
# feature-independence (with --lean), lean.
# Only with --only (weekly, .github/workflows/stack-clear.yml): stack-clear-static, stack-clear-lone, stack-clear-sweep.
#
# The stack-clear steps (feature `zeroize`: the stack region of each secret-handling api call is cleared after it;
# src/api_cleared.rs, tools/stack/clear/README.md):
#   test-stack-clear    the needle-free residue scan, tests/zeroize_stack.rs, for all 24 wrapped functions, in six builds
#                         (dev; opt-level 1 as a package override and for the whole profile; opt-level 0 without debug
#                         assertions; release; release with fat LTO and one codegen unit), through tools/stack/clear/sweep.sh. A
#                         build fails unless all 24 rows are OK: no nonzero byte in the region the uncleared call used (below
#                         its top 64 bytes) after the cleared call, and at least MARGIN of slack. Linux and macOS arm64.
#   nearcore-test-stack-clear  the same scan under nearcore's release profile and x86_64 flags, without and with AVX2 (1.95.0).
#   stack-clear-inventory  no Rust: every pub fn of src/api.rs is wrapped or re-exported as public-only, as classified, the
#                         wrapper adds no computation (tools/stack/clear/inventory.py), and the bound table in src/api_cleared.rs
#                         is the one derived from tools/stack/clear/depths.tsv (derive-bounds.py --check).
#   stack-clear-static  (Linux, nightly) the static walk of the stackbin in 5 profiles x 2 targets: each clearing frame covers
#                         the walked depth with MARGIN to spare, and the walk is sound (tools/stack/clear/static-bound.sh).
#   stack-clear-lone    (Linux, nightly) the same for 48 fat-LTO binaries that link one wrapper each (lone.sh).
#   stack-clear-sweep   the scan over every cell of tools/stack/clear/sweep.sh (codegen units 1 to 256, incremental, thin and
#                         fat LTO, opt-level s and z, x86-64-v3, nearcore's profile, the walk's nightly).
#
# The repository checks below run in the `repo-checks` job of .github/workflows/ci.yml. Each new-style gate prints one final
# "<GATE> OK: ..." line, and its step passes only when the command exits 0 AND that line is the last one (gate_ok below), so a
# gate that exits 0 without saying OK fails. cfg-expanded and cfg-expanded-selftest need the extraction's Rust nightly with
# the riscv32imac/riscv64imac/x86_64-linux targets (the gate prints the exact `rustup` line when they are missing); the others
# need no Rust and no Lean (python3 >= 3.11 for tomllib):
#   lockfiles             every separate workspace's Cargo.lock (bench/, crosscheck/, fuzz/, ...) records the root package version
#                         (scripts/check-lockfiles.py; a release PR fails it until `scripts/check-lockfiles.py --fix` is pushed).
#   extract-hash          fails if the extraction inputs (every file under src/, Cargo.toml with its package version normalized
#                         to 0.0.0 so a release bump does not count, the roots, the tool pins), any file
#                         under lean/Impl (recursively) or scripts/extract-roots.txt no longer match what
#                         lean/Impl/extract-report.json recorded at the last extraction (and the same for the zeroize build:
#                         lean/ImplZ, scripts/extract-roots-zeroize.txt), or if there is a symlink in them
#                         (scripts/extract_hash.py; the thorough check, re-running the extraction into an empty directory
#                         and comparing every file, is in the `lean` job of .github/workflows/ci.yml).
#   axiom-gate-selftest   runs scripts/check-axioms.sh on a missing, an empty and a comment-only list and fails unless it
#                         exits 1 with "AXIOM GATE FAIL", so the gate cannot silently pass on no declarations.
#   no-decls-text         a Lean-free pre-filter (scripts/check-no-decls.sh --prefilter): the regex scan of scripts/no_decls_text.py
#                         over lean/Impl, lean/Spec, lean/Proofs, lean/ImplZ, lean/ProofsZ and their roots (comments and
#                         strings removed) for axiom, opaque,
#                         sorry, admit, native_decide, implemented_by, extern, partial, unsafe, initialize, run_cmd, addDecl, and
#                         its self-test. It is blind to meta code, macros and options; the real checks run in the `lean` step
#                         via scripts/lean-check.sh: the parse scan (Lean's parser over every source, TopWitness included,
#                         against allowlists) and the environment scan.
#   cfg-inventory         every #[cfg(..)], #[cfg_attr(..)] and cfg!(..) site in src/ against the justified whitelist
#                         scripts/cfg-inventory.txt (scripts/cfg_inventory.py): a new, removed or re-counted site fails, and so
#                         does a change to the text a cfg selects (the whitelist records a SHA-256 of each selected body with
#                         comments and whitespace dropped, so editing a `cfg(not(miri))` body, which the extraction never
#                         sees, fails) until a reviewer writes the new digest into the whitelist. Its self-test includes the
#                         audited mutation of the RISC-V `barrier_u64`. It binds the cfg-selected text only, not its callees.
#                         It is a hand-written lexer, so cfg-expanded below backs it with rustc's own expansion.
#   cfg-expanded          scripts/cfg_expanded_gate.py: rustc (the extraction nightly) macro-expands the crate under both
#                         extraction configurations (`--cfg miri`, dev, no features = lean/Impl; `--features zeroize` =
#                         lean/ImplZ) and 72 shipped ones (host, host+avx/avx2, riscv32, riscv64 x dev/release x Cargo's
#                         default features and every feature subset); each shipped configuration is compared with the
#                         extraction of its own build (the 32 with zeroize with the zeroize one), and every item whose
#                         expanded text differs from it is pinned in scripts/cfg-expanded-baseline.json (which also records
#                         both references and each configuration's), and a
#                         census with rustc's lexer requires every cfg src/ can test to be set both ways by the matrix or never
#                         shipped. A new, changed or vanished difference fails and prints both texts (`--record` after review).
#   cfg-expanded-selftest the attack trees of scripts/cfg-expanded/fixtures.py (the audit's lexer, item-end and macro holes,
#                         debug_assert!, an out-of-line `#[cfg] mod`, `default = [..]` changes, custom cfgs, ...): each must
#                         fail for its own reason and the clean trees must pass.
#   manifest-policy       scripts/check_package.py --manifest: Cargo.toml has `default = []`, only optional dependencies, no
#                         [target]/[build-dependencies]/[lints] tables, no build script or `links`, the default [lib], and no
#                         key outside an allowlist (the extraction uses no features, so a default feature would ship
#                         unextracted code; `default = ["avx2"]` changes no item, so only this check sees it).
#   release-path-selftest the self-tests of scripts/check_package.py (the package gate the release job runs before and after
#                         `cargo publish`) and scripts/require-ci-ok.sh (the release guard: nothing is published unless ci-ok
#                         passed on exactly that commit), against fixtures and a stubbed `gh`.
#   lake-config           scripts/check-lake-config.py and its self-test: lean/lakefile.toml keys against an allowlist
#                         (moreLeanArgs, weakLeanArgs, leanOptions, ... fail), no lean/lakefile.lean (Lake would prefer it),
#                         lean/lean-toolchain and every lake-manifest.json package against reviewed values, no toolchain
#                         override in .github/ or scripts/.
#   xspec-sync            scripts/xspec/sync-ours.sh: the vendored copy of the spec under xspec/ (the independent
#                         transcription's comparison input, assurance 1.7) is byte-identical to lean/Spec.
#   spec-trailer          on a pull request (SPEC_EVENT=pull_request, SPEC_BASE and SPEC_HEAD the base and head commits; the
#                         checkout needs the full history): if lean/statement-pins.txt (or lean/statement-pins-witness.txt) changed,
#                         a commit of the range must carry a trailer `Spec-Change: initial|tightening|weakening|refactor`, and no
#                         commit may carry another value (scripts/check-spec-trailer.sh; a `weakening` needs the maintainer's
#                         approval in review). With no range and any other event (a push to main, a local run) it passes as a
#                         no-op and says so; on a pull request a missing SPEC_BASE or SPEC_HEAD fails.
#   spec-trailer-selftest scripts/check-spec-trailer.sh --self-test, in temporary git repositories.
#   readme-counts         the theorem counts in README.md against the theorem lists (scripts/check-readme-counts.py).
#   assurance-counts      the counts of section 1 of docs/assurance.md (the size of each theorem list in its table, and the
#                         per-kind counts of the headline list "by name") against the lists (scripts/check-readme-counts.py
#                         --assurance, with its self-test).
#   ct-sweep-claim        docs/assurance.md and docs/limitations.md say that src/ has changed only in comments since the
#                         constant-time evidence at f0d1edb (the 4-way ExpandA: every cell's driver compared with b3a6444's,
#                         whose drivers carry the 481ad85 evidence, and the probes that reach changed code rerun):
#                         scripts/check-ct-sweep-claim.py compares src/ (comments and whitespace
#                         dropped) with the record checkct/results/expanda-x4-v2/src-code.json and requires the
#                         `<!-- ct-sweep-claim: COMMIT -->` marker of that record next to the sentence; then its self-test. A
#                         pull request that changes code in src/ fails it until the sweep evidence is redone (a new record)
#                         or the sentence is reworded.
#   ci-selftest           scripts/ci-selftest.sh: runs this script and scripts/lean-check.sh against stub gates and fails unless the
#                         feature-independence check ran exactly when it should have (never skipped by `--only lean`, a SKIP or a
#                         failure; not repeated after a pass), and unless the old unconditional flag is caught; then
#                         `checkct/compare_code.py --self-test` (a header-only or truncated disassembly, or one without the driver's
#                         entry points and probes, must be an error and never "COMPARE OK"), then the self-test of
#                         scripts/selftest_scope.py (which PR CI uses to decide whether the slow gate self-tests run).
# In PR CI, cfg-expanded-selftest and the statement-pin and no-decls self-tests inside scripts/lean-check.sh run only when the pull
# request changes a file they depend on (scripts/selftest_scope.py; scripts/lean-check.sh reads LEAN_CHECK_SKIP_SELFTESTS=1 and
# then says so in its final line); on pushes to main, in the weekly .github/workflows/lean.yml and in every local run they always run.
# lean (--lean only) runs scripts/lean-check.sh: besides the build, the axiom gates, the no-decls scans and the feature-independence
# gate, it runs the Lake config check, the statement pin (lean/statement-pins.txt: the kernel types of the listed theorems and the
# Spec/Proofs/ProofsZ definitions they reach, the zeroize list included), the API-theorem gate (every pub fn of src/api.rs appears
# in the kernel type of a theorem of the default lists, and every public function of the zeroize build's api, wrapper, re-export
# or shim, in the kernel type of a theorem of lean/headline-theorems-zeroize.txt) and their self-tests. The kernel re-check (scripts/kernel-recheck.sh) is not a step here: it runs weekly in
# .github/workflows/lean.yml.
# feature-independence (--lean only; needs the extraction tools of scripts/setup-tools.sh, no Lean) extracts the crate a second
# time under `-C target-feature=+avx,+avx2` and diffs the generated Lean against lean/Impl, failing on any difference outside
# a whitelist that is empty (scripts/check-feature-independence.sh). SKIP when the tools are missing.
#
# NOTE: test-zeroize skips the stack_residue_attempt_* scans, which fail at opt-level 0. test-zeroize runs the zeroize
# feature's tests in the dev profile (opt-level 0) without the 12 scans of a piece of a Sign attempt called directly, which no
# stack-clearing api wrapper covers (`sign::attempt`: accepted, rejected early and rejected late; and `sample_in_ball`'s sign
# bits; for 44/65/87), and with the other 15 scans (keygen, pk_from_sk, signing_key, sign and sign_prepared, through the api
# wrappers), which pass since the api clears its stack; the drop and SHAKE wipe tests run too. test-zeroize-release and
# nearcore-test-zeroize run the full suite, all 27 scans, in release. Counts on a Linux x86_64 machine (rustc 1.99.1): at
# opt-level 0, 19 of the 31 tests pass and the 12 attempt scans fail (the 9 `sign::attempt` ones in three runs each); at dev
# opt-level 1, 28 of 31 pass: the 3 `sample_in_ball` scans find h, the u64 built from the sign bits, in a stack slot the
# register allocator gives it (Z-1); in release and under nearcore's profile (1.95.0) all 31 pass. Reproducer:
# cargo test --features zeroize --test zeroize stack_residue
#
# "nearcore-*" steps reproduce nearcore's release build as read at nearcore cd5a94457: toolchain 1.95.0
# (rust-toolchain.toml), [profile.release] overflow-checks = true, panic = "abort", lto = "fat", codegen-units = 1
# (Cargo.toml), and the x86_64 rustflags of .cargo/config.toml (below). The build runs with panic = abort. The test
# harness needs unwinding, so cargo ignores `panic` for test targets (Cargo book, profile `panic` setting: tests,
# benches, build scripts and proc macros always unwind); the step output shows what happened.
set -uo pipefail
cd "$(dirname "$0")/.."

FUZZ_SECS=60
LEAN=0
STRICT=0
ONLY=""
while [ $# -gt 0 ]; do
  case "$1" in
    --lean) LEAN=1 ;;
    --strict) STRICT=1 ;;
    --fuzz-secs) shift; FUZZ_SECS="${1:?--fuzz-secs needs a number}" ;;
    --only) shift; ONLY=",${1:?--only needs a list},"  ;;
    -h|--help) awk '/^set -u/ {exit} NR > 1 {print}' "$0"; exit 0 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
  shift
done

# Known step names; --only must name only these (a typo must not turn the run into a silent no-op).
KNOWN_STEPS=(test-default test-zeroize test-zeroize-release test-stack-clear test-avx2 avx2-inlining thumbv7em msrv-1.86 nearcore-build
             nearcore-test nearcore-test-avx2 nearcore-test-zeroize nearcore-test-stack-clear wasm32 wasm32-zeroize diff-awslc deny lockfiles
             extract-hash axiom-gate-selftest no-decls-text cfg-inventory cfg-expanded cfg-expanded-selftest stack-clear-inventory
             manifest-policy release-path-selftest lake-config xspec-sync spec-trailer spec-trailer-selftest readme-counts assurance-counts
             ct-sweep-claim ci-selftest
             stack-clear-static stack-clear-lone stack-clear-sweep feature-independence lean)
for f in fuzz/fuzz_targets/*.rs; do KNOWN_STEPS+=("fuzz-$(basename "$f" .rs)"); done
if [ -n "$ONLY" ]; then
  IFS=',' read -r -a _only <<< "${ONLY#,}"
  for n in "${_only[@]}"; do
    [ -z "$n" ] && continue
    ok=0; for k in "${KNOWN_STEPS[@]}"; do [ "$k" = "$n" ] && ok=1; done
    if [ "$ok" -eq 0 ]; then
      echo "unknown step in --only: $n" >&2; echo "known steps: ${KNOWN_STEPS[*]}" >&2; exit 2
    fi
  done
fi

NEARCORE_TC="${NEARCORE_TC:-1.95.0}"
MSRV_TC="${MSRV_TC:-1.86.0}"
# From nearcore's .cargo/config.toml, section [target.'cfg(target_arch = "x86_64")'] at nearcore cd5a94457.
NEARCORE_RUSTFLAGS="-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y"
CI_TOOLS="${CI_TOOLS:-$HOME/.cache/ml-dsa-lean-ci/tools}"

NAMES=(); RESULTS=(); TIMES=(); ZEROIZE_SKIPPED=0
# 1 once the feature-independence step of THIS invocation has run and passed (a SKIP or a FAIL does not set it); step_lean tells
# scripts/lean-check.sh to leave out its own copy of the check only then.
FI_PASSED=0
want() { [ -z "$ONLY" ] || [[ "$ONLY" == *",$1,"* ]]; }
record() { NAMES+=("$1"); RESULTS+=("$2"); TIMES+=("$3"); echo "STEP-RESULT $1 $2 (${3}s)"; }

# gate_ok PREFIX CMD...: runs CMD and returns its exit status, except that an exit 0 whose last non-blank output line does not
# start with PREFIX is a failure (a gate must say OK, not only exit 0). Exit 77 (SKIP) passes through, so --strict fails it.
gate_ok() {
  local want="$1" log rc last; shift
  log="$(mktemp)"
  "$@" 2>&1 | tee "$log"; rc=${PIPESTATUS[0]}
  last="$(grep -v '^[[:space:]]*$' "$log" | tail -n 1)"; rm -f "$log"
  if [ "$rc" -eq 0 ] && [[ "$last" != "$want"* ]]; then echo "exit 0 without a final '$want' line"; return 1; fi
  return "$rc"
}

# run_step NAME CMD...  : runs CMD (a function or command), PASS iff it exits 0.
run_step() {
  local name="$1"; shift
  want "$name" || return 0
  echo; echo "=== STEP $name: $* ==="
  local t0=$SECONDS rc=0
  "$@" || rc=$?
  local dt=$((SECONDS - t0))
  case "$rc" in
    0) record "$name" PASS "$dt"; [ "$name" = feature-independence ] && FI_PASSED=1 ;;
    77) record "$name" SKIP "$dt" ;;
    *) echo "STEP $name FAILED with exit code $rc"; record "$name" FAIL "$dt" ;;
  esac
}

# cargo_retry_target TOOLCHAIN TARGET CMD...: runs CMD; if rustc reports E0463 (target not installed), installs the
# target once with rustup and retries.
cargo_retry_target() {
  local tc="$1" target="$2"; shift 2
  local log; log="$(mktemp)"
  "$@" 2>&1 | tee "$log"
  local rc=${PIPESTATUS[0]}
  if [ "$rc" -ne 0 ] && grep -q "E0463" "$log"; then
    echo "E0463: target $target is missing for toolchain $tc; installing it with rustup and retrying once"
    rustup target add --toolchain "$tc" "$target" || { rm -f "$log"; return 1; }
    "$@"; rc=$?
  fi
  rm -f "$log"
  return "$rc"
}

# need_toolchain TC: 0 if installed (or installed now), 77 (SKIP) otherwise.
need_toolchain() {
  rustup toolchain list | grep -q "^$1" && return 0
  echo "toolchain $1 not installed; trying rustup toolchain install $1 --profile minimal"
  rustup toolchain install "$1" --profile minimal && return 0
  echo "SKIP: toolchain $1 unavailable"; return 77
}

step_test_default() { cargo test; }
step_test_zeroize() {
  echo "NOTE: skipping the 12 stack_residue_attempt_* scans (they fail at opt-level 0, see the header of this script and Z-1 in docs/assurance.md); running the other 15 scans and the other tests"
  ZEROIZE_SKIPPED=1
  # `--skip` matches substrings of the full test path (ml_dsa_44::stack_residue_attempt_accepted, ...).
  cargo test --features zeroize -- --skip stack_residue_attempt_
}
step_test_zeroize_release() { cargo test --release --features zeroize; }
# The six builds of test-stack-clear (cells of tools/stack/clear/sweep.sh, which fails unless every cell has 24 OK rows).
STACK_CLEAR_PR_CELLS="dev o1 o1-all o0nd release release-fat"
step_test_stack_clear() { CELLS="$STACK_CLEAR_PR_CELLS" bash tools/stack/clear/sweep.sh; }
# The avx2 steps run the whole suite twice: with the `avx2` feature (a deprecated no-op: it changes no code) and with AVX2 target features (RUSTFLAGS="-C target-feature=+avx2"),
# which is what makes LLVM emit 256-bit code for the 4-way verify. ML_DSA_REQUIRE_AVX2=1 makes tests/fast_verify.rs fail unless
# the build has the AVX2 target feature (a build without it is also correct, so the note is not an error otherwise);
# GitHub-hosted x86_64 runners have AVX2.
step_test_avx2() {
  cargo test --features avx2 && \
    RUSTFLAGS="-C target-feature=+avx2" ML_DSA_REQUIRE_AVX2=1 cargo test
}
# The generated part of src/keccak4.rs is current; a build with AVX2 target features turns the 4-way permutation into
# 256-bit code (a scalar permutation is correct but 3x slower); a PERFORMANCE check, see the script header.
step_avx2_inlining() { python3 scripts/gen_keccak4_round.py --check && bash scripts/check-avx2-inlining.sh; }
step_thumbv7em() {
  cargo_retry_target "$(rustup show active-toolchain | awk '{print $1}')" thumbv7em-none-eabihf \
    cargo build --release --target thumbv7em-none-eabihf && \
    cargo build --release --target thumbv7em-none-eabihf --features zeroize
}
step_msrv() {
  need_toolchain "$MSRV_TC" || return $?
  # The library only: the dev-dependencies (git oracle, serde_json, ...) have their own, higher MSRV. The `avx2`
  # feature is why rust-version is 1.86 (safe #[target_feature] functions in the NTT dispatch), so build with it on and off.
  cargo "+$MSRV_TC" --version && \
  cargo "+$MSRV_TC" build --release && \
  cargo "+$MSRV_TC" build --release --features zeroize,avx2
}

nearcore_env() {
  # Runs "$@" with nearcore's release profile (as read at cd5a94457) and target features.
  env CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true CARGO_PROFILE_RELEASE_LTO=fat \
      CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 CARGO_PROFILE_RELEASE_PANIC=abort \
      RUSTFLAGS="$NEARCORE_RUSTFLAGS" "$@"
}
# nearcore_profile_check test|build [cargo args]: prints the profile cargo really uses for this crate's units under
# the nearcore settings (from cargo's unit graph, which also works when the build is already fresh; needs
# RUSTC_BOOTSTRAP for the unstable flag, only to read the plan) and fails unless overflow-checks is on and LTO is fat for
# every unit, and, for `build`, panic is abort. For `test` the units show panic=unwind: cargo ignores
# `panic = "abort"` for test targets.
nearcore_profile_check() {
  local sub="$1"; shift
  local noexec=""; [ "$sub" = test ] && noexec="--no-run"
  RUSTC_BOOTSTRAP=1 nearcore_env cargo "+$NEARCORE_TC" "$sub" --release "$@" $noexec --unit-graph -Zunstable-options \
    | python3 -I -c '
import json, sys
sub = sys.argv[1]
g = json.load(sys.stdin)
seen, bad = set(), 0
for u in g["units"]:
    if "ml-dsa-lean" not in u["pkg_id"] or "-fuzz" in u["pkg_id"]:
        continue
    p, t = u["profile"], u["target"]
    k = (t["name"], u["mode"], p["name"], "opt=" + str(p["opt_level"]), "lto=" + str(p["lto"]),
         "cgu=" + str(p.get("codegen_units")), "overflow_checks=" + str(p["overflow_checks"]), "panic=" + p["panic"])
    if k in seen:
        continue
    seen.add(k)
    print("profile", *k)
    bad += (not p["overflow_checks"]) or p["lto"] != "fat" or (sub == "build" and p["panic"] != "abort")
print("profile units:", len(seen), "violations:", bad)
sys.exit(1 if bad or not seen else 0)
' "$sub"
}
# nearcore_target_features_check: nearcore's x86_64 target features must reach rustc. `--print cfg` through `cargo rustc`
# shows the cfg of the crate build, with RUSTFLAGS applied.
nearcore_target_features_check() {
  local cfg rc=0 f
  cfg="$(nearcore_env cargo "+$NEARCORE_TC" rustc --release --lib -- --print cfg)" || { echo "cargo rustc --print cfg failed"; return 1; }
  for f in sse4.2 bmi2 lzcnt movbe; do
    if grep -qx "target_feature=\"$f\"" <<<"$cfg"; then echo "target_feature=\"$f\" present"
    else echo "MISSING: target_feature=\"$f\" is not in rustc's cfg under the nearcore RUSTFLAGS"; rc=1; fi
  done
  return "$rc"
}
# nearcore_overflow_flag_check: after touching src/lib.rs (a fresh build prints no rustc line), the verbose build must
# show the crate's rustc invocation with `-C overflow-checks=on` and `-C panic=abort`.
nearcore_overflow_flag_check() {
  local log rc=0 line; log="$(mktemp)"
  touch src/lib.rs
  # --color never: with CARGO_TERM_COLOR=always (as in GitHub Actions) the "Running" line carries escape codes.
  nearcore_env cargo "+$NEARCORE_TC" build --release -v --color never 2>&1 | tee "$log"
  if [ "${PIPESTATUS[0]}" -ne 0 ]; then rm -f "$log"; return 1; fi
  line="$(grep -E "Running .*--crate-name ml_dsa_lean" "$log" | head -n 1)"
  rm -f "$log"
  if [ -z "$line" ]; then echo "no rustc line for ml_dsa_lean in the verbose build output"; return 1; fi
  case "$line" in *"-C overflow-checks=on"*) echo "rustc line has -C overflow-checks=on" ;; *) echo "MISSING: -C overflow-checks=on in the rustc line"; rc=1 ;; esac
  case "$line" in *"-C panic=abort"*) echo "rustc line has -C panic=abort" ;; *) echo "MISSING: -C panic=abort in the rustc line"; rc=1 ;; esac
  return "$rc"
}
step_nearcore_build() {
  need_toolchain "$NEARCORE_TC" || return $?
  nearcore_env cargo "+$NEARCORE_TC" --version || return 1
  nearcore_profile_check build || { echo "profile check failed"; return 1; }
  nearcore_target_features_check || return 1
  nearcore_overflow_flag_check || return 1
  nearcore_env cargo "+$NEARCORE_TC" build --release
}
step_nearcore_test() {
  need_toolchain "$NEARCORE_TC" || return $?
  nearcore_profile_check test || { echo "profile check failed"; return 1; }
  nearcore_env cargo "+$NEARCORE_TC" test --release
}
step_nearcore_test_avx2() {
  need_toolchain "$NEARCORE_TC" || return $?
  nearcore_profile_check test --features avx2 || { echo "profile check failed"; return 1; }
  # nearcore's flags plus +avx,+avx2: what an operator who builds nearcore for x86-64-v3 gets (nearcore's own flags have no AVX2).
  ML_DSA_REQUIRE_AVX2=1 NEARCORE_RUSTFLAGS="$NEARCORE_RUSTFLAGS -Ctarget-feature=+avx,+avx2" nearcore_env cargo "+$NEARCORE_TC" test --release --features avx2
}
step_nearcore_test_zeroize() {
  # The zeroize feature (tests/zeroize.rs, including all 27 stack-residue scans) under nearcore's release profile.
  need_toolchain "$NEARCORE_TC" || return $?
  nearcore_profile_check test --features zeroize --test zeroize || { echo "profile check failed"; return 1; }
  nearcore_env cargo "+$NEARCORE_TC" test --release --features zeroize --test zeroize
}
step_nearcore_test_stack_clear() {
  # tests/zeroize_stack.rs under nearcore's release profile and flags (sweep.sh cells `nearcore` and `nearcore-avx2`).
  need_toolchain "$NEARCORE_TC" || return $?
  NEARCORE_TC="$NEARCORE_TC" CELLS="nearcore nearcore-avx2" bash tools/stack/clear/sweep.sh
}
step_wasm32() {
  need_toolchain "$NEARCORE_TC" || return $?
  cargo_retry_target "$NEARCORE_TC" wasm32-unknown-unknown cargo "+$NEARCORE_TC" build --release --target wasm32-unknown-unknown
}
step_wasm32_zeroize() {
  need_toolchain "$NEARCORE_TC" || return $?
  cargo_retry_target "$NEARCORE_TC" wasm32-unknown-unknown cargo "+$NEARCORE_TC" build --release --target wasm32-unknown-unknown --features zeroize
}

fuzz_toolchain() {
  if [ -n "${FUZZ_TOOLCHAIN:-}" ]; then echo "$FUZZ_TOOLCHAIN"; return; fi
  rustup toolchain list | grep -o '^nightly[^ ]*' | sort | tail -1
}
step_fuzz() {
  local target="$1" tc; tc="$(fuzz_toolchain)"
  if ! cargo fuzz --version >/dev/null 2>&1; then echo "SKIP: cargo-fuzz is not installed"; return 77; fi
  if [ -z "$tc" ]; then echo "SKIP: no nightly toolchain installed"; return 77; fi
  # cargo-fuzz picks the wrong default target on some machines (it stops with "sanitizer is incompatible with statically
  # linked libc" and E0463 for musl), so pass the host triple explicitly.
  local host; host="$(rustc "+$tc" -vV | sed -n 's/^host: //p')"
  echo "cargo-fuzz: $(cargo fuzz --version); toolchain $tc; host $host; ${FUZZ_SECS}s on $target"
  # Seed corpus from the vendored ACVP vectors (fuzz/src/bin/gen_seeds.rs); corpus/ is git-ignored.
  if [ ! -d fuzz/corpus/"$target" ]; then
    (cd fuzz && cargo "+$tc" run --release --bin gen_seeds -- ../tests/data/acvp corpus) || return 1
  fi
  (cd fuzz && cargo "+$tc" fuzz run --target "$host" "$target" -- -max_total_time="$FUZZ_SECS" -rss_limit_mb=4096)
}
step_deny() {
  local denycmd=""
  if cargo deny --version >/dev/null 2>&1; then denycmd="cargo deny"
  elif [ -x "$CI_TOOLS/bin/cargo-deny" ]; then denycmd="$CI_TOOLS/bin/cargo-deny deny"
  else
    echo "cargo-deny not found; installing it from crates.io into $CI_TOOLS (nothing is published)"
    cargo install --locked cargo-deny --root "$CI_TOOLS" || { echo "SKIP: cargo-deny could not be installed"; return 77; }
    denycmd="$CI_TOOLS/bin/cargo-deny deny"
  fi
  # Fetches the RustSec advisory database (a public git repository); sends nothing about this project.
  $denycmd --version && $denycmd check
}
step_diff_awslc() {
  # Differential test against aws-lc-rs (tests/awslc_diff.rs; see its header). Release counts: the dev profile runs only
  # a smoke subset. On a disagreement the test fails and writes the failing inputs to target/awslc-diff-dump/.
  cargo test --release --test awslc_diff -- --nocapture || {
    echo "diff-awslc FAILED: ours and aws-lc-rs disagree, or the public API disagrees with the slice verdict; failing inputs are in target/awslc-diff-dump/"
    return 1
  }
}
step_lockfiles() { python3 -I scripts/check-lockfiles.py; }
step_extract_hash() { python3 -I scripts/extract_hash.py check; }
step_axiom_gate_selftest() {
  # The "no list / no declarations" cases exit before check-axioms.sh runs Lean, so this needs no Lean. The real list
  # is never touched; the temp lists live in a scratch directory.
  local tmp rc=0; tmp="$(mktemp -d)"
  printf '' > "$tmp/empty.txt"
  printf '# only comments, imports and blank lines\nimport Proofs.PartialAPI\n\n   \n' > "$tmp/no-decls.txt"
  expect_gate_fail "$tmp/missing.txt" "list file $tmp/missing.txt not found" || rc=1
  expect_gate_fail "$tmp/empty.txt" "list file $tmp/empty.txt names no declarations" || rc=1
  expect_gate_fail "$tmp/no-decls.txt" "list file $tmp/no-decls.txt names no declarations" || rc=1
  rm -rf "$tmp"
  [ "$rc" -eq 0 ] && echo "axiom gate self-test OK: a missing, an empty and a declaration-free list all fail the gate"
  return "$rc"
}
# expect_gate_fail LISTFILE MESSAGE: scripts/check-axioms.sh --list LISTFILE must exit 1 and print "AXIOM GATE FAIL: MESSAGE".
expect_gate_fail() {
  local out rc=0
  out="$(scripts/check-axioms.sh --list "$1" 2>&1)" || rc=$?
  if [ "$rc" -eq 1 ] && grep -qxF "AXIOM GATE FAIL: $2" <<<"$out"; then echo "ok: exit 1, \"AXIOM GATE FAIL: $2\""; return 0; fi
  echo "SELF-TEST FAIL: scripts/check-axioms.sh --list $1 exited $rc; wanted exit 1 with \"AXIOM GATE FAIL: $2\"; output:"
  printf '%s\n' "$out"
  return 1
}
step_no_decls_text() { gate_ok "NO-DECLS PREFILTER OK" scripts/check-no-decls.sh --prefilter; }
step_cfg_inventory() { python3 -I scripts/cfg_inventory.py; }
# CFG_GATE_SKIP would leave targets out (the gate then exits 77, never OK); a CI step never inherits it.
step_cfg_expanded() { (unset CFG_GATE_SKIP; gate_ok "CFG EXPANDED OK:" python3 -I scripts/cfg_expanded_gate.py); }
step_cfg_expanded_selftest() { (unset CFG_GATE_SKIP; gate_ok "CFG EXPANDED SELF-TEST OK:" python3 -I scripts/cfg_expanded_gate.py --self-test); }
step_manifest_policy() { gate_ok "MANIFEST POLICY OK:" python3 -I scripts/check_package.py --manifest; }
step_release_path_selftest() {
  gate_ok "PACKAGE GATE SELF-TEST OK" python3 -I scripts/check_package.py --self-test && \
    gate_ok "RELEASE GUARD SELF-TEST OK" bash scripts/require-ci-ok.sh --self-test
}
step_lake_config() {
  gate_ok "LAKE CONFIG OK:" python3 -I scripts/check-lake-config.py && \
    gate_ok "LAKE CONFIG SELF-TEST OK" python3 -I scripts/check-lake-config.py --self-test
}
step_xspec_sync() { gate_ok "vendored Spec is identical to lean/Spec" bash scripts/xspec/sync-ours.sh; }
step_spec_trailer() {
  if [ -z "${SPEC_BASE:-}" ] && [ -z "${SPEC_HEAD:-}" ] && [ "${SPEC_EVENT:-}" != pull_request ]; then
    echo "spec-trailer: no pull request range (SPEC_BASE and SPEC_HEAD unset, event '${SPEC_EVENT:-none}'), so nothing to check: passes as a no-op"
    return 0
  fi
  if [ -z "${SPEC_BASE:-}" ] || [ -z "${SPEC_HEAD:-}" ]; then
    echo "SPEC TRAILER FAIL: SPEC_BASE='${SPEC_BASE:-}' SPEC_HEAD='${SPEC_HEAD:-}': both are needed on a pull request"; return 1
  fi
  gate_ok "SPEC TRAILER OK:" bash scripts/check-spec-trailer.sh "$SPEC_BASE" "$SPEC_HEAD"
}
step_spec_trailer_selftest() { gate_ok "SPEC TRAILER SELF-TEST OK" bash scripts/check-spec-trailer.sh --self-test; }
step_stack_clear_inventory() { python3 -I tools/stack/clear/inventory.py && python3 -I tools/stack/clear/derive-bounds.py --check; }
# Weekly (only with --only): need Linux and the tools/stack nightly with rust-src, plus llvm-tools from the floating nightly.
step_stack_clear_static() { bash tools/stack/clear/static-bound.sh; }
step_stack_clear_lone() { bash tools/stack/clear/lone.sh; }
step_stack_clear_sweep() { need_toolchain "$NEARCORE_TC" || return $?; NEARCORE_TC="$NEARCORE_TC" bash tools/stack/clear/sweep.sh; }
step_readme_counts() { python3 -I scripts/check-readme-counts.py; }
step_assurance_counts() { gate_ok "ASSURANCE COUNTS OK:" python3 -I scripts/check-readme-counts.py --assurance; }
# The record of the latest constant-time evidence and the documents whose sentence it backs (see the header).
CT_SWEEP_RECORD=checkct/results/expanda-x4-v2/src-code.json
step_ct_sweep_claim() {
  gate_ok "CT SWEEP CLAIM OK:" python3 -I scripts/check-ct-sweep-claim.py --check --record-file "$CT_SWEEP_RECORD" \
      --docs docs/assurance.md docs/limitations.md && \
    gate_ok "CT SWEEP CLAIM SELF-TEST OK" python3 -I scripts/check-ct-sweep-claim.py --self-test
}
step_feature_independence() {
  if [ ! -x "${ML_DSA_TOOLS:-$HOME/hax-tools}/bin/cargo-hax" ]; then echo "SKIP: the extraction tools are not installed (scripts/setup-tools.sh)"; return 77; fi
  scripts/check-feature-independence.sh
}
# lean-check.sh runs the feature-independence gate itself unless told that this invocation already ran it. The flag is set only
# after the feature-independence step of this very invocation passed (FI_PASSED); with `--only lean`, with a SKIP, or after a
# failure it is not set, and any value inherited from the caller's environment is removed, so lean-check.sh runs the check.
# scripts/ci-selftest.sh runs this path against stub gates.
step_lean() {
  if [ "$FI_PASSED" -eq 1 ]; then
    ML_DSA_FEATURE_INDEPENDENCE_DONE=1 scripts/lean-check.sh
  else
    env -u ML_DSA_FEATURE_INDEPENDENCE_DONE scripts/lean-check.sh
  fi
}
step_ci_selftest() {
  bash scripts/ci-selftest.sh && python3 -I checkct/compare_code.py --self-test && \
    gate_ok "SELFTEST SCOPE SELF-TEST OK" python3 -I scripts/selftest_scope.py --self-test
}

run_step test-default step_test_default
run_step test-zeroize step_test_zeroize
run_step test-zeroize-release step_test_zeroize_release
run_step test-stack-clear step_test_stack_clear
run_step test-avx2 step_test_avx2
run_step avx2-inlining step_avx2_inlining
run_step thumbv7em step_thumbv7em
run_step msrv-1.86 step_msrv
run_step nearcore-build step_nearcore_build
run_step nearcore-test step_nearcore_test
run_step nearcore-test-avx2 step_nearcore_test_avx2
run_step nearcore-test-zeroize step_nearcore_test_zeroize
run_step nearcore-test-stack-clear step_nearcore_test_stack_clear
run_step wasm32 step_wasm32
run_step wasm32-zeroize step_wasm32_zeroize
for f in fuzz/fuzz_targets/*.rs; do
  t="$(basename "$f" .rs)"
  run_step "fuzz-$t" step_fuzz "$t"
done
run_step diff-awslc step_diff_awslc
run_step deny step_deny
run_step lockfiles step_lockfiles
run_step extract-hash step_extract_hash
run_step axiom-gate-selftest step_axiom_gate_selftest
run_step no-decls-text step_no_decls_text
run_step cfg-inventory step_cfg_inventory
run_step cfg-expanded step_cfg_expanded
run_step cfg-expanded-selftest step_cfg_expanded_selftest
run_step stack-clear-inventory step_stack_clear_inventory
run_step manifest-policy step_manifest_policy
run_step release-path-selftest step_release_path_selftest
run_step lake-config step_lake_config
run_step xspec-sync step_xspec_sync
run_step spec-trailer step_spec_trailer
run_step spec-trailer-selftest step_spec_trailer_selftest
run_step readme-counts step_readme_counts
run_step assurance-counts step_assurance_counts
run_step ct-sweep-claim step_ct_sweep_claim
run_step ci-selftest step_ci_selftest
# The weekly stack-clear checks run only when named (tens of minutes; .github/workflows/stack-clear.yml).
for w in stack-clear-static stack-clear-lone stack-clear-sweep; do
  if [[ "$ONLY" == *",$w,"* ]]; then run_step "$w" "step_${w//-/_}"; fi
done
if [ "$LEAN" -eq 1 ] || [[ "$ONLY" == *",feature-independence,"* ]]; then run_step feature-independence step_feature_independence; fi
if [ "$LEAN" -eq 1 ] || [[ "$ONLY" == *",lean,"* ]]; then run_step lean step_lean; fi

echo; echo "=== SUMMARY ==="
fail=0; skip=0; pass=0
for i in "${!NAMES[@]}"; do
  printf '%-28s %-5s %6ss\n' "${NAMES[$i]}" "${RESULTS[$i]}" "${TIMES[$i]}"
  case "${RESULTS[$i]}" in PASS) pass=$((pass+1)) ;; SKIP) skip=$((skip+1)) ;; *) fail=$((fail+1)) ;; esac
done
if [ "$STRICT" -eq 1 ] && [ "$skip" -gt 0 ]; then fail=$((fail+skip)); fi
if [ "$ZEROIZE_SKIPPED" -eq 1 ]; then
  echo "NOTE: skipping 12 of 27 stack_residue_* scans (the attempt scans) in test-zeroize (fail at opt-level 0, see the header of this script and Z-1 in docs/assurance.md); test-zeroize-release and nearcore-test-zeroize cover them in release"
fi
if [ "${#NAMES[@]}" -eq 0 ]; then
  echo "no step ran (--only matched nothing that was enabled)"; fail=$((fail+1))
fi
echo "CI SUMMARY: $pass passed, $fail failed, $skip skipped$( [ "$LEAN" -eq 0 ] && echo ' (Lean gate not run; pass --lean)')"
[ "$fail" -eq 0 ]
