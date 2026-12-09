# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.3.1](https://github.com/r-near/ml-dsa-lean/compare/v0.3.0...v0.3.1) - 2026-12-09

### Other

- fix the no-flags timing state, rerun, and document build flags ([#24](https://github.com/r-near/ml-dsa-lean/pull/24))
- BENCHMARKS.md, ml-dsa-lean 0.3.0 against other ML-DSA libraries ([#22](https://github.com/r-near/ml-dsa-lean/pull/22))

No change to the code, the public API or any theorem statement. The changes are new checks, new witness theorems, CI jobs and
docs.

### Added

- **Witnesses for ML-DSA-65 and 87.** On one NIST ACVP sigGen vector per set (tcId 214 and 61), kernel-checked instances
  where `Spec.Verify` and `Spec.Verify_internal` return `some true` and `api.verify_NN`, `api.verify_internal_NN` return
  `ok true`, and, with one hint byte of the signature changed, `some false` / `ok false` at the `c̃` comparison; and where
  `api.pk_from_sk_NN` returns the vector's public key. For ML-DSA-44, `verify_internal_44` and `pk_from_sk_44` on the existing
  KeyGen/Sign input. The Rust results follow from the spec-to-Rust direction of the `*_exact` theorems, not from running the
  Rust. One input per set; KeyGen and Sign stay witnessed for ML-DSA-44 only, and `Exhausted` has no witness and cannot get
  one at kernel cost (`docs/assurance.md` section 1.6). `lean/witness-theorems.txt` now has 536 names.
- **Per-set witness jobs.** `scripts/witness-check.sh` takes the modules of one or more parameter sets
  (`Proofs.TopWitness44`, `65`, `87`) and checks only their blocks of the list. The weekly `witness-check` job of `lean.yml`
  is now a matrix of three jobs, one per set (cold in a 16 GB container: about 2 h 02 min, 1 h 57 min and 2 h 45 min).
- **`Spec-Change` trailer.** On pull requests, a change to `lean/statement-pins.txt` needs a commit with a trailer
  `Spec-Change: initial|tightening|weakening|refactor` (`scripts/check-spec-trailer.sh`, `scripts/ci.sh` steps
  `spec-trailer` and `spec-trailer-selftest`). A `weakening` needs the maintainer's explicit approval in review
  (`docs/assurance.md` section 1.8).
- **Vacuity gate.** On every pull request, `scripts/lean-check.sh` runs the inventory and conclusion probes over the four
  theorem lists, the zeroize build's included (935 names; `scripts/vacuity-gate.sh`, allowlist `scripts/vacuity-audit.trivial`,
  and its self-test). It fails on a new trivially true conclusion, a probe that runs out of budget, a name it cannot analyze, or
  a witness credit the witness list does not back. It also builds the hand-written witnesses
  `lean/Proofs/Vacuity/Outcomes.lean` and `MixedBounds.lean` and checks their axioms. 197 of the 332 statements with a
  hypothesis in the default lists, and 76 of the 199 in the zeroize list only, have a kernel-checked instance where all their
  hypotheses hold at once.
- **Independent kernel replay.** The `lean` job of `ci.yml` now runs `scripts/kernel-replay-ci.sh`. The 1,983 names the axiom
  gates check, both builds, with every dependency (28,180 declarations), are re-checked by nanoda 0.4.33, built from source at
  a pinned commit, and by con-ron `--verified` from the Lean v4.35.0 release, pinned by sha256. A tampered control must be
  rejected by both first. Pinned fetches fail closed.
- **New weekly jobs** in `lean.yml`, on the free runner, also on manual dispatch:
  - `kernel-replay-olean`: lean4lean replays every module of the kernel re-check's targets from its `.olean`, with the
    replay's fault injections;
  - `vacuity-weekly`: the automatic joint-hypothesis witnesses (the 218 names of `scripts/vacuity-expected-ok.txt` must be
    found again) and `PreparedKeys.lean`;
  - `mutants`: the proof mutation harness;
  - `xspec`: the xspec build and its axiom gate.
- **Proof mutation harness.** `scripts/mutants/` holds a manifest of 49 mutants of `lean/Impl`, `lean/ImplZ` and `lean/Spec`,
  a runner, and a classifier with a self-test and a fault test. The run on this tree: 25 strong kills, 24 weak, 0 survivors.

### Changed

- The weekly kernel re-check (`scripts/kernel-recheck.sh`) also builds and replays `Proofs.Vacuity.Outcomes` and
  `MixedBounds`, and `scripts/kernel-recheck.sh --targets` prints its target list.
- `scripts/check-no-decls.sh` excuses unbuilt modules per mode (default, `--all-built`, `--vacuity-built`), each by its own
  pattern with a self-test.

None of the new CI jobs or steps has run on GitHub yet; their times are container measurements and estimates.

## [0.3.0](https://github.com/r-near/ml-dsa-lean/compare/v0.2.2...v0.3.0) - 2026-12-05

No public API change. Outputs (keys, signatures, verdicts) are identical to 0.2.2.

### Changed

- `zeroize`: each of the 24 `api` functions that handle secret data now also clears the stack region its call used,
  before it returns (`zeroize::zeroize_stack`). This raises peak stack with the feature to about the clear size, for
  example 291 KB for `sign_87` and 438 KB for `signing_key_87`, and adds the cost of writing that many zeros per call.
  The feature now requires zeroize 1.9. ([#20](https://github.com/r-near/ml-dsa-lean/pull/20))
- `zeroize`: the feature-on build is now extracted to Lean and proved like the default build, including that each wipe
  leaves its buffer all zero. ([#20](https://github.com/r-near/ml-dsa-lean/pull/20))

### Fixed

- `zeroize`: with rustc 1.95 (LLVM 22.1), the wipe of `sample_in_ball`'s sign bits in 0.2.2 was deleted as a dead
  store. Every wipe now puts an optimization barrier between its proved assignment of zeros and zeroize's volatile
  writes, and a regression test covers this wipe. ([#20](https://github.com/r-near/ml-dsa-lean/pull/20))

### Performance

- KeyGen, `pk_from_sk` and the key half of Sign use the 4-way Keccak ExpandA that verify already used: on x86_64 with
  nearcore's flags, keygen 21-30% faster, `pk_from_sk` 27-34%, `signing_key` 31-51% and sign 7-13%.
  ([#21](https://github.com/r-near/ml-dsa-lean/pull/21))
- Verify does one Montgomery reduction per coefficient in its matrix-vector row, about 2-3% faster under nearcore's
  flags. ([#18](https://github.com/r-near/ml-dsa-lean/pull/18))

## [0.2.2](https://github.com/r-near/ml-dsa-lean/compare/v0.2.1...v0.2.2) - 2026-12-03

### Fixed

- wipe KeyGen and pk_from_sk secrets under zeroize; close cfg and no-decls gate lexer holes ([#14](https://github.com/r-near/ml-dsa-lean/pull/14))

## [0.2.1](https://github.com/r-near/ml-dsa-lean/compare/v0.2.0...v0.2.1) - 2026-11-12

No change to the code, the public API or any theorem statement. The changes under `src/` are doc comments.

### Changed

- API docs: `pk_from_sk_NN`, not `sk_is_well_formed_NN`, is the check to run on secret keys loaded from untrusted storage.
  `sk_is_well_formed_NN` checks the s₁ and s₂ ranges only, so a key with a corrupted ρ, tr or t₀ passes it; `pk_from_sk_NN`
  recomputes the public key and rejects inconsistent keys. The README says the same.
- API docs: the stack figures in `src/api.rs` are measured on this release (`tools/stack/run.sh`, x86_64 release): `verify_NN`
  64 / 90 / 132 KB, `verifying_key_NN` 50 / 74 / 111 KB, `sign_NN` 99 / 140 / 209 KB for ML-DSA-44 / 65 / 87.
- Docs: `docs/assurance.md` is a current-state document (what is proved, the trusted base, what is tested, what is not covered,
  and a command for each claim). The round-by-round history moved unchanged to `docs/assurance-history.md`.
- CI: the Lean proofs (`scripts/lean-check.sh`, after the re-extraction compared with `lean/Impl`) run as the `lean` job of
  `ci.yml` on every pull request and every push to `main`, on the free `ubuntu-latest` runner, and `ci-ok` needs it, so they
  are a required check. `scripts/lean-check.sh` takes its `lake build` timeout from `LEAN_BUILD_TIMEOUT` (default 7200 s, was 3000 s).
- CI: the non-vacuity witnesses (`scripts/witness-check.sh`) run weekly and on manual dispatch on `ubuntu-latest`
  (`lean.yml`). They are not a required check.
- Lean proofs: the heavy kernel evaluations are checked piece by piece, with theorem statements unchanged. In the default build,
  `Proofs.SampleS`, `Proofs.SkWellFormed` and `Proofs.Witnesses` check one `RejBoundedPoly` call or one η-block at a time, so
  no module peaks above 10.6 GB (it was 35.5 GB). In the witness modules, NTTs, long SHAKE absorptions, matrix rows and rounding
  steps are chained through intermediate values that the kernel re-derives, so the witness check fits in 16 GB (it needed
  about 46 GB).

## [0.2.0](https://github.com/r-near/ml-dsa-lean/compare/v0.1.0...v0.2.0) - 2026-11-10

This section is the net change since 0.1.0. The branch went through a run-time AVX2 dispatch for verify on the way (rounds 1 to 11 of
`docs/assurance-history.md`, section 0); the last round removed it, so none of it ships.

### Added

- `verify_NN`, `verify_internal_NN` and `verifying_key_NN` run a 4-way body (4-way Keccak-f[1600], SHAKE128 and ExpandA, with `tr = H(pk, 64)` in the spare
  fourth lane of the first groups) in every build. It is plain Rust, proved equal to the scalar verify on every input, divergence included, in Lean
  (`docs/assurance-history.md` section 1.9, `lean/keccak4-theorems.txt`, `lean/fast-verify-theorems.txt`); nothing selects it at run time and nothing is
  `cfg`'d: the public functions call it directly. One-shot verify for ML-DSA-44 / 65 / 87 takes 38.6 / 57.9 / 96.2 µs under nearcore's current flags (no AVX2) against
  52.5 / 88.4 / 152.6 µs for the scalar functions, and 26.1 / 38.4 / 60.7 µs with `-C target-feature=+avx,+avx2` added (AMD EPYC 9B14, rustc 1.99.1;
  `bench/results/2026-11-09-p12.md`). **The AVX2 numbers need AVX2 target features at compile time**; a binary built that way runs only on a CPU with AVX2.
- Verify-only arithmetic on public data (`src/verify_arith.rs`, `rounding::poly_use_hint_pub`, `rounding::vec_norm_lt_pub`, `encode::bit_unpack_pub`,
  `encode::bit_pack_pub`): a lazy-reduction NTT and NTT⁻¹, one fused multiply-accumulate row for Â ∘ NTT(z) − NTT(c) ∘ NTT(t₁·2^d), UseHint and the unpacking of
  t1 and z in plain arithmetic, a norm check without constant-time masks and a fixed-width w1Encode, each proved equal to the specification
  (`Proofs/NTTPub.lean`, `Proofs/VerifyArith.lean`; 5 more names in `lean/headline-theorems.txt`, 412 in all). Signing and key generation are unchanged by it.
  `tests/verify_arith.rs` compares each function with its shared counterpart.
- Lean theorems for the 4-way verify: 6 names in `lean/keccak4-theorems.txt` and 79 in `lean/fast-verify-theorems.txt`, gated by `scripts/lean-check.sh`. The 4-way Keccak
  has no trait, no lane operation and no intrinsic: `keccak_f1600_x4` is a loop over four states around a straight-line scalar round, which LLVM vectorizes
  (256-bit with AVX2 target features, 128-bit without).
- Gates: `scripts/check-feature-independence.sh` extracts the crate twice, as it is and with `-C target-feature=+avx,+avx2`, and requires `lean/Impl` to be
  byte-identical (the whitelist is empty; it cannot pass vacuously: a probe crate shows that the second extraction really had the target feature, and the recorded
  flags must differ); a census of every `cfg` site in `src/` (`scripts/cfg_inventory.py`, token-aware, covering `cfg_if!`, `env!`, `include!`,
  `is_*_feature_detected!`, `#[path]`, `macro_rules!` and build scripts) against `scripts/cfg-inventory.txt`; a walk of the Lean environment from the verify entry points
  (`scripts/reachable-defs.sh`); `scripts/check-no-decls.sh` (no `axiom`, `opaque`, `sorry`, `admit`, `native_decide`, `implemented_by` or `extern` in `lean/Impl`,
  `lean/Spec` or `lean/Proofs`, with a self-test); a check of the theorem counts in the README; `scripts/ci-selftest.sh`; and `checkct/compare_code.py` rejects empty
  or truncated disassemblies. `scripts/check-avx2-inlining.sh` and `bench/fast-verify.sh` check performance only (256-bit permutation code, 32-byte aligned verify frames, a
  stack-offset scan `bench/stackscan.sh`).
- `verify_core` computes w′1 and its encoding in a `#[repr(align(32))]` `VerifyScratch` that it owns, which gives the functions that inline it a 32-byte aligned stack
  frame from an object the proved code uses (no code exists only in the compiled build).
- Extraction no longer leaves unreferenced `axiom` declarations in `lean/Impl/FunsExternal.lean` (`scripts/extract_hash.py` `clean_external`, with a self-test).

### Changed

- **The crate has no `unsafe` and detects nothing at run time.** `#![forbid(unsafe_code)]` holds in every configuration, `src/cpu.rs` and the NTT's AVX2 dispatch
  (`#[target_feature]` copies and a cached CPUID check, the `avx2` feature of 0.1.0) are gone, and `src/api.rs` has no token-passing call lines. The Cargo feature `avx2`
  stays as a deprecated no-op so that `features = ["avx2"]` still resolves; to get AVX2 code build with `-C target-feature=+avx2` or `-C target-cpu=x86-64-v3`.
  The residual of the proofs for verify is the base shared with 0.1.0 (the spec transcription, Charon/Aeneas, rustc/LLVM, the Lean kernel and the hardware): the CPU
  detection and its assumption, the 15 call lines and the 3 `unsafe` calls no longer exist.
- **Cost for users of the 0.1.0 `avx2` feature** (`bench/results/2026-11-09-p12.md`): with nearcore's flags and no AVX2 target features, Sign is 14 to 17 % slower
  (ML-DSA-65 hedged 342.9 → 402.6 µs) and KeyGen 2 to 6 % slower (ML-DSA-65 140.2 → 145.7 µs), because the AVX2 copy of the NTT is gone. With `+avx2` target features
  there is no difference beyond noise (-1.9 % to +1.1 %). Users who did not enable the feature see no change in Sign or KeyGen speed.
- The one-shot verify and `verifying_key_NN` use more stack: `verify_NN` 64 / 90 / 132 KB (was 45 / 71 / 111) and `verifying_key_NN` 50 / 74 / 111 KB (was 35 / 58 / 35);
  the ML-DSA-87 `verifying_key` figure includes a second copy of the key that the compiler does not elide (`bench/results/2026-11-09-p12.md`).
- The NTT entry points (`ntt`, `ntt_in_place`, `ntt_inverse`, `ntt_inverse_in_place`, `multiply_ntt`) call their one body through the plain, safe module `ntt::dispatch`, which
  holds no choice. The module costs nothing at run time; it is kept because it decides how the bodies are inlined into Sign and KeyGen, and with it the machine code that
  BINSEC analyzed: with the module the default-build driver of `checkct/` is identical, function by function (address-masked disassembly, `checkct/compare-code.sh`),
  to the one of the tree that had the dispatch (234, 239 and 234 functions on riscv32imac, thumbv7em and x86_64); without it 185 of 233, 107 of 236 and 39 of 233 functions differed.
- Stack of verify (`bench/results/2026-11-09-p13.md`): the figures above are unchanged. Variants that split the inlined chain into frames came within 4 to 10 KB of the old
  stack under fat LTO but made some stack offsets slow in a build with `+avx2` and in one with nearcore's flags, so the one-frame design stays. Painted in a release build with
  fat LTO, `verify_NN` takes 63.0 / 89.7 / 130.6 KB, the static walk; the 259 / 313 / 399 KB quoted for it in earlier notes were the dev-profile figures.
- On 32-bit targets the 4-way verify executes 17 to 23 % fewer instructions than the scalar one (Cortex-M4 and riscv32imac, instruction counts under an emulator,
  `bench/emu/`), so there is no compile-time selector.
- The checkct driver includes the real `src/api.rs`; its `avx2` feature and the `dispatch` BINSEC profiles are gone.
- Round 14 (nothing under `src/` or `lean/` changes): the cfg inventory records a digest of every cfg-selected body, so editing a `cfg(not(miri))` body fails it; the stack guidance is recomputed from a fresh `tools/stack` run (one-shot `verify_44` leaves about 1.3 KB of a 64 KiB stack; `verify_prepared_*` leaves 16 to 34 KB) and the stale 0.1.0-era tables are replaced.

## [0.1.0] - 2026-11-06

Initial release.

- Formally verified ML-DSA-44/65/87 key generation, signing and verification, proved in Lean to never panic and to match FIPS 204.
