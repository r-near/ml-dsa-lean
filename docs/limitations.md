# Scope and limitations

The README states the result in one line. This page is exactly what that line covers and what it doesn't. The complete
version, with the exact theorem statements, the trusted base and the evidence for every claim, is
[assurance.md](assurance.md). nearcore, which the constant-time notes below use as a build profile, is only an
integration target studied here ([nearcore-integration.md](nearcore-integration.md); no affiliation).

## What the proof says

For every parameter set and every value of the argument types of `api::keygen_NN`, `api::sign_NN`, `api::verify_NN`,
their `_internal` variants and `api::pk_from_sk_NN`, and with no unproved premises, the extracted Rust code:

- never fails in the Aeneas model (no panic, arithmetic overflow or out-of-bounds access), and
- returns exactly what the Lean transcription of FIPS 204 returns, whenever either returns a result. The Rust can diverge
  exactly when the specification's rejection samplers never terminate on that input, which the proofs characterize but do not
  rule out. `sign_NN` returns `None` exactly for a context longer than 255 bytes or when the specification's bounded
  attempt loop (κ + ℓ ≤ 2¹⁶) is exhausted.

This is partial correctness plus absence of panics. For honestly generated keys, a separate theorem shows that Verify
accepts what Sign produces (its premises are named in [assurance.md](assurance.md)). The prepared-key functions are proved
equal to the one-shot ones. The theorems are checked with only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). `scripts/witness-check.sh` kernel-checks instances showing the premises are satisfiable, for one input per
parameter set: Verify, Verify_internal and `pk_from_sk` on ML-DSA-44, 65 and 87, KeyGen and Sign on ML-DSA-44 only. Every pull
request also re-checks the proved names and all their dependencies with two independent checkers (nanoda and con-ron), so a
bug in Lean's kernel alone would not invalidate the result ([assurance.md](assurance.md) section 3, item 4).

## What the proof does not say

- **It is about the Rust source as modeled by Aeneas.** Stack exhaustion, out-of-memory, rustc and LLVM, and the instruction
  set are trusted.
- **Extraction runs with `--cfg miri`**, so the proved code is the source with its `cfg(miri)` variants: the `black_box`
  barriers (`field::opaque_u32` and the RISC-V mask barrier) are the identity there (none is on a verify path). Nothing else differs:
  the crate has no `unsafe`, no CPU detection and no `cfg` that selects code by CPU feature, and the extraction is the same under every target feature
  ([assurance.md](assurance.md) sections 1.5 and 3).
- **The specification is trusted.** `lean/Spec` is our transcription of FIPS 204; the standard itself is not formalized. It
  has been cross-checked against test vectors and against ocaml-pq's independent transcription (proved equal in `xspec/`,
  with the qualifiers in [assurance.md](assurance.md) section 1.7: their Sign loop stops after 821 attempts, their key import
  rejects inconsistent keys that FIPS 204 accepts, and some directions assume their rejection samplers terminate).
- **The theorem statements have to be read.** A proof shows a statement holds, not that it is the right statement. The
  statements and the definitions they reach are pinned by `lean/statement-pins.txt`, and a pull request that changes the pins
  must say so in a `Spec-Change:` trailer (a weakening needs the maintainer's approval), so a change cannot go in unnoticed.
  Whether a statement is the right one stays with review. Of the 332 statements with hypotheses in the default theorem lists,
  197 have a kernel-checked instance where all hypotheses hold at once; the other 135 have none, and neither do the 36
  prepared-key theorems of the `zeroize` build. For KeyGen and Sign on ML-DSA-65 and 87, the antecedents of the `*_exact`
  theorems have no main-path witness (Sign's only on the |ctx| > 255 early exit), and the exhausted-Sign case (`Exhausted`)
  has no witness on any set ([assurance.md](assurance.md) sections 1.6 and 1.8).
- **The Lean kernel is still trusted, in a narrower way**: that the independent checkers do not all share one bug, that
  `lean4export` exports the environment faithfully, Lean's `.olean` loader, and the type theory itself. con-ron comes from the
  Lean FRO, which also maintains Lean, and is pinned only by its sha256.
- **The `zeroize` build is proved, but only for what a value model can say.** It is extracted on its own (`lean/ImplZ`), and
  every definition is proved equal to the default build's, the `_into` variants included (`keygen::compute_t_into`,
  `keygen::vec_power2round_into`, `sampling::expand_s_into`, the in-place NTTs). So its `api` functions carry the same
  theorems (539 names, `lean/headline-theorems-zeroize.txt`; [assurance.md](assurance.md) section 1.9). Each wipe function is
  proved to return its buffers all zero, and the extracted bodies show where they are called. Outside the extraction
  (`cfg(not(miri))`), and changing no value: the optimization barrier and the volatile writes after each wipe, the `Drop` impl of the prepared signing key
  (Aeneas has no `Drop`), and the stack clear of the `api` wrappers. **Not a theorem:** that no copy of a secret stays in a
  dead stack frame, a register or anywhere else in memory. The model has values, not frames. The dead stack is checked by CI
  (next section, and [assurance.md](assurance.md) section 5).
- **Verify runs a 4-way body in every build, and rustc/LLVM compile it.** `verify_NN`, `verify_internal_NN` and `verifying_key_NN` call a 4-way body (4-way
  Keccak-f[1600], SHAKE128 and ExpandA, with `tr = H(pk, 64)` hashed in a spare lane); the prepared-key verify runs the scalar function. Lean proves the 4-way body equal to the
  scalar verify on every input, divergence included, and the public functions call it directly
  (`lean/fast-verify-theorems.txt`, [assurance.md](assurance.md) section 1.5). The crate has no `unsafe`, no `#[target_feature]` function and no
  run-time CPU detection (`#![forbid(unsafe_code)]` in every configuration); the Cargo feature `avx2` is a deprecated no-op. What is outside the proof is what is outside it for
  the rest of the crate: the compilation of the proved source by rustc and LLVM for the target features of the build. That the compiler turns the 4-way Keccak loop into 256-bit code
  with `-C target-feature=+avx2`, and aligns the stack frames, is a performance property (`scripts/check-avx2-inlining.sh`), not a premise. **The AVX2 speed needs AVX2
  target features at compile time**: under nearcore's current flags (no AVX2) the 4-way verify takes 38.6 / 57.9 / 96.2 µs for ML-DSA-44 / 65 / 87 and 26.1 / 38.4 / 60.7 µs with
  `+avx,+avx2` added, and a binary built with them runs only on a CPU with AVX2. nearcore's feature floor is not claimed to guarantee AVX2.
  The 4-way verify uses more stack than the scalar one did (`verify_NN` 64 / 90 / 132 KB, `verifying_key_NN` 50 / 74 / 111 KB; [assurance.md](assurance.md) section 5).
  The AVX2 NTT dispatch that 0.1.0's `avx2` feature gave Sign and KeyGen is gone: a user of that feature who builds without AVX2 target features signs 14 to 17 % and generates keys 2 to 6 % slower.
- **HashML-DSA and external μ are not implemented.**
- **Constant time is not proved.** It is checked on compiled code with BINSEC (next section).
- **Not audited by any third party, not FIPS-validated, and not a certified module.**

## Constant time

BINSEC checks compiled probes of every secret-touching step of KeyGen and Sign (listed in `../checkct/README.md`), on x86_64
(several build profiles), thumbv7em, riscv32imac and AArch64 without NEON. No unexpected leak is open; three real ones were
found and fixed. The limits:

- Verify, including the 4-way verify, handles only public data (public key, message, signature), so it has no probes and
  needs none. Sign and KeyGen do not call the 4-way body or the verify-only `poly_use_hint_pub` and `bit_unpack_pub`. The
  full sweep was last rerun in round 13, at 1d8b5c5 (assurance-history.md section 4, "Round 13 BINSEC sweep"). Since then `src/` has changed beyond comments only in `zeroize`-gated code (b53758e: the wipes
  and the stack-clearing `api` wrappers; last in c53ee71: an optimization barrier in each wipe) in verify's arithmetic (fa5df5c, merged at 481ad85), and in KeyGen, `pk_from_sk` and Sign's key half (the 4-way ExpandA, aa6d889, and `small_reduce_barrier`, 8fe32a9). For each of that sweep's ten default-build cells, the c53ee71 driver is identical, function by function, to the rebuilt
  7b5485d driver (`../checkct/results/zeroize-stack-c53ee71/`), and the 7b5485d driver to the rebuilt 1d8b5c5 driver, whose hash is that of the ELF the sweep analyzed
  (`../checkct/results/sweep-7b5485d/`): two address-masked comparisons, not verdicts. Built from 481ad85, whose code differs from c53ee71's only in `src/verify.rs` and
  `src/verify_arith.rs`, every cell's driver has the code and data of the c53ee71 one (byte-identical in 11 of 12 cells; in the `ZEROIZE=1` `default` cell only five
  local symbol names differ), `../checkct/results/zeroize-verify-mont-481ad85/` (not a verdict). For the 4-way ExpandA, `../checkct/results/expanda-x4-v2/` compares
  every cell's driver with main's b3a6444 one, function by function, and reruns every probe that reaches changed code, plus the zeroize-only and whole-function
  probes: every probe has its earlier verdict or a better one (seven riscv32imac probes went from `unknown` to `secure`). Since f0d1edb, `src/` has changed only in comments <!-- ct-sweep-claim: f0d1edba8b38ab442c416b35d628337b7fe4529b -->
  (checked on every pull request against `../checkct/results/expanda-x4-v2/src-code.json` by `scripts/check-ct-sweep-claim.py`). In the 1d8b5c5 sweep, the default-build code of the checkct driver is identical to fv-p11's in every
  function (`ntt::dispatch` was restored; an address-masked comparison, not a verdict), and every probe of the nine cells that have a counterpart in the earlier sweep has the verdict it had
  there (`default`, `nearcore`, `nearcore-exact`, `nearcore-exact-novec`, the two `zeroize` builds, thumbv7em, riscv32imac, AArch64 without NEON; `nearcore-novec` and the
  NTT probes of `avx2` and `nearcore-avx2` are new cells). The `unknown` cells are the known ones (cut paths at VEX instructions in `nearcore-exact` and the `avx2` profiles, solver stalls on AArch64 and in three
  `nearcore-exact` probes; riscv32imac has none left), and the whole-Sign censuses that did not finish or were not run are listed in that section and in
  `../checkct/results/expanda-x4-v2/` section 4. The `avx2` profiles are covered by their NTT probes only, and BINSEC cannot lift most of the vector code.
- The two `zeroize` cells (x86_64 `default` and `nearcore-exact-novec` with `ZEROIZE=1`) were rerun in full on the c53ee71
  source (`../checkct/results/zeroize-stack-c53ee71/`), and their changed probes again with the 4-way ExpandA
  (`../checkct/results/expanda-x4-v2/`, the same verdicts): 122/11 of 133 and 121/11 of 132 probes secure / expected insecure, no
  `unknown` or `error`, and no verdict changed from the b53758e runs (`../checkct/results/zeroize-stack-b53758e/`) or the 40a875f
  runs (`../checkct/results/zeroize-probes-40a875f/`). Their
  probes of the zeroize-only code: `keygen::compute_t_into`, `keygen::vec_power2round_into` and the wipes (`Shake::wipe`, the
  byte-array `Zeroize`, and `wipe_poly`, `wipe_vec` and `wipe_hint` of `src/wipe.rs`) are secure in both cells;
  `sampling::expand_s_into` and `sampling::sample_in_ball` are insecure only at their rejection tests, as expected. In those
  cells `api` is the stack-clearing `src/api_cleared.rs`: the `sk_is_well_formed_*` and `signing_key_*` probes run the wrapper
  with its `zeroize_stack` and are secure in both cells; the other wrappers have no verdict (`keygen_44`'s probe stops at ExpandA,
  and `keygen_65/87`, `sign_*`, `sign_internal_*`, `sign_prepared_*`, `sign_internal_prepared_*` and `pk_from_sk_*` have no
  probe). BINSEC stops the samplers at their first rejection test, so the `sample_in_ball` wipe has no verdict in context, only
  the standalone probes of the wipe primitives (secure) and a reading of the object code: the rustc 1.95.0 builds of b53758e
  (`nearcore-exact`, the shipped nearcore configuration, and `nearcore-exact-novec`) did not wipe the sign bits, because LLVM
  22.1.2's dead-store elimination dropped the volatile byte writes that followed `wipe_bytes`'s plain 8-byte assignment of zeros
  (`../checkct/results/zeroize-stack-b53758e/README.md`). The `zeroize::optimization_barrier` that c53ee71 puts in each wipe
  fixes it: the c53ee71 ELFs of `default`, `nearcore-exact` and `nearcore-exact-novec` all wipe them, and `../tests/zeroize.rs`
  has a regression test for this wipe. The missing store had no constant-time consequence. The other changed functions of the zeroize driver that only the whole-Sign censuses reach
  (`encode::sig_encode`, `sign::sign_prepared_internal`) still have none: the zeroize cells exclude the censuses.
- The whole KeyGen and Sign functions have no verdict (whole `pk_from_sk` has one only in the `nearcore-exact-novec` zeroize
  cell), and the glue between steps is covered by code reading only. ExpandS is covered only through its per-nibble helper;
  its sampler loop branches on its public accept/reject
  outcome.
- BINSEC 0.11.3 cannot lift AVX/VEX instructions. Under nearcore's exact release build (`nearcore-exact`, where `+fma`
  implies AVX), 49 of 113 probes and both Sign censuses have no verdict (61 secure / 3 expected insecure / 0 unexpected /
  51 unknown, including the NTT, `hint_step`, `response`, `compute_t`, `prepare_sk` and `signing_key`). The same flags with
  the vectorizers off get a verdict for every probe, but that is a different binary.
- AArch64 builds with NEON, and therefore macOS and Apple Silicon builds, have no BINSEC coverage.
- Some probes on other targets (riscv32imac `prepare_sk_*`, AArch64 `prepare_sk_*` and `signing_key_*`) and the whole-Sign
  censuses have no verdict.

Per-target counts: [assurance.md](assurance.md) section 4.1, the sweep tables in [assurance-history.md](assurance-history.md) section 4, and `../checkct/README.md`.

## Testing

Tests are evidence, not proofs.

- **Differential tests** against RustCrypto `ml-dsa`, `aws-lc-rs` (0 verdict differences in about 3.2M verify comparisons;
  empty context only), libcrux-ml-dsa and mldsa-native (`../crosscheck/`).
- **4-way verify** (run in the default build and in a build with AVX2 target features, which needs a CPU with AVX2): the permutation against four scalar
  permutations (`../tests/keccak4_long.rs`); the 4-way sampler, ExpandA and verify against the scalar functions (`../tests/fast_verify_x4.rs`,
  `../tests/fast_verify_tr.rs`); the public verify against the scalar verify on ACVP, Wycheproof and random inputs through every API path (`../tests/fast_verify.rs`).
- **Test vectors:** NIST ACVP (keyGen, sigGen, sigVer; the preHash and external-μ cases are skipped) and Wycheproof.
- **Fuzzing:** differential fuzz targets against RustCrypto (`../fuzz/`) and the other implementations.

## Known limitations

The full list is [assurance.md](assurance.md) section 6; the full text of each entry is in [assurance-history.md](assurance-history.md) sections 6 and 7.

- **`zeroize`:** each of the 24 `api` functions that handle secret data clears the stack its call used when it returns (next
  item). With that, at opt-level 0 the 15 needle scans of `../tests/zeroize.rs` that go through the `api` pass, and the 9 that
  call a single Sign attempt directly (`internals`) still find secrets (Z-1, open; x86_64 Linux, three runs). At opt-level 1
  and in release those pass; the 3 scans of `sample_in_ball`'s sign bits added at c53ee71 pass in release and under
  nearcore's profile but find a register-allocator copy at dev opt-level 1 and at opt-level 0 (Z-1). Sign wipes the mask y and the other
  per-attempt secrets on every exit of an attempt. KeyGen and `pk_from_sk_NN` wipe s1, s2, t, t0, NTT(s1), Â ∘ NTT(s1) and
  NTT⁻¹(Â ∘ NTT(s1)), and KeyGen also the packed η − s1, η − s2 and 2¹² − t0 that skEncode writes (`src/api.rs` module
  docs). The stack scan in `../tests/zeroize.rs` still finds one copy of K after KeyGen (`KEYGEN_KNOWN`) and nothing after
  `pk_from_sk_NN`. Not wiped by design: moves of returned structs (including the secret-key array `keygen_NN` returns), the
  signature (z, c̃, h of the accepted attempt), and anything skipped by a panic or `mem::forget`.
- **Stack clearing (`zeroize`):** checked by CI, not proved. The clear sizes are a measured envelope, not a bound for every
  build (assurance.md section 5 has the exact property). They are checked statically only for the walked no_std binaries of `tools/stack/clear/`; every other build,
  every stable-toolchain and macOS build included, is covered only if its stack depth is within the depths measured in
  `tools/stack/clear/depths.tsv` plus 16 KiB. Not cleared: registers, the top 64 bytes of the clearing frame, the caller's
  frame (the result, its moves and the inputs), anything a panic skips, a signal frame pushed during the call, and kernel,
  swap and core-dump copies. The wrappers are `#[inline(always)]`; called through a function pointer (or in any build that
  does not inline them) a wrapper keeps its result in its own dead frame, which the clear does not reach: after
  `signing_key_87`, `tests/zeroize_stack.rs` finds 60,272 nonzero bytes there on aarch64 macOS (`ZSTACK-FNPTR`). **Every
  `zeroize` user pays the stack cost:** peak stack rises to about the clear size, up to 291 KB for `sign_87` and 438 KB for
  `signing_key_87` (`../tools/stack/README.md`).
- **Malformed secret keys:** expanded secret keys with out-of-range coefficients are accepted by `sign_NN`, as FIPS 204
  specifies. Use `sk_is_well_formed_NN` (or `pk_from_sk_NN`) on untrusted keys (E-4).
- **`internals` feature:** the crate-private internals it exposes are meant for tests and can panic on wrong-length slices.
- **Stack use** is measured, not proved: Sign needs up to about 201 KB for ML-DSA-87, one-shot verify about 132 KB (`../tools/stack/README.md`).
- **Secret keys** are the 2560/4032/4896-byte expanded encoding, not the 32-byte seed.
