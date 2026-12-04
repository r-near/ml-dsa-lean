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
`Quot.sound`). `scripts/witness-check.sh` kernel-checks instances showing the premises are satisfiable, for one ML-DSA-44
input.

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
- **The `zeroize` feature is outside the proof.** The wipes are not modeled (Aeneas has no `Drop` and no volatile writes),
  and with the feature on, KeyGen and `pk_from_sk_NN` compute t, t1 and t0 (KeyGen also s1 and s2) through `_into` variants
  that only that build compiles (`keygen::compute_t_into`, `keygen::vec_power2round_into`, `sampling::expand_s_into`). The
  theorems are about the default build, which runs the proved `compute_t`, `vec_power2round` and `expand_s`. The `zeroize`
  build is checked by tests only: `scripts/ci.sh` steps `test-zeroize` and `test-zeroize-release` run the test suite, ACVP
  and Wycheproof vectors included, with the feature on.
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
  full sweep was last rerun in round 13, at 1d8b5c5 (assurance-history.md section 4, "Round 13 BINSEC sweep"). Since then `src/` has changed beyond comments only in `zeroize`-gated code and in verify's arithmetic (below). At 7b5485d the
  driver of each of that sweep's ten default-build cells is identical, function by function, to the rebuilt 1d8b5c5 driver, and every rebuilt driver has the hash of the ELF the sweep analyzed
  (`../checkct/results/sweep-7b5485d/`; an address-masked comparison, not a verdict). Since 7b5485d, `src/` has changed beyond comments only in `src/verify.rs` and
  `src/verify_arith.rs` (fa5df5c), on public data that no probe reaches, and every cell's driver built from fa5df5c is byte-identical to the one built before it
  (`../checkct/results/verify-mont-fa5df5c/`; not a verdict). Since fa5df5c, `src/` has changed only in comments <!-- ct-sweep-claim: fa5df5ca7a6270b8585338b5ee31062e60922966 -->
  (checked on every pull request against `../checkct/results/verify-mont-fa5df5c/src-code.json` by `scripts/check-ct-sweep-claim.py`). In the 1d8b5c5 sweep, the default-build code of the checkct driver is identical to fv-p11's in every
  function (`ntt::dispatch` was restored; an address-masked comparison, not a verdict), and every probe of the nine cells that have a counterpart in the earlier sweep has the verdict it had
  there (`default`, `nearcore`, `nearcore-exact`, `nearcore-exact-novec`, the two `zeroize` builds, thumbv7em, riscv32imac, AArch64 without NEON; `nearcore-novec` and the
  NTT probes of `avx2` and `nearcore-avx2` are new cells). The `unknown` cells are the known ones (cut paths at VEX instructions in `nearcore-exact` and the `avx2` profiles, solver stalls on riscv32imac and
  AArch64), and the whole-Sign censuses that did not finish or were not run are listed in that section. The `avx2` profiles are covered by their NTT probes only, and BINSEC cannot lift most of the vector code.
- The two `zeroize` cells (x86_64 `default` and `nearcore-exact-novec` with `ZEROIZE=1`) were rerun in full at 7b5485d, with
  the same verdicts as at 1d8b5c5 (`../checkct/results/sweep-7b5485d/`). The zeroize-only code added in between has its own
  probes since (`../checkct/results/zeroize-probes-40a875f/`): `keygen::compute_t_into`, `keygen::vec_power2round_into` and
  the wipes are secure in both cells; `sampling::expand_s_into` and `sampling::sample_in_ball` are insecure only at their
  rejection tests, as expected. BINSEC stops at that first test, so the `sample_in_ball` wipe has a verdict only from its
  standalone probes (secure) and from reading the object code. The other changed functions of the zeroize driver that only
  the whole-Sign censuses reach (`encode::sig_encode`, `sign::sign_prepared_internal`) still have none: the zeroize cells
  exclude the censuses.
- The whole KeyGen, Sign and `pk_from_sk` functions have no verdict, and the glue between steps is covered by code reading
  only. ExpandS is covered only through its per-nibble helper; its sampler loop branches on its public accept/reject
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

- **`zeroize`:** stack-residue wiping holds for optimized builds (release). The stack-residue scans fail at opt-level 0, except
  `signing_key_*` (Z-1, open). At opt-level 1 all 28 tests of `../tests/zeroize.rs` pass on Linux x86_64 and aarch64 macOS since the KeyGen
  wipes were extended (`keygen_44`/`keygen_65` failed on Linux before). Sign wipes the mask y and the other
  per-attempt secrets on every exit of an attempt. KeyGen and `pk_from_sk_NN` wipe s1, s2, t, t0, NTT(s1), Â ∘ NTT(s1) and
  NTT⁻¹(Â ∘ NTT(s1)), and KeyGen also the packed η − s1, η − s2 and 2¹² − t0 that skEncode writes (`src/api.rs` module
  docs). The stack scan in `../tests/zeroize.rs` still finds one copy of K after KeyGen (`KEYGEN_KNOWN`) and nothing after
  `pk_from_sk_NN`. Not wiped by design: moves of returned structs (including the secret-key array `keygen_NN` returns), the
  signature (z, c̃, h of the accepted attempt), and anything skipped by a panic or `mem::forget`.
- **Malformed secret keys:** expanded secret keys with out-of-range coefficients are accepted by `sign_NN`, as FIPS 204
  specifies. Use `sk_is_well_formed_NN` (or `pk_from_sk_NN`) on untrusted keys (E-4).
- **`internals` feature:** the crate-private internals it exposes are meant for tests and can panic on wrong-length slices.
- **Stack use** is measured, not proved: Sign needs up to about 209 KB for ML-DSA-87, one-shot verify about 132 KB (`../tools/stack/README.md`).
- **Secret keys** are the 2560/4032/4896-byte expanded encoding, not the 32-byte seed.
