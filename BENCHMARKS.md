# Benchmarks: ml-dsa-lean and other ML-DSA libraries

This page compares the speed of ml-dsa-lean 0.3.0 with the ML-DSA libraries a Rust user would likely consider, and lists
what each library claims about its own assurance. The numbers come from one run on December 5, 2026, with the harness
fixed so that no library's setup code runs in another library's timing process; the December 4 run's no-flags rows were
measured in a slow CPU state the harness caused ("What changed on December 5" below). The harness is
[`bench/xlib`](bench/xlib/README.md), and the raw results are in
[`bench/results/2026-12-05-build-flags/`](bench/results/2026-12-05-build-flags/README.md).

## Short reading

- **Hand-vectorized libraries are faster at keygen and signing.** On x86_64, five libraries ship hand-written AVX2 code and
  pick it at run time: mldsa-native, liboqs, PQClean (through pqcrypto-mldsa), libcrux and AWS-LC (through aws-lc-rs).
  - **Under nearcore's flags** (no AVX2 at compile time) they take 0.29× to 0.49× of our time for keygen, 0.25× to 0.47×
    for signing and 0.55× to 0.71× for verify.
  - **With AVX2 at compile time** (nearcore's flags plus `+avx,+avx2`) they take 0.37× to 0.67× for keygen and 0.32× to
    0.58× for signing, and our verify is close to theirs (0.82× to 1.07×).
- **Why we are slower.** The crate is `#![forbid(unsafe_code)]`, and the proof is about plain Rust loops. So it has no
  intrinsics, no assembly and no run-time CPU dispatch; its SIMD code is whatever LLVM auto-vectorizes for the target
  features it is built with. Keygen, signing and verify sample the matrix with four Keccak states side by side (0.3.0), and
  verify keeps up once AVX2 is on. The others also run the masks and the NTTs in hand-vectorized code.
- **Against other portable code** (nearcore's flags, with or without AVX2), ours is ahead.
  - RustCrypto takes 2.8× to 5.8× our time, fips204 2.2× to 4.8×.
  - libcrux's portable backend takes 1.1× to 1.8× our time for keygen, 1.3× to 1.4× for signing and 2.0× to 3.0× for
    verify.
  - PQClean's clean C (pqcrypto-mldsa) takes 1.2× to 2.2× our time for keygen, 1.6× to 2.1× for signing and 2.5× to
    3.9× for verify.
  - mldsa-native's portable C is the one exception: under nearcore's flags it signs in 0.80× to 0.85× of our time and
    is level at keygen (0.82× to 1.06×), but its verify takes 1.4× to 1.5× ours. With AVX2 at compile time we are level
    or ahead.
- **Default flags cost us more.** With cargo's defaults on x86_64 (baseline x86-64, SSE2 only), our ML-DSA-65 sign takes
  556 µs against 384 µs with nearcore's flags, and verify 72 against 58 µs. The C libraries' AVX2 paths are built for AVX2
  whatever the flags, so in this build they take 0.18× to 0.56× of our time (libcrux's AVX2 backend 0.29× to 0.96×).
  libcrux portable (0.91× to 0.92×) and mldsa-native portable (0.82× to 0.91×) sign faster than we do; PQClean's clean C
  now signs slower (1.16× to 1.22×). What each target feature is worth for our crate, and which to use, is in the
  README's [Speed and build flags](README.md#speed-and-build-flags), with the evidence in
  [`bench/results/2026-12-05-build-flags/research/`](bench/results/2026-12-05-build-flags/research/README.md).
- **Prepared keys.** A caller that keeps a prepared verifying key gets ML-DSA-65 verify in 14.4 µs under nearcore's flags
  and 10.8 µs with AVX2, about a quarter of our one-shot verify. "Prepared and cached keys" has the details.
- **aws-lc-rs signing from key bytes pays for a public-key check.** Building its key pair from the secret key recomputes
  and compares the public key, 33 µs of its 154 µs ML-DSA-65 sign; with the key pair kept, it signs in 121 µs.

## Libraries

| library, exact version | language, code timed | keygen from a caller's seed | signing randomness from the caller | context string |
|---|---|---|---|---|
| **ml-dsa-lean** 0.3.0 (this crate, main at 41a4e35 = tag v0.3.0) | Rust, plain loops, no `unsafe` | yes | yes (rnd = 0 gives deterministic signing) | yes |
| [RustCrypto `ml-dsa`](https://github.com/RustCrypto/signatures/tree/ml-dsa/v0.1.2/ml-dsa) 0.1.2, `alloc` | Rust | yes | yes (`sign_internal`) | yes |
| [`fips204`](https://github.com/integritychain/fips204/blob/v0.5.0/README.md) 0.5.0 | Rust | yes | yes (`try_sign_with_seed`) | yes |
| [`libcrux-ml-dsa`](https://docs.rs/libcrux-ml-dsa/0.0.12/libcrux_ml_dsa/) 0.0.12 | Rust: `portable`, and AVX2 (x86_64) or "neon" (aarch64: portable arithmetic, NEON SHA-3) picked at run time | yes | yes | yes |
| [`pqcrypto-mldsa`](https://docs.rs/pqcrypto-mldsa/0.1.2/pqcrypto_mldsa/) 0.1.2 | C (PQClean): `clean`, and `avx2` / `aarch64` picked at run time | **no** (OS RNG) | **no** (OS RNG, hedged only) | yes |
| liboqs 0.13.0 ([`oqs-sys`](https://docs.rs/oqs-sys/0.11.0+liboqs-0.13.0/oqs_sys/) 0.11.0) | C (pq-crystals ref and avx2, run-time dispatch) | not through its API; the harness supplies it through `OQS_randombytes` | same (its API is hedged only) | yes |
| [mldsa-native](https://github.com/pq-code-package/mldsa-native/blob/v2.1.0/README.md) v2.1.0 | C and assembly: portable everywhere, AVX2 on x86_64, the AArch64 backend on aarch64 (vendored in the harness) | yes | yes | yes |
| [`aws-lc-rs`](https://docs.rs/aws-lc-rs/1.19.0/aws_lc_rs/) 1.19.0 (aws-lc-sys 0.47.0: AWS-LC 5.12.0, whose ML-DSA is mldsa-native v2.0.0 with AWS-LC's own SHA-3) | C and assembly, run-time dispatch | yes (`from_seed`) | **no** (hedged only) | **no** (empty context only) |

Every version is the newest release on crates.io or GitHub on December 4, 2026. Two notes: liboqs 0.16.0 is the newest
liboqs release, but `oqs-sys` 0.11.0 is the newest Rust binding and bundles 0.13.0; and nearcore pins aws-lc-rs 1.18.2,
whose ML-DSA code is the same as 1.19.0's (the `ml_dsa` directories of aws-lc-sys 0.46.0 and 0.47.0 are identical).

**FIPS 204 final.** The harness refuses to time anything until its interop gate passes for every parameter set. The gate
checks that the same seed gives byte-identical keys, and that the same key, message, context and randomness give
byte-identical signatures, in ours, RustCrypto, fips204, libcrux (both backends), liboqs and mldsa-native (both builds),
and in aws-lc-rs for keygen. It also checks that every library verifies our signatures and rejects them when tampered or
under another context, and that ours and every seeded library verify the hedged signatures from pqcrypto-mldsa and
aws-lc-rs. Our crate is proved to compute FIPS 204 (final). So agreeing with it byte for byte, with the domain-separated
M' of the final standard and contexts of 0, 1 and 255 bytes, is the evidence here that these libraries implement the
final standard, not Dilithium round 3 or the draft. It passes 1432 checks per set on x86_64 and on the aarch64 Mac
([the gate](bench/xlib/README.md#the-interop-gate)).

## Assurance, as each project states it

This table records what each project's documentation states, at the versions above. It does not rank the claims.

| library | formal verification | constant-time checking | `unsafe` | `no_std` |
|---|---|---|---|---|
| ml-dsa-lean | Lean proof that keygen, sign and verify for all three parameter sets never panic and compute exactly what FIPS 204 specifies, down to the NTT and bit packing ([README](README.md), [docs/assurance.md](docs/assurance.md)) | BINSEC on the compiled secret-handling code, x86_64, 32-bit Arm, RISC-V and AArch64 ([docs/assurance.md](docs/assurance.md)) | `#![forbid(unsafe_code)]` | yes, no allocation |
| RustCrypto `ml-dsa` | none claimed; README: "has never been independently audited" ([README](https://github.com/RustCrypto/signatures/blob/ml-dsa/v0.1.2/ml-dsa/README.md)) | no tooling claimed; the changelog lists constant-time fixes in 0.1.0 and 0.1.2 ([CHANGELOG](https://github.com/RustCrypto/signatures/blob/ml-dsa/v0.1.2/ml-dsa/CHANGELOG.md)) | `forbid` through the workspace lint (this crate's code) | yes (`alloc` optional, on by default and here) |
| `fips204` | none claimed | source review and dudect for keygen and signing at the source level; no claim for verify ([README](https://github.com/integritychain/fips204/blob/v0.5.0/README.md), [dudect](https://github.com/integritychain/fips204/blob/v0.5.0/dudect/README.md)) | `#![deny(unsafe_code)]`, "without any unsafe code" | yes, no allocation |
| `libcrux-ml-dsa` | hax and F*: "The portable and AVX2 code for field arithmetic, NTT polynomial arithmetic, and serialization is formally verified"; the README names only those areas ([crate README at the release commit](https://github.com/celabshq/libcrux/tree/24330863b3d1d4179e4bcea8cef6bf6fa313057e/libcrux-ml-dsa)) | "Executables compiled from the code in this repository are *not* verified to be side-channel resistant", "we try to enforce that the source code is secret-independent" ([repository Readme](https://github.com/celabshq/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/Readme.md)) | `#![deny(unsafe_code)]`, with `unsafe` allowed in the AVX2 `target_feature` entry points; intrinsics come from `libcrux-intrinsics` | yes |
| `pqcrypto-mldsa` (PQClean) | none | none claimed | C behind Rust FFI | wrapper is `no_std`, but the default `avx2`/`neon` features use `std` |
| liboqs 0.13.0 (code from pq-crystals/dilithium) | none | ref and avx2: "No branching-on-secrets claimed?" and "No branching-on-secrets checked by valgrind?" are both True ([ml_dsa.md](https://github.com/open-quantum-safe/liboqs/blob/0.13.0/docs/algorithms/sig/ml_dsa.md)) | C behind Rust FFI | `oqs-sys` is `no_std` |
| mldsa-native v2.1.0 | CBMC: "absence of various classes of undefined behaviour in C, including out of bounds memory accesses and integer overflows"; HOL-Light: "All AArch64 and x86_64 assembly ... proved functionally correct and memory-safe at the object-code level" ([README](https://github.com/pq-code-package/mldsa-native/blob/v2.1.0/README.md)) | assembly proved to have secret-independent timing; `rej_uniform` works on public data and is deliberately variable-time, and `rej_uniform_eta{2,4}` "are proved to have secret-independent timing" up to the accept/reject pattern (new in v2.1.0; v2.0.0 said "not yet backed by proof"); tested with valgrind | C and assembly | C, minimal libc use |
| aws-lc-rs 1.19.0 / AWS-LC 5.12.0 | its ML-DSA is mldsa-native v2.0.0 ([META.yml at 5.11.0](https://github.com/aws/aws-lc/blob/v5.11.0/crypto/fipsmodule/ml_dsa/META.yml); 5.12.0's `ml_dsa` sources are identical), which "is formally verified using the C Bounded Model Checker" to be free of various classes of undefined behavior ([ml_dsa README](https://github.com/aws/aws-lc/blob/v5.11.0/crypto/fipsmodule/ml_dsa/README.md)) | the same README: mldsa-native's CI checks it with a patched valgrind; that is mldsa-native's CI, not a check of this build | C and assembly behind Rust FFI | no: "requires the `std` library" |

Other differences that matter when choosing:

- **Maintenance.** [pqcrypto](https://github.com/rustpq/pqcrypto) ("This project is unmaintained") and
  [PQClean](https://github.com/PQClean/PQClean) ("retired and archived as read-only") are both archived on GitHub.
- **Production use.** liboqs 0.13.0's [README](https://github.com/open-quantum-safe/liboqs/blob/0.13.0/README.md) says
  "WE DO NOT CURRENTLY RECOMMEND RELYING ON THIS LIBRARY IN A PRODUCTION ENVIRONMENT".
- **Certification.** Not compared here. The aws-lc-rs build timed here uses `aws-lc-sys`, AWS-LC's non-FIPS build.

## Method

The full method, with the wrapper audit, is in [`bench/xlib/README.md`](bench/xlib/README.md).

- **Same inputs, same work.** Every library gets the same inputs from one PRNG stream per parameter set: 64 keygen seeds,
  256 messages of 64 bytes, the empty context and one key pair. Keygen returns the encoded keys; sign takes the encoded
  secret key and verify the encoded public key, and decoding a key into a library's object is part of the timed call.
- **Signing.** "Sign" is deterministic (rnd = 0) for every library that takes rnd from the caller; their signatures are
  identical, so they run the same rejection-loop attempts. pqcrypto-mldsa and aws-lc-rs can only sign with their own
  randomness: they are marked † and compared with ours signing with fresh randomness on every call, so both sides average
  over the same distribution of attempts.
- **Work an API forces.** An audit of every wrapper against the library sources found extra work that the APIs do not let
  a caller avoid; [`bench/xlib/README.md`](bench/xlib/README.md#work-the-apis-force-cannot-be-removed) lists it. The ones
  that move numbers: aws-lc-rs sign recomputes the public key (above); RustCrypto keygen also builds its signing and
  verifying precomputations; fips204 keygen converts its NTT-domain key objects back to bytes.
- **One process per implementation, and only its own setup.** Each pass runs the interop gate in its own process, then
  each implementation in its own fresh process, in an order shuffled per pass. Each process builds only the cells of the
  implementation it times. AWS-LC's AVX2 assembly returns without `vzeroupper`, which leaves the upper halves of the ymm
  registers marked in use; after that, every legacy-SSE instruction in the thread pays a false dependency on Zen 4, and
  a build without AVX (cargo's defaults) runs about 1.4× slower. Before December 5, every process built every library's
  cells, including an aws-lc-rs key pair, so the release rows ran in that state
  ([why](bench/xlib/README.md#process-state-why-one-process-per-implementation)).
- **Upper-state guard.** The harness reads the CPU's in-use register state (XINUSE, `xgetbv` with ECX = 1) at the start
  and end of every timed cell, and `xtable.py check` rejects a non-VEX build's pass in which a cell started with the
  upper state dirty when no earlier cell of the same implementation had dirtied it. Run with the old eager setup
  (`--eager-setup`, a diagnostic switch of the harness), every release process fails the check; the fixed harness passes
  it ([evidence](bench/results/2026-12-05-build-flags/README.md#guard-the-guard-catches-the-old-setup-and-passes-the-fixed-one)).
  In this run, only aws-lc-rs's own cells left the state dirty.
- **Placement and contention.** On Linux each build variant runs on its own idle physical core, under `taskset` and
  `setarch -R`. Around every cell the harness records how busy the core's hyper-thread sibling was and the core's steal
  time. A deliberate load on the sibling slows cells by 1.31× to 1.66×. Other jobs on the shared machine did the same on
  their own: they slowed whole passes by up to about 1.5×, which the old round filter could not see
  ([diagnostic](bench/xlib/README.md#why-the-contention-monitor)).
- **Statistic and acceptance.** 7 passes; each gives one median over 7 rounds of about 0.12 s. A pass is dropped for a
  cell when its rounds differ by more than 3% (10% for †), the sibling was more than 5% busy, or there was steal time.
  The tables show the median over the kept passes and, as "× ours", the median of the per-pass ratios to ours over the
  paired passes (both the cell and ours kept). As in the
  [zeroize-fix run](bench/results/2026-12-03-zeroize-fix/README.md), a cell is reported only with at least 3 kept passes
  and a spread (min to max over passes) of at most 3% (5% for †); otherwise it reads "not resolved" ("n/r" in the
  ratio tables). A ratio must pass the same rule on its own paired passes, or it reads "n/r". The control is aws-lc-rs
  keygen and verify, the same library and source in every variant (its C is compiled with each variant's flags; the
  control compares passes within a variant): its spread was at most 0.8% in the default build, 1.6% with AVX2
  and 2.8% under nearcore's flags (one cell, ML-DSA-44 verify; the others are at most 0.4%). Of 1218 cell-passes per
  variant, the filters dropped 29 (release), 43 (nearcore) and 32 (nearcore-avx2).

## Machines and builds

| | x86_64 | aarch64 |
|---|---|---|
| CPU | AMD EPYC 9B14 (Zen 4), 30 cores / 60 threads, cloud VM, shared with other jobs (measured core clock 3.40 GHz) | Apple M5 Pro, shared with other work (gate only; timing pending) |
| OS | Ubuntu 24.04.5, Linux 7.0 | macOS 27.0.1 |
| Rust | rustc 1.99.1 (58cf8f9c3 2026-10-13) | rustc 1.98.0 (88d9e12ae 2026-08-18) |
| C toolchain | gcc 13.3.0 (cc crate 1.13.0), cmake 3.28.3, clang 18.1.3 (bindgen) | Apple clang 21.0.0 |

| variant | Cargo profile | RUSTFLAGS |
|---|---|---|
| `nearcore` | opt-level 3, fat LTO, 1 codegen unit, `panic = "abort"`, overflow checks (nearcore's `[profile.release]`) | x86_64: `-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y` (nearcore's, [docs/nearcore-integration.md](docs/nearcore-integration.md)); macOS: none |
| `nearcore-avx2` (x86_64) | the same | nearcore's, plus `-Ctarget-feature=+avx,+avx2` |
| `release` | cargo's `release` (opt-level 3, 16 codegen units, no LTO) | none |

How these flags reach the C libraries: `cc` passes `-Ctarget-feature` on to PQClean and mldsa-native as `-m` flags, and
AWS-LC's C follows them too (its SSE4 and VEX instruction counts rise with `+sse4.1` and `+avx`); liboqs is built by
CMake in Release mode with its own flags. The AVX2 code of every C library and libcrux's AVX2 backend is compiled for
AVX2 whatever the flags (with its own `-mavx2` or `target_feature`) and picked at run time. The profile still matters to
the Rust code around it: libcrux's AVX2 keygen takes 66 µs in the release build and 40 µs under nearcore's profile.

## Results, x86_64

µs per call; "(0.30×)" is time relative to ours, below 1 is faster than ours. † = signing with the library's own
randomness, compared with ours signing with fresh randomness. "spread" is the largest min-to-max range over passes in
the row.

### nearcore's profile and flags (no AVX2 at compile time)

| ML-DSA-65, µs (× ours) | keygen | sign | verify | spread |
|---|---|---|---|---|
| ours | 120.9 | 383.5; fresh rnd 385.5 † | 57.7 | 1.0% |
| rustcrypto | 341.9 (2.83×) | 1332 (3.47×) | 223.1 (3.87×) | 0.5% |
| fips204 | 313.4 (2.59×) | 865.2 (2.25×) | 178.6 (3.10×) | 0.2% |
| libcrux-portable | 134.6 (1.11×) | 516.6 (1.35×) | 126.9 (2.20×) | 0.3% |
| libcrux-avx2 | 40.1 (0.33×) | 125.4 (0.33×) | 41.1 (0.71×) | 1.1% |
| pqcrypto-clean | 148.9 (1.23×) | 616.3 (1.60×) † | 146.1 (2.53×) | 1.8% |
| pqcrypto-avx2 | 35.7 (0.30×) | 100.2 (0.26×) † | 35.9 (0.62×) | 1.0% |
| liboqs-avx2 | 40.9 (0.34×) | 100.9 (0.26×) | 39.9 (0.69×) | 0.5% |
| mldsa-native-portable | 99.2 (0.82×) | 305.8 (0.80×) | 87.8 (1.52×) | 0.2% |
| mldsa-native-avx2 | 34.8 (0.29×) | 96.9 (0.25×) | 34.4 (0.60×) | 1.0% |
| aws-lc-rs | 42.9 (0.35×) | 154.1 (0.40×) † | 36.9 (0.64×) | 1.0% |

| time / ours time | keygen 44 / 65 / 87 | sign 44 / 65 / 87 | verify 44 / 65 / 87 |
|---|---|---|---|
| rustcrypto | 4.27 / 2.83 / 3.69 | 3.40 / 3.47 / 3.39 | 3.80 / 3.87 / 3.61 |
| fips204 | 3.68 / 2.59 / 3.25 | 2.22 / 2.25 / 2.26 | 2.92 / 3.10 / 3.04 |
| libcrux-portable | 1.31 / 1.11 / 1.43 | 1.31 / 1.35 / 1.39 | 1.96 / 2.20 / 2.15 |
| libcrux-avx2 | 0.44 / 0.33 / 0.47 | 0.34 / 0.33 / 0.36 | 0.66 / 0.71 / 0.68 |
| pqcrypto-clean | 1.60 / 1.23 / 1.64 | 1.70† / 1.60† / 1.69† | 2.45 / 2.53 / 2.50 |
| pqcrypto-avx2 | 0.40 / 0.30 / 0.42 | 0.26† / 0.26† / 0.26† | 0.58 / 0.62 / 0.59 |
| liboqs-avx2 | 0.45 / 0.34 / 0.49 | 0.26 / 0.26 / 0.28 | 0.61 / 0.69 / 0.68 |
| mldsa-native-portable | 0.98 / 0.82 / 1.06 | 0.84 / 0.80 / 0.85 | 1.44 / 1.52 / 1.52 |
| mldsa-native-avx2 | 0.39 / 0.29 / 0.41 | 0.27 / 0.25 / 0.26 | 0.55 / 0.60 / 0.57 |
| aws-lc-rs | 0.48 / 0.35 / 0.48 | 0.43† / 0.40† / 0.47† | 0.59 / 0.64 / 0.61 |

### nearcore's flags plus `+avx,+avx2`

| ML-DSA-65, µs (× ours) | keygen | sign | verify | spread |
|---|---|---|---|---|
| ours | 95.1 | 307.3; fresh rnd 308.0 † | 38.2 | 0.5% |
| rustcrypto | 341.5 (3.59×) | 1337 (4.35×) | 223.1 (5.84×) | 0.5% |
| fips204 | 307.5 (3.23×) | 845.4 (2.75×) | 177.0 (4.64×) | 0.4% |
| libcrux-portable | 129.3 (1.36×) | 395.3 (1.28×) | 113.8 (2.98×) | 0.4% |
| libcrux-avx2 | 40.2 (0.42×) | 126.0 (0.41×) | 40.8 (1.07×) | 2.5% |
| pqcrypto-clean | 144.6 (1.52×) | not resolved (7 passes, spread 5.3%) † | 142.0 (3.72×) | 5.3% |
| pqcrypto-avx2 | 35.7 (0.37×) | 99.6 (0.32×) † | 35.8 (0.94×) | 0.9% |
| liboqs-avx2 | 40.9 (0.43×) | 101.3 (0.33×) | 40.0 (1.05×) | 1.0% |
| mldsa-native-portable | 99.1 (1.04×) | 313.8 (1.02×) | 88.9 (2.33×) | 0.7% |
| mldsa-native-avx2 | 34.8 (0.37×) | 97.0 (0.32×) | 34.4 (0.90×) | 1.3% |
| aws-lc-rs | 42.5 (0.45×) | 152.6 (0.50×) † | 36.7 (0.96×) | 1.5% |

| time / ours time | keygen 44 / 65 / 87 | sign 44 / 65 / 87 | verify 44 / 65 / 87 |
|---|---|---|---|
| rustcrypto | 5.03 / 3.59 / 5.09 | 4.17 / 4.35 / 4.38 | 5.71 / 5.84 / 5.70 |
| fips204 | 4.44 / 3.23 / 4.47 | 2.63 / 2.75 / 2.84 | 4.41 / 4.64 / 4.80 |
| libcrux-portable | 1.43 / 1.36 / 1.82 | 1.26 / 1.28 / 1.38 | 2.65 / 2.98 / 3.04 |
| libcrux-avx2 | 0.51 / 0.42 / 0.63 | 0.40 / 0.41 / 0.45 | n/r / 1.07 / n/r |
| pqcrypto-clean | 1.83 / 1.52 / 2.24 | 1.95† / n/r / 2.09† | 3.51 / 3.72 / 3.92 |
| pqcrypto-avx2 | 0.48 / 0.37 / 0.57 | 0.32† / 0.32† / 0.33† | n/r / 0.94 / 0.93 |
| liboqs-avx2 | 0.53 / 0.43 / 0.67 | 0.32 / 0.33 / 0.36 | 0.92 / 1.05 / 1.07 |
| mldsa-native-portable | 1.17 / 1.04 / 1.46 | 1.05 / 1.02 / 1.11 | 2.19 / 2.33 / 2.43 |
| mldsa-native-avx2 | 0.46 / 0.37 / 0.56 | 0.33 / 0.32 / 0.33 | 0.82 / 0.90 / 0.91 |
| aws-lc-rs | 0.56 / 0.45 / 0.66 | 0.53† / 0.50† / 0.58† | 0.88 / 0.96 / 0.95 |

### cargo's release profile, no RUSTFLAGS (baseline x86-64)

| ML-DSA-65, µs (× ours) | keygen | sign | verify | spread |
|---|---|---|---|---|
| ours | 127.8 | 556.4; fresh rnd 557.7 † | 71.6 | 0.2% |
| rustcrypto | 355.4 (2.78×) | 1364 (2.45×) | 245.1 (3.42×) | 0.6% |
| fips204 | 289.1 (2.26×) | 662.4 (1.19×) | 171.2 (2.39×) | 0.4% |
| libcrux-portable | 140.8 (1.10×) | 507.7 (0.91×) | 130.0 (1.81×) | 0.8% |
| libcrux-avx2 | 65.5 (0.51×) | 163.0 (0.29×) | 68.3 (0.95×) | 0.7% |
| pqcrypto-clean | 159.6 (1.25×) | 646.2 (1.16×) † | 157.9 (2.21×) | 2.8% |
| pqcrypto-avx2 | 36.6 (0.29×) | 103.4 (0.19×) † | 37.0 (0.52×) | 1.7% |
| liboqs-avx2 | 41.0 (0.32×) | 100.8 (0.18×) | 40.0 (0.56×) | 0.6% |
| mldsa-native-portable | 121.2 (0.95×) | 469.7 (0.84×) | 116.4 (1.63×) | 0.4% |
| mldsa-native-avx2 | 36.0 (0.28×) | 101.0 (0.18×) | 36.1 (0.50×) | 0.7% |
| aws-lc-rs | 43.9 (0.34×) | 166.1 (0.30×) † | 37.6 (0.53×) | 1.3% |

| time / ours time | keygen 44 / 65 / 87 | sign 44 / 65 / 87 | verify 44 / 65 / 87 |
|---|---|---|---|
| rustcrypto | 3.29 / 2.78 / 2.91 | 2.55 / 2.45 / 2.40 | 3.28 / 3.42 / 3.32 |
| fips204 | 2.63 / 2.26 / 2.38 | 1.25 / 1.19 / 1.18 | 2.17 / 2.39 / 2.45 |
| libcrux-portable | 1.06 / 1.10 / 1.16 | 0.92 / 0.91 / 0.92 | 1.59 / 1.81 / 1.82 |
| libcrux-avx2 | 0.52 / 0.51 / 0.65 | 0.30 / 0.29 / 0.32 | 0.83 / 0.95 / 0.96 |
| pqcrypto-clean | 1.29 / 1.25 / 1.35 | 1.22† / 1.16† / 1.20† | 2.02 / 2.21 / 2.21 |
| pqcrypto-avx2 | 0.32 / 0.29 / 0.33 | 0.19† / 0.19† / 0.18† | 0.48 / 0.52 / 0.50 |
| liboqs-avx2 | 0.35 / 0.32 / 0.37 | 0.19 / 0.18 / 0.19 | 0.49 / 0.56 / 0.56 |
| mldsa-native-portable | 0.97 / 0.95 / 1.01 | 0.91 / 0.84 / 0.82 | 1.54 / 1.63 / 1.63 |
| mldsa-native-avx2 | 0.31 / 0.28 / 0.32 | 0.20 / 0.18 / 0.18 | 0.45 / 0.50 / 0.49 |
| aws-lc-rs | 0.38 / 0.34 / 0.38 | 0.34† / 0.30† / 0.33† | 0.49 / 0.53 / 0.51 |

## What changed on December 5

The December 4 run built every library's cells, including an aws-lc-rs key pair, in every timing process. In the
`release` build that left the upper ymm state dirty before any cell ran, so all legacy-SSE code was timed in the slow
state; how much that cost each library depends on how much of its time goes to SSE instructions. The rerun builds only the timed implementation's cells, and the guard above confirms the state was clean. The
library code, versions, machine and acceptance rule are unchanged. Published numbers that moved, `release` build:

- **ours:** 24% to 42% faster on every cell. ML-DSA-65 keygen 167.5 → 127.8 µs, sign 791.2 → 556.4 µs, verify 115.3 →
  71.6 µs; the prepared verifying key 33.3 → 21.5 µs. Every "× ours" ratio in the release tables rises accordingly.
- **fips204:** 5% to 19% faster (ML-DSA-65 keygen 330.9 → 289.1, sign 778.7 → 662.4, verify 183.7 → 171.2 µs).
- **RustCrypto and libcrux portable:** sign up to 3.3% faster; other cells within 3%.
- **Every other cell** (the C libraries, portable and AVX2, and libcrux's AVX2 backend): within 3.2%, except libcrux's
  AVX2 ML-DSA-87 keygen, 103.3 → 114.1 µs (+10.5%).
- **Newly resolved:** pqcrypto-avx2 ML-DSA-65 sign (103.4 µs), mldsa-native-avx2 ML-DSA-65 verify (36.1 µs), and seven
  ML-DSA-44, ML-DSA-87 and prepared-key cells.

The VEX builds (`nearcore`, `nearcore-avx2`) were rerun with the same harness and every cell that resolved both times is
within 3% of December 4, except three: under nearcore's profile, our ML-DSA-87 signing-key build, 104.2 → 91.5 µs; with
AVX2, our ML-DSA-44 keygen, 40.0 → 44.1 µs, and libcrux portable's ML-DSA-65 keygen, 123.1 → 129.3 µs. For ML-DSA-65,
PQClean's clean C keygen and sign under nearcore's profile and libcrux's AVX2 sign with AVX2 now resolve (148.9, 616.3
and 126.0 µs), and PQClean's clean C sign with AVX2 no longer does (spread 5.3%); a few ML-DSA-44 and ML-DSA-87 cells
changed status the same way. The upper-state effect does not apply to VEX code, so these are run-to-run differences.

## Results, aarch64 macOS

Pending. A run on the Apple M5 Pro with this harness and these versions (5 passes, `release` and `nearcore`) did pass the
interop gate. The timing did not meet the acceptance rule: the machine had other work running (load average 2 to 4.4),
the aws-lc-rs control's spread reached 4.3% under nearcore's profile, and most portable cells did not resolve. macOS has
no contention monitor. These numbers are not published; the aarch64 tables will be added after a run on a quiet machine.

## Prepared and cached keys (x86_64)

Here the key object is built once, outside the timed call: the right comparison for a caller that signs or verifies
many times with one key. "Relative" is against our one-shot call of the same operation in the same variant. What each
library's kept key holds differs: ours and RustCrypto keep the expanded matrix Â, fips204 and aws-lc-rs recompute it on
every call.

| ML-DSA-65 cell | operation | nearcore, µs (relative) | nearcore + AVX2 | release |
|---|---|---|---|---|
| ours, prepared verifying key | verify | 14.4 (0.25×) | 10.8 (0.28×) | 21.5 (0.30×) |
| ours, building the verifying key | build | 43.7 | 27.7 | 50.3 |
| ours, prepared signing key | sign, rnd = 0 | 329.7 (0.86×) | 269.5 (0.88×) | 495.0 (0.89×) |
| ours, prepared signing key | sign, fresh rnd † | 329.5 (0.85×) | 264.9 (0.86×) | 495.4 (0.89×) |
| ours, building the signing key | build | 56.0 | 38.2 | 65.9 |
| RustCrypto, cached verifying key | verify | 124.8 (2.16×) | 124.9 (3.27×) | 135.9 (1.90×) |
| RustCrypto, cached signing key | sign, rnd = 0 | 1180 (3.08×) | 1191 (3.87×) | 1196 (2.15×) |
| RustCrypto, keygen to a seed only | keygen | 310.6 (2.57×) | 310.0 (3.26×) | 327.8 (2.56×) |
| fips204, cached verifying key | verify | 149.0 (2.58×) | 149.3 (3.91×) | 145.8 (2.04×) |
| fips204, cached signing key | sign, rnd = 0 | 810.1 (2.11×) | 788.0 (2.57×) | 617.9 (1.11×) |
| aws-lc-rs, building the key pair from sk bytes | build | 33.1 | 32.6 | 34.1 |
| aws-lc-rs, kept key pair | sign, own randomness † | 120.7 (0.31×) | 120.4 (0.39×) | 131.8 (0.24×) |
| aws-lc-rs, keygen without exporting sk | keygen | 41.8 (0.35×) | 41.7 (0.44×) | 43.2 (0.34×) |

libcrux, pqcrypto-mldsa, liboqs and mldsa-native take the key as bytes on every call and have no prepared form.
The aws-lc-rs key-pair build is what its one-shot sign repeats on every call. Per-set tables:
`python3 -I bench/xlib/xtable.py time bench/results/2026-12-05-build-flags/linux VARIANT`.

## Peak stack (x86_64, nearcore's profile and flags)

Measured by stack painting. The figures include the caller's output buffers: pk + sk, which is 6.0 KB for ML-DSA-65, or
the signature, 3.3 KB. Heap is not measured: RustCrypto, PQClean, aws-lc-rs and liboqs allocate inside some calls, so
their figures are stack only. Each cell is ML-DSA-44 / 65 / 87; KB = 1000 bytes.

| library | keygen | sign | verify | build the key object |
|---|---|---|---|---|
| ours | 59.0 / 102.2 / 152.1 | 85.1 / 125.2 / 181.7 | 63.6 / 90.2 / 131.1 | – |
| rustcrypto | 89.7 / 126.3 / 162.7 | 96.2 / 141.1 / 182.6 | 50.7 / 67.1 / 73.5 | – |
| fips204 | 102.7 / 159.8 / 243.2 | 119.4 / 176.8 / 268.1 | 87.3 / 131.3 / 204.0 | – |
| libcrux-portable | 51.6 / 76.3 / 114.1 | 85.5 / 123.0 / 178.2 | 44.0 / 63.5 / 96.2 | – |
| libcrux-avx2 | 54.6 / 79.3 / 117.1 | 88.4 / 129.9 / 181.0 | 44.6 / 65.1 / 97.9 | – |
| pqcrypto-clean | 47.8 / 75.1 / 115.7 | 57.3 / 86.7 / 132.3 | 36.6 / 58.1 / 93.2 | – |
| pqcrypto-avx2 | 35.1 / 46.6 / 59.3 | 58.6 / 92.6 / 131.2 | 25.1 / 29.7 / 38.1 | – |
| liboqs-avx2 | 31.6 / 41.0 / 52.2 | 54.3 / 85.9 / 122.3 | 21.9 / 25.0 / 31.4 | – |
| mldsa-native-portable | 36.2 / 56.9 / 87.5 | 55.3 / 81.7 / 122.3 | 30.4 / 47.0 / 74.7 | – |
| mldsa-native-avx2 | 36.7 / 57.3 / 87.9 | 56.2 / 82.1 / 122.8 | 30.8 / 47.4 / 75.2 | – |
| aws-lc-rs | 37.2 / 58.0 / 89.0 | 56.4 / 84.5 / 124.1 | 31.6 / 48.3 / 76.0 | – |
| ours+prepared-vk | – | – | 30.0 / 37.1 / 48.4 | – |
| ours+verifying-key | – | – | – | 70.7 / 111.7 / 168.0 |
| ours+prepared-sk | – | 56.0 / 76.7 / 100.4 | – | – |
| ours+signing-key | – | – | – | 82.1 / 126.1 / 197.8 |

Our one-shot verify uses 90 KB for ML-DSA-65, more than every library here except fips204: the 4-way verify keeps four
Keccak states and its whole chain in one frame. With a prepared key it uses 37 KB. The other variants are in the results
directory. The December 5 build gives the same table as December 4.

## Binary size (x86_64)

How much a stripped binary grows when it adds ML-DSA-65 keygen, sign and verify through each library
(`bench/xlib/src/bin/size-*.rs`), from the December 4 build
([`size-*.tsv`](bench/results/2026-12-04-cross-library/README.md)); the library code has not changed since. The baseline is a stripped binary that does none of it: 292 KB with nearcore's profile,
339 KB with cargo's release profile.

| library | added, nearcore's profile (KB) | added, release profile (KB) |
|---|---|---|
| RustCrypto `ml-dsa` | 95 | 106 |
| pqcrypto-mldsa (clean and avx2 builds) | 104 | 106 |
| **ml-dsa-lean** | **144** | **149** |
| liboqs (ML-DSA only) | 158 | 159 |
| fips204 | 171 | 259 |
| libcrux-ml-dsa (portable and AVX2) | 404 | 474 |
| aws-lc-rs (all of AWS-LC's libcrypto that links in) | 2537 | 2540 |

mldsa-native has no size probe.

## Reproduce

On a Linux x86_64 machine with cmake, clang (for bindgen) and a C compiler, from the repository root:

    cd bench/xlib
    bash xb.sh build OUT && bash xb.sh run OUT 7 && bash xb.sh stack OUT
    bash xb.sh size OUT nearcore && bash xb.sh size OUT release
    python3 -I xtable.py check OUT release nearcore nearcore-avx2    # completeness and the upper-state guard
    python3 -I xtable.py control OUT nearcore     # the aws-lc-rs control and dropped passes
    python3 -I xtable.py doc OUT nearcore 65      # the tables above; also nearcore-avx2, release
    python3 -I xtable.py time OUT nearcore        # every cell, every set, with the prepared-key extras
    python3 -I xtable.py stack OUT nearcore
    bash diag.sh OUT release                      # the stability diagnostic

On macOS the variants are `release` and `nearcore`. Numbers from a machine with other work running are not comparable;
the contention filter and the acceptance rule catch much of it on Linux, but not everything.
