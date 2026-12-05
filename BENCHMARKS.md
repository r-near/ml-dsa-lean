# Benchmarks: ml-dsa-lean and other ML-DSA libraries

This page compares the speed of ml-dsa-lean 0.3.0 with the ML-DSA libraries a Rust user would likely consider, and lists
what each library claims about its own assurance. The numbers come from one run on December 4, 2026. The harness is
[`bench/xlib`](bench/xlib/README.md), and the raw results are in
[`bench/results/2026-12-04-cross-library/`](bench/results/2026-12-04-cross-library/README.md).

## Short reading

- **Hand-vectorized libraries are faster at keygen and signing.** On x86_64, five libraries ship hand-written AVX2 code and
  pick it at run time: mldsa-native, liboqs, PQClean (through pqcrypto-mldsa), libcrux and AWS-LC (through aws-lc-rs).
  - **Under nearcore's flags** (no AVX2 at compile time) they take 0.29× to 0.49× of our time for keygen, 0.25× to 0.46×
    for signing and 0.55× to 0.71× for verify.
  - **With AVX2 at compile time** (nearcore's flags plus `+avx,+avx2`) they take 0.36× to 0.67× for keygen and 0.32× to
    0.59× for signing, and our verify is close to theirs (0.82× to 1.07×).
- **Why we are slower.** The crate is `#![forbid(unsafe_code)]`, and the proof is about plain Rust loops. So it has no
  intrinsics, no assembly and no run-time CPU dispatch; its SIMD code is whatever LLVM auto-vectorizes for the target
  features it is built with. Keygen, signing and verify sample the matrix with four Keccak states side by side (0.3.0), and
  verify keeps up once AVX2 is on. The others also run the masks and the NTTs in hand-vectorized code.
- **Against other portable code** (nearcore's flags, with or without AVX2), ours is ahead.
  - RustCrypto takes 2.9× to 5.9× our time, fips204 2.2× to 4.9×.
  - libcrux's portable backend takes 1.1× to 1.8× our time for keygen, 1.2× to 1.4× for signing and 2.0× to 3.0× for
    verify.
  - PQClean's clean C (pqcrypto-mldsa) takes 1.5× to 2.2× our time for keygen, 1.7× to 2.1× for signing and 2.4× to
    3.9× for verify.
  - mldsa-native's portable C is the one exception: under nearcore's flags it signs in 0.79× to 0.84× of our time and
    is level at keygen (0.85× to 1.07×), but its verify takes 1.4× to 1.5× ours. With AVX2 at compile time we are level
    or ahead.
- **Default flags hurt us more.** With cargo's defaults on x86_64 (baseline x86-64, SSE2 only), our ML-DSA-65 sign takes
  791 µs against 387 µs with nearcore's flags, and verify 115 against 58 µs. The C libraries' AVX2 paths are built for AVX2
  whatever the flags, so in this build they take 0.13× to 0.35× of our time (libcrux's AVX2 backend 0.21× to 0.59×), and
  libcrux portable, mldsa-native portable and PQClean's clean C sign faster than we do. As a pointer only: in the
  earlier pilot, one in-process run with just `-Ctarget-feature=+fma` took our sign from 794 to 459 µs
  ([pilot](bench/results/2026-12-04-cross-library/pilot/README.md)); that was not re-measured here.
- **Prepared keys.** A caller that keeps a prepared verifying key gets ML-DSA-65 verify in 14.3 µs under nearcore's flags
  and 10.8 µs with AVX2, about a quarter of our one-shot verify. "Prepared and cached keys" has the details.
- **aws-lc-rs signing from key bytes pays for a public-key check.** Building its key pair from the secret key recomputes
  and compares the public key, 33 µs of its 154 µs ML-DSA-65 sign; with the key pair kept, it signs in 120 µs.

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
- **One process per implementation.** Each pass runs the interop gate in its own process, then each implementation in its
  own fresh process, in an order shuffled per pass. In one shared process, the baseline (SSE2) build of our crate and of
  fips204 ran in two speed states, up to 1.4× apart, depending on which libraries' AVX2 code had run before
  ([why](bench/xlib/README.md#process-state-why-one-process-per-implementation)).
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
  ratio tables). A ratio must pass the same rule on its own paired passes, or it reads "n/r". The control is aws-lc-rs keygen and verify, the same C code in every variant: its spread was at most
  1.0% under nearcore's flags, 1.7% with AVX2 and 3.7% in the default build. That 3.7% cell (ML-DSA-44 verify) would
  itself fail the 3% bound; the other release control cells are at most 1.2%. So in the release build, ML-DSA-44
  differences of a few percent are within the noise.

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

How these flags reach the C libraries: `cc` passes `-Ctarget-feature` on to PQClean and mldsa-native as `-m` flags;
liboqs and AWS-LC are built by CMake in Release mode with their own flags. The AVX2 code of every C library and libcrux's
AVX2 backend is compiled for AVX2 whatever the flags (with its own `-mavx2` or `target_feature`) and picked at run time.
The profile still matters to the Rust code around it: libcrux's AVX2 keygen takes 66 µs in the release build and 41 µs
under nearcore's profile.

## Results, x86_64

µs per call; "(0.30×)" is time relative to ours, below 1 is faster than ours. † = signing with the library's own
randomness, compared with ours signing with fresh randomness. "spread" is the largest min-to-max range over passes in
the row.

### nearcore's profile and flags (no AVX2 at compile time)

| ML-DSA-65, µs (× ours) | keygen | sign | verify | spread |
|---|---|---|---|---|
| ours | 117.7 | 386.7; fresh rnd 387.5 † | 57.7 | 0.3% |
| rustcrypto | 344.5 (2.93×) | 1336 (3.46×) | 223.7 (3.88×) | 1.4% |
| fips204 | 313.5 (2.67×) | 866.8 (2.24×) | 179.5 (3.11×) | 1.8% |
| libcrux-portable | 134.4 (1.14×) | 517.9 (1.34×) | 126.9 (2.20×) | 1.5% |
| libcrux-avx2 | 40.7 (0.35×) | 125.7 (0.33×) | 41.1 (0.71×) | 1.9% |
| pqcrypto-clean | not resolved (7 passes, spread 4.4%) | not resolved (7 passes, spread 7.1%) † | 145.1 (2.52×) | 7.1% |
| pqcrypto-avx2 | 35.8 (0.30×) | 99.7 (0.26×) † | 35.8 (0.62×) | 2.6% |
| liboqs-avx2 | 40.9 (0.35×) | 101.0 (0.26×) | 40.2 (0.70×) | 0.9% |
| mldsa-native-portable | 99.5 (0.85×) | 305.6 (0.79×) | 88.3 (1.53×) | 0.9% |
| mldsa-native-avx2 | 34.7 (0.29×) | 97.3 (0.25×) | 34.7 (0.60×) | 2.8% |
| aws-lc-rs | 42.1 (0.36×) | 153.7 (0.40×) † | 36.5 (0.63×) | 0.9% |

| time / ours time | keygen 44 / 65 / 87 | sign 44 / 65 / 87 | verify 44 / 65 / 87 |
|---|---|---|---|
| rustcrypto | 4.30 / 2.93 / 3.73 | 3.43 / 3.46 / 3.37 | 3.79 / 3.88 / 3.61 |
| fips204 | 3.72 / 2.67 / 3.30 | 2.23 / 2.24 / 2.24 | 2.92 / 3.11 / 3.05 |
| libcrux-portable | 1.32 / 1.14 / 1.45 | 1.32 / 1.34 / 1.38 | 1.96 / 2.20 / 2.14 |
| libcrux-avx2 | 0.44 / 0.35 / 0.47 | 0.34 / 0.33 / 0.35 | 0.67 / 0.71 / 0.68 |
| pqcrypto-clean | 1.60 / n/r / 1.64 | 1.67† / n/r / 1.67† | 2.42 / 2.52 / 2.47 |
| pqcrypto-avx2 | 0.41 / 0.30 / 0.42 | 0.26† / 0.26† / 0.26† | n/r / 0.62 / 0.59 |
| liboqs-avx2 | 0.45 / 0.35 / 0.49 | 0.27 / 0.26 / 0.28 | 0.62 / 0.70 / 0.67 |
| mldsa-native-portable | 0.99 / 0.85 / 1.07 | 0.84 / 0.79 / 0.84 | 1.44 / 1.53 / 1.52 |
| mldsa-native-avx2 | 0.39 / 0.29 / 0.41 | 0.27 / 0.25 / 0.26 | 0.55 / 0.60 / 0.57 |
| aws-lc-rs | 0.48 / 0.36 / 0.49 | 0.43† / 0.40† / 0.46† | 0.58 / 0.63 / 0.60 |

### nearcore's flags plus `+avx,+avx2`

| ML-DSA-65, µs (× ours) | keygen | sign | verify | spread |
|---|---|---|---|---|
| ours | 95.4 | 306.3; fresh rnd 308.7 † | 38.1 | 0.2% |
| rustcrypto | 342.3 (3.59×) | 1340 (4.37×) | 223.7 (5.87×) | 1.0% |
| fips204 | 310.0 (3.25×) | 844.1 (2.75×) | 177.2 (4.65×) | 0.4% |
| libcrux-portable | 123.1 (1.29×) | 396.2 (1.29×) | 114.7 (3.01×) | 2.8% |
| libcrux-avx2 | 40.2 (0.42×) | not resolved (4 passes, spread 3.1%) | 40.6 (1.07×) | 3.1% |
| pqcrypto-clean | 145.2 (1.52×) | 602.5 (1.97×) † | 142.2 (3.73×) | 3.0% |
| pqcrypto-avx2 | 35.6 (0.37×) | 99.3 (0.32×) † | 35.7 (0.94×) | 1.4% |
| liboqs-avx2 | 41.0 (0.43×) | 100.9 (0.33×) | 39.9 (1.05×) | 0.7% |
| mldsa-native-portable | 99.0 (1.04×) | 312.8 (1.02×) | 88.6 (2.32×) | 0.3% |
| mldsa-native-avx2 | 34.7 (0.36×) | 97.0 (0.32×) | 34.4 (0.90×) | 0.9% |
| aws-lc-rs | 41.8 (0.44×) | 151.8 (0.49×) † | 36.1 (0.95×) | 1.2% |

| time / ours time | keygen 44 / 65 / 87 | sign 44 / 65 / 87 | verify 44 / 65 / 87 |
|---|---|---|---|
| rustcrypto | 5.57 / 3.59 / 5.05 | 4.14 / 4.37 / 4.36 | 5.71 / 5.87 / 5.69 |
| fips204 | 4.93 / 3.25 / 4.43 | 2.63 / 2.75 / n/r | 4.41 / 4.65 / 4.81 |
| libcrux-portable | 1.55 / 1.29 / 1.81 | 1.24 / 1.29 / 1.37 | 2.65 / 3.01 / 3.04 |
| libcrux-avx2 | n/r / 0.42 / 0.62 | 0.40 / n/r / 0.45 | 0.98 / 1.07 / n/r |
| pqcrypto-clean | 2.03 / 1.52 / 2.22 | 1.95† / 1.97† / 2.14† | 3.51 / 3.73 / 3.92 |
| pqcrypto-avx2 | 0.52 / 0.37 / 0.57 | 0.32† / 0.32† / 0.34† | n/r / 0.94 / 0.93 |
| liboqs-avx2 | 0.58 / 0.43 / 0.67 | 0.32 / 0.33 / 0.36 | 0.92 / 1.05 / 1.07 |
| mldsa-native-portable | 1.30 / 1.04 / 1.46 | 1.04 / 1.02 / 1.11 | 2.18 / 2.32 / 2.42 |
| mldsa-native-avx2 | 0.50 / 0.36 / 0.57 | 0.32 / 0.32 / 0.33 | 0.82 / 0.90 / 0.91 |
| aws-lc-rs | 0.61 / 0.44 / 0.65 | 0.52† / 0.49† / 0.59† | 0.87 / 0.95 / 0.94 |

### cargo's release profile, no RUSTFLAGS (baseline x86-64)

| ML-DSA-65, µs (× ours) | keygen | sign | verify | spread |
|---|---|---|---|---|
| ours | 167.5 | 791.2; fresh rnd 796.9 † | 115.3 | 1.1% |
| rustcrypto | 358.5 (2.14×) | 1404 (1.77×) | 248.8 (2.16×) | 0.6% |
| fips204 | 330.9 (1.98×) | 778.7 (0.98×) | 183.7 (1.59×) | 0.4% |
| libcrux-portable | 142.3 (0.85×) | 522.5 (0.66×) | 131.7 (1.14×) | 0.4% |
| libcrux-avx2 | 65.6 (0.39×) | 163.1 (0.21×) | 68.4 (0.59×) | 0.6% |
| pqcrypto-clean | 159.9 (0.95×) | 662.4 (0.83×) † | 158.3 (1.37×) | 3.6% |
| pqcrypto-avx2 | 36.5 (0.22×) | not resolved (4 passes, spread 7.4%) † | 37.1 (0.32×) | 7.4% |
| liboqs-avx2 | 40.9 (0.24×) | 100.8 (0.13×) | 40.2 (0.35×) | 0.2% |
| mldsa-native-portable | 123.3 (0.74×) | 479.7 (0.61×) | 117.6 (1.02×) | 0.5% |
| mldsa-native-avx2 | 36.0 (0.21×) | 101.0 (0.13×) | not resolved (6 passes, spread 3.3%) | 3.3% |
| aws-lc-rs | 44.5 (0.27×) | 168.4 (0.21×) † | 38.1 (0.33×) | 0.9% |

| time / ours time | keygen 44 / 65 / 87 | sign 44 / 65 / 87 | verify 44 / 65 / 87 |
|---|---|---|---|
| rustcrypto | 2.45 / 2.14 / 2.11 | 1.82 / 1.77 / 1.77 | 2.10 / 2.16 / 2.05 |
| fips204 | 2.30 / 1.98 / 1.92 | 1.07 / 0.98 / 0.98 | 1.52 / 1.59 / 1.59 |
| libcrux-portable | 0.79 / 0.85 / 0.84 | 0.67 / 0.66 / 0.68 | 1.02 / 1.14 / 1.12 |
| libcrux-avx2 | 0.38 / 0.39 / 0.42 | 0.21 / 0.21 / 0.23 | 0.53 / 0.59 / 0.58 |
| pqcrypto-clean | 0.95 / 0.95 / 0.97 | 0.87† / 0.83† / n/r | n/r / 1.37 / 1.34 |
| pqcrypto-avx2 | 0.23 / 0.22 / 0.23 | 0.14† / n/r / n/r | 0.30 / 0.32 / 0.30 |
| liboqs-avx2 | 0.25 / 0.24 / 0.27 | 0.13 / 0.13 / 0.13 | 0.31 / 0.35 / 0.34 |
| mldsa-native-portable | 0.72 / 0.74 / 0.73 | 0.65 / 0.61 / 0.60 | 0.99 / 1.02 / 1.00 |
| mldsa-native-avx2 | 0.23 / 0.21 / 0.23 | 0.14 / 0.13 / 0.13 | 0.29 / n/r / 0.29 |
| aws-lc-rs | 0.28 / 0.27 / 0.28 | 0.24† / 0.21† / n/r | n/r / 0.33 / 0.32 |

In this variant one control cell, aws-lc-rs ML-DSA-44 verify, has a 3.7% spread, over the 3% bound (see Method).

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
| ours, prepared verifying key | verify | 14.3 (0.25×) | 10.8 (0.28×) | 33.3 (0.29×) |
| ours, building the verifying key | build | 43.9 | 27.8 | 82.5 |
| ours, prepared signing key | sign, rnd = 0 | 325.1 (0.84×) | 268.0 (0.87×) | 682.7 (0.86×) |
| ours, prepared signing key | sign, fresh rnd † | 325.7 (0.84×) | 264.1 (0.86×) | not resolved |
| ours, building the signing key | build | 56.3 | 37.4 | 111.2 |
| RustCrypto, cached verifying key | verify | 125.2 (2.17×) | 125.0 (3.28×) | 139.6 (1.21×) |
| RustCrypto, cached signing key | sign, rnd = 0 | 1183.5 (3.06×) | 1187.4 (3.88×) | 1234.7 (1.56×) |
| RustCrypto, keygen to a seed only | keygen | 311.6 (2.65×) | 310.2 (3.25×) | 329.2 (1.97×) |
| fips204, cached verifying key | verify | 149.6 (2.59×) | 149.6 (3.93×) | 155.3 (1.35×) |
| fips204, cached signing key | sign, rnd = 0 | 811.3 (2.10×) | 788.8 (2.57×) | 728.3 (0.92×) |
| aws-lc-rs, building the key pair from sk bytes | build | 32.6 | 32.2 | 34.6 |
| aws-lc-rs, kept key pair | sign, own randomness † | 119.8 (0.31×) | 119.1 (0.38×) | not resolved |
| aws-lc-rs, keygen without exporting sk | keygen | 41.8 (0.36×) | 41.1 (0.43×) | 43.8 (0.26×) |

libcrux, pqcrypto-mldsa, liboqs and mldsa-native take the key as bytes on every call and have no prepared form.
The aws-lc-rs key-pair build is what its one-shot sign repeats on every call. Per-set tables:
`python3 -I bench/xlib/xtable.py time bench/results/2026-12-04-cross-library/linux VARIANT`.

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
directory.

## Binary size (x86_64)

How much a stripped binary grows when it adds ML-DSA-65 keygen, sign and verify through each library
(`bench/xlib/src/bin/size-*.rs`). The baseline is a stripped binary that does none of it: 292 KB with nearcore's profile,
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
    python3 -I xtable.py check OUT release nearcore nearcore-avx2
    python3 -I xtable.py control OUT nearcore     # the aws-lc-rs control and dropped passes
    python3 -I xtable.py doc OUT nearcore 65      # the tables above; also nearcore-avx2, release
    python3 -I xtable.py time OUT nearcore        # every cell, every set, with the prepared-key extras
    python3 -I xtable.py stack OUT nearcore
    bash diag.sh OUT release                      # the stability diagnostic

On macOS the variants are `release` and `nearcore`. Numbers from a machine with other work running are not comparable;
the contention filter and the acceptance rule catch much of it on Linux, but not everything.
