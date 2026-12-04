# Benchmarks: ml-dsa-lean and other ML-DSA libraries

> **Pilot numbers.** Every number on this page comes from a pilot run of the harness at commit b3a6444 (three passes on
> x86_64), except the cells marked ‡, which come from a check run after a harness fix. The final numbers will replace them after the next release. The macOS pilot ran on a heavily loaded machine
> (load average 20 to 130), so it shows only that the harness runs there. It gives no timing.

This page compares the speed of ml-dsa-lean with the ML-DSA libraries a Rust user would likely consider. It also lists
what each library claims about its own assurance. The harness is [`bench/xlib`](bench/xlib/README.md), and the raw
results are in [`bench/results/2026-12-04-cross-library/`](bench/results/2026-12-04-cross-library/).

## Short reading

- **Hand-vectorized libraries are faster.** On x86_64 with AVX2, five libraries ship hand-written AVX2 code: mldsa-native,
  liboqs, PQClean (through pqcrypto-mldsa), libcrux and AWS-LC (through aws-lc-rs).
  - **Keygen and sign.** They take about 0.23× to 0.41× of our time for keygen and signing, under nearcore's flags and
    under `x86-64-v3`. aws-lc-rs takes 0.37× to 0.55× for signing, measured with its own randomness.
  - **Verify.** Built with AVX2 (`x86-64-v3`), our verify takes about the same time as theirs (0.87× to 1.06×). Under
    nearcore's flags, which have no AVX2, they take 0.55× to 0.71× of our time.
- **Why we are slower.** The crate is `#![forbid(unsafe_code)]`, and the proof is about plain Rust loops. So it has no
  intrinsics, no assembly and no run-time CPU dispatch. Its SIMD code is whatever LLVM auto-vectorizes for the target
  features it is built with. Verify has one explicitly data-parallel structure, four Keccak states side by side, which
  is why it keeps up there. Keygen and signing sample the matrix with one Keccak state at a time. The others sample the
  matrix and the masks with 4-way AVX2 Keccak and use hand-vectorized NTTs.
- **Against other portable code.**
  - **RustCrypto and fips204 are slower than ours** under nearcore's flags and `x86-64-v3`. RustCrypto takes 2.3× to
    3.9× our time under nearcore's flags and 2.8× to 6.1× under `x86-64-v3`. fips204 takes 2.0× to 3.1× under
    nearcore's flags and 1.1× to 3.3× under `x86-64-v3`.
  - **libcrux's portable backend is mixed.** Its keygen takes 0.85× to 1.0× our time. Its verify takes 2.0× to 2.5× our
    time. Its signing is 1.2× ours under nearcore's flags, but 0.8× ours under `x86-64-v3`.
  - **mldsa-native's portable C is faster at keygen and signing under nearcore's flags** (0.69× to 0.79× of our time),
    but its verify takes 1.4× to 1.5× ours.
- **Default flags hurt us more.** With cargo's defaults on x86_64 (baseline x86-64, SSE2 only), our signing is about
  twice as slow as with nearcore's flags (794 against 415 µs for ML-DSA-65), and so is our verify (115 against 58 µs).
  The C libraries' AVX2 paths don't depend on build flags. So in this build they take 0.12× to 0.35× of our time, and
  libcrux portable and mldsa-native portable sign faster than we do. In a single, unrepeated diagnostic run, adding only
  `-Ctarget-feature=+fma` (which turns on AVX in LLVM) brought signing to 459 µs and verify to 58 µs. Why was not traced.
  The baseline binary also showed run-to-run and order effects of up to 1.5× in some cells (see the release results), so
  this is an observation to check, not an explanation (`pilot/README.md`).
- **Prepared keys.** A caller that keeps a prepared verifying key gets ML-DSA-65 verify in 14 µs (nearcore's flags) or
  11 µs (`x86-64-v3`), 0.25× to 0.28× of our one-shot verify. Only RustCrypto and fips204 also keep a decoded verifying
  key, at 104 to 150 µs. Section "Prepared and cached keys" has the details.

## Libraries

| library, exact version | language, code timed | keygen from a caller's seed | signing randomness from the caller | context string |
|---|---|---|---|---|
| **ml-dsa-lean** (this crate) | Rust, plain loops, no `unsafe` | yes | yes (rnd = 0 gives deterministic signing) | yes |
| [RustCrypto `ml-dsa`](https://github.com/RustCrypto/signatures/tree/ml-dsa/v0.1.2/ml-dsa) 0.1.2 | Rust | yes | yes (`sign_internal`; `sign_deterministic` / `sign_randomized`) | yes |
| [`fips204`](https://github.com/integritychain/fips204/blob/v0.5.0/README.md) 0.5.0 | Rust | yes | yes (`try_sign_with_seed`) | yes |
| [`libcrux-ml-dsa`](https://docs.rs/libcrux-ml-dsa/0.0.12/libcrux_ml_dsa/) 0.0.12 | Rust: `portable`, and AVX2 (x86_64) or "neon" (aarch64, portable arithmetic with NEON SHA-3) picked at run time | yes | yes | yes |
| [`pqcrypto-mldsa`](https://docs.rs/pqcrypto-mldsa/0.1.2/pqcrypto_mldsa/) 0.1.2 | C (PQClean): `clean`, and `avx2` / `aarch64` picked at run time | **no** (OS RNG) | **no** (OS RNG, hedged only) | yes |
| liboqs 0.13.0 ([`oqs-sys`](https://docs.rs/oqs-sys/0.11.0+liboqs-0.13.0/oqs_sys/) 0.11.0) | C (pq-crystals ref and avx2, run-time dispatch) | not through its API; the harness supplies it through `OQS_randombytes` | same (its API is hedged only) | yes |
| [mldsa-native](https://github.com/pq-code-package/mldsa-native/blob/v2.0.0/README.md) v2.0.0 | C: portable, and AVX2 on x86_64 Linux (the `crosscheck/` build) | yes | yes | yes |
| [`aws-lc-rs`](https://docs.rs/aws-lc-rs/1.18.2/aws_lc_rs/signature/index.html) 1.18.2 (aws-lc-sys 0.46.0: AWS-LC 5.11.0, whose ML-DSA is mldsa-native v2.0.0 with AWS-LC's own SHA-3) | C and assembly, run-time dispatch | yes (`from_seed`) | **no** (hedged only) | **no** (empty context only) |

aws-lc-rs 1.18.2 is the version nearcore ships; 1.19.0 is newer. mldsa-native v2.1.0 is newer than the v2.0.0 timed here.
liboqs 0.16.0 is the newest liboqs release (0.17.0-rc1 is a pre-release), but `oqs-sys` 0.11.0 is the newest Rust binding
on crates.io and bundles 0.13.0.

**FIPS 204 final.** The harness refuses to time anything until its interop gate passes for every parameter set. The gate
checks that the same seed gives byte-identical keys, and that the same key, message, context and randomness give
byte-identical signatures, in ours, RustCrypto, fips204, libcrux (both backends), liboqs and mldsa-native (both builds),
and in aws-lc-rs for keygen. It also checks that every library verifies our signatures and rejects them when tampered or
under another context, and that ours and every seeded library verify the hedged signatures from pqcrypto-mldsa and
aws-lc-rs. (pqcrypto-mldsa and aws-lc-rs are not checked against each other directly.) Our crate is proved to compute
FIPS 204 (final). So agreeing with it byte for byte, with the domain-separated M' of the final standard and contexts of 0,
1 and 255 bytes, is the evidence here that these libraries implement the final standard, not Dilithium round 3 or the
draft. The gate is described in [`bench/xlib/README.md`](bench/xlib/README.md#the-interop-gate).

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
| mldsa-native v2.0.0 | CBMC: "absence of various classes of undefined behaviour in C"; HOL-Light: "All AArch64 and x86_64 assembly is proved functionally correct and memory-safe at the object-code level" ([README](https://github.com/pq-code-package/mldsa-native/blob/v2.0.0/README.md)) | assembly proved to have secret-independent timing, with two exceptions: `rej_uniform` (public data, deliberately variable-time) and `rej_uniform_eta` ("not yet backed by proof"); tested with valgrind across compilers and options | C | C, minimal libc use |
| aws-lc-rs 1.18.2 / AWS-LC 5.11.0 | its ML-DSA is imported from mldsa-native v2.0.0 ([META.yml](https://github.com/aws/aws-lc/blob/v5.11.0/crypto/fipsmodule/ml_dsa/META.yml)), which "is formally verified using the C Bounded Model Checker" to be free of various classes of undefined behavior ([ml_dsa README](https://github.com/aws/aws-lc/blob/v5.11.0/crypto/fipsmodule/ml_dsa/README.md)) | the same README: mldsa-native's CI checks it with a patched valgrind; that is mldsa-native's CI, not a check of this build | C and assembly behind Rust FFI | no: "requires the `std` library" |

Other differences that matter when choosing:

- **Maintenance.** [pqcrypto](https://github.com/rustpq/pqcrypto) ("This project is unmaintained") and
  [PQClean](https://github.com/PQClean/PQClean) ("retired and archived as read-only") are both archived on GitHub.
- **Production use.** liboqs 0.13.0's [README](https://github.com/open-quantum-safe/liboqs/blob/0.13.0/README.md) says
  "WE DO NOT CURRENTLY RECOMMEND RELYING ON THIS LIBRARY IN A PRODUCTION ENVIRONMENT".
- **Certification.** Not compared here. The aws-lc-rs build timed here uses `aws-lc-sys`, AWS-LC's non-FIPS build.

## Method

The full method is in [`bench/xlib/README.md`](bench/xlib/README.md).

- **Same inputs.** Every library gets the same inputs from one PRNG stream per parameter set: 64 keygen seeds, 256
  messages of 64 bytes, the empty context and one key pair.
- **Bytes in, bytes out.** Keygen returns the encoded public key and the encoded (expanded, FIPS 204 skEncode) secret key.
  Sign takes the encoded secret key, and verify takes the encoded public key and signature. Where a library decodes a key
  into an object, building that object is part of the timed call. Those objects built once are in the separate "Prepared
  and cached keys" table.
- **Signing.**
  - "Sign" is deterministic (rnd = 0) for every library that takes rnd from the caller. Their signatures are identical,
    so they run the same rejection-loop attempts.
  - pqcrypto-mldsa and aws-lc-rs can only sign with their own randomness. They are marked † and compared with ours
    signing with fresh randomness on every call ("fresh rnd"), so both sides average over the same distribution of
    attempts. Their rounds are four times as long.
  - pqcrypto-mldsa's keygen also uses the OS RNG.
- **Timing.** `bench/`'s timing loop (warm-up, then rounds of about 0.12 s, ns per call per round), as in
  [`bench/results/2026-12-03-zeroize-fix/`](bench/results/2026-12-03-zeroize-fix/README.md).
  - **Passes and order.** Several passes, with the order of the cells shuffled in each pass. In the baseline (`release`)
    build some cells changed by up to 1.5× between runs and orders; see the release results.
  - **Placement.** On Linux, each build variant runs on its own idle physical core under `taskset` and `setarch -R`.
  - **Filter.** A pass is dropped for a cell when its own rounds differ by more than 3% (10% for † cells).
  - **Reported values.** The median over passes. "× ours" is the median of the per-pass ratios to ours in the same
    binary. "Spread" is the largest min-to-max range over passes in the row.

## Machines and builds

| | x86_64 | aarch64 |
|---|---|---|
| CPU | AMD EPYC 9B14 (Zen 4), 30 cores / 60 threads, cloud VM, shared with other jobs (load average 5 to 7 during the pilot) | Apple M5 Pro (6 performance + 12 efficiency cores), shared with other jobs |
| OS | Linux 7.0, Ubuntu 24.04.5 | macOS 27.0.1 |
| Rust | rustc 1.99.1 (58cf8f9c3 2026-10-13) | rustc 1.98.0 (88d9e12ae 2026-08-18) |
| C toolchain | gcc 13.3.0 (cc crate 1.13.0), cmake 3.28.3 | Apple clang 21.0.0 |

| variant | Cargo profile | RUSTFLAGS |
|---|---|---|
| `nearcore` | opt-level 3, fat LTO, 1 codegen unit, `panic = "abort"`, overflow checks (nearcore's `[profile.release]`) | x86_64: `-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y` (nearcore's, [docs/nearcore-integration.md](docs/nearcore-integration.md)); macOS: none |
| `v3` (x86_64) | cargo's `release` (opt-level 3, 16 codegen units) | `-Ctarget-cpu=x86-64-v3` (AVX2, BMI2, FMA) |
| `release` | cargo's `release` | none |

How these flags reach the C libraries:

- **cc-built C (PQClean, mldsa-native).** `cc` passes `-Ctarget-feature` on as `-m` flags, but not `-Ctarget-cpu`.
- **CMake-built C (liboqs, AWS-LC).** These are built in Release mode with their own flags.
- **Run-time dispatch.** The AVX2 code of every C library, and libcrux's AVX2 backend, is picked at run time in every
  variant. So the RUSTFLAGS do not change it.

## Results, x86_64 (pilot)

† = signing with the library's own randomness, compared with ours signing with fresh randomness (see Method).

‡ = from a check run after a harness fix (`pilot/linux-rcfix/`: three timing passes of ours and RustCrypto only, plus
stack and size). It applies to RustCrypto's keygen time, keygen stack and binary size. The pilot harness computed
RustCrypto's public key a second time after `from_seed`, which already builds it, and so overstated its keygen by about
20%. A ‡ ratio is against ours in that same run (ours ML-DSA-65 keygen there: 146.9 µs under nearcore's flags, 117.0
under `x86-64-v3`, 169.1 in the release build), not against the ours row above. RustCrypto's sign and verify, and every
other cell, are from the pilot run.

### nearcore's profile and flags (no AVX2 at compile time)

| ML-DSA-65, µs (× ours) | keygen | sign | verify | spread |
|---|---|---|---|---|
| ours | 142.9 | 414.7; fresh rnd 412.4 † | 57.6 | 0.1% |
| rustcrypto | 342.4 (2.33×) ‡ | 1336 (3.22×) | 222.8 (3.86×) | 0.3% |
| fips204 | 313.6 (2.19×) | 865.0 (2.09×) | 179.7 (3.12×) | 0.2% |
| libcrux-portable | 134.3 (0.94×) | 516.0 (1.25×) | 126.9 (2.20×) | 0.7% |
| libcrux-avx2 | 40.3 (0.28×) | 125.6 (0.30×) | 41.1 (0.71×) | 0.3% |
| pqcrypto-clean | 148.9 (1.04×) | 634.5 (1.54×) † | 146.7 (2.55×) | 3.8% |
| pqcrypto-avx2 | 35.8 (0.25×) | 99.4 (0.24×) † | 35.7 (0.62×) | 0.5% |
| liboqs-avx2 | 40.9 (0.29×) | 100.8 (0.24×) | 39.9 (0.69×) | 0.5% |
| mldsa-native-portable | 99.1 (0.69×) | 307.3 (0.74×) | 87.8 (1.52×) | 0.2% |
| mldsa-native-avx2 | 34.5 (0.24×) | 96.9 (0.23×) | 34.5 (0.60×) | 0.2% |
| aws-lc-rs | 42.5 (0.30×) | 154.2 (0.37×) † | 36.9 (0.64×) | 1.4% |

<details><summary>All parameter sets, time relative to ours</summary>

| time / ours time | keygen 44 / 65 / 87 | sign 44 / 65 / 87 | verify 44 / 65 / 87 |
|---|---|---|---|
| rustcrypto | 3.28 / 2.33 / 2.60 ‡ | 3.20 / 3.22 / 2.99 | 3.82 / 3.86 / 3.61 |
| fips204 | 2.77 / 2.19 / 2.31 | 2.09 / 2.09 / 1.98 | 2.95 / 3.12 / 3.07 |
| libcrux-portable | 0.98 / 0.94 / 1.01 | 1.24 / 1.25 / 1.22 | 1.97 / 2.20 / 2.15 |
| libcrux-avx2 | 0.33 / 0.28 / 0.33 | 0.32 / 0.30 / 0.31 | 0.67 / 0.71 / 0.69 |
| pqcrypto-clean | 1.19 / 1.04 / 1.14 | 1.58† / 1.54† / 1.46† | 2.42 / 2.55 / 2.45 |
| pqcrypto-avx2 | 0.30 / 0.25 / 0.29 | 0.25† / 0.24† / 0.23† | 0.57 / 0.62 / 0.59 |
| liboqs-avx2 | 0.33 / 0.29 / 0.35 | 0.25 / 0.24 / 0.25 | 0.62 / 0.69 / 0.68 |
| mldsa-native-portable | 0.73 / 0.69 / 0.74 | 0.79 / 0.74 / 0.75 | 1.44 / 1.52 / 1.53 |
| mldsa-native-avx2 | 0.28 / 0.24 / 0.28 | 0.25 / 0.23 / 0.23 | 0.55 / 0.60 / 0.56 |
| aws-lc-rs | 0.36 / 0.30 / 0.34 | 0.41† / 0.37† / 0.41† | 0.59 / 0.64 / 0.61 |

Our µs, ML-DSA-44 / 65 / 87: keygen 69.6 / 142.9 / 190.9, sign 260.8 / 414.7 / 525.8, verify 38.5 / 57.6 / 94.6.
</details>

### `-Ctarget-cpu=x86-64-v3` (AVX2 at compile time)

| ML-DSA-65, µs (× ours) | keygen | sign | verify | spread |
|---|---|---|---|---|
| ours | 117.2 | 342.9; fresh rnd 345.8 † | 38.0 | 0.5% |
| rustcrypto | 338.3 (2.89×) ‡ | 1332 (3.88×) | 232.9 (6.14×) | 0.7% |
| fips204 | 187.5 (1.60×) | 372.3 (1.09×) | 118.6 (3.12×) | 0.2% |
| libcrux-portable | 109.6 (0.94×) | 283.7 (0.83×) | 93.3 (2.46×) | 0.2% |
| libcrux-avx2 | 39.6 (0.34×) | 121.3 (0.35×) | 39.5 (1.04×) | 0.9% |
| pqcrypto-clean | 159.8 (1.36×) | 654.2 (1.89×) † | 157.3 (4.14×) | 1.2% |
| pqcrypto-avx2 | 36.6 (0.31×) | 103.5 (0.30×) † | 36.9 (0.97×) | 0.6% |
| liboqs-avx2 | 41.0 (0.35×) | 101.2 (0.30×) | 40.1 (1.06×) | 0.2% |
| mldsa-native-portable | 121.0 (1.03×) | 451.7 (1.32×) | 116.3 (3.06×) | 0.1% |
| mldsa-native-avx2 | 35.8 (0.31×) | 100.4 (0.29×) | 36.1 (0.95×) | 0.9% |
| aws-lc-rs | 44.2 (0.38×) | 165.6 (0.48×) † | 37.5 (0.99×) | 0.5% |

<details><summary>All parameter sets, time relative to ours</summary>

| time / ours time | keygen 44 / 65 / 87 | sign 44 / 65 / 87 | verify 44 / 65 / 87 |
|---|---|---|---|
| rustcrypto | 3.43 / 2.89 / 2.77 ‡ | 3.95 / 3.88 / 3.60 | 6.06 / 6.14 / 5.95 |
| fips204 | 1.78 / 1.60 / 1.53 | 1.15 / 1.09 / 1.15 | 2.88 / 3.12 / 3.34 |
| libcrux-portable | 0.85 / 0.94 / 0.87 | 0.85 / 0.83 / 0.81 | 2.18 / 2.46 / 2.50 |
| libcrux-avx2 | 0.35 / 0.34 / 0.34 | 0.37 / 0.35 / 0.35 | 0.98 / 1.04 / 1.02 |
| pqcrypto-clean | 1.41 / 1.36 / 1.32 | 1.97† / 1.89† / 1.72† | 3.91 / 4.14 / 4.08 |
| pqcrypto-avx2 | 0.35 / 0.31 / 0.32 | 0.31† / 0.30† / 0.27† | 0.92 / 0.97 / 0.95 |
| liboqs-avx2 | 0.38 / 0.35 / 0.37 | 0.30 / 0.30 / 0.29 | 0.96 / 1.06 / 1.06 |
| mldsa-native-portable | 1.04 / 1.03 / 0.99 | 1.39 / 1.32 / 1.26 | 2.96 / 3.06 / 3.09 |
| mldsa-native-avx2 | 0.32 / 0.31 / 0.31 | 0.31 / 0.29 / 0.27 | 0.87 / 0.95 / 0.90 |
| aws-lc-rs | 0.41 / 0.38 / 0.38 | 0.55† / 0.48† / 0.50† | 0.95 / 0.99 / 0.96 |
</details>

### cargo's release profile, no RUSTFLAGS (baseline x86-64)

| ML-DSA-65, µs (× ours) | keygen | sign | verify | spread |
|---|---|---|---|---|
| ours | 169.0 | 794.1; fresh rnd 789.6 † | 115.2 | 0.1% |
| rustcrypto | 358.8 (2.12×) ‡ | 1388 (1.75×) | 248.1 (2.15×) | 0.3% |
| fips204 | 288.4 (1.71×) | 664.9 (0.84×) | 170.1 (1.48×) | 17.7% |
| libcrux-portable | 141.2 (0.84×) | 508.6 (0.64×) | 130.4 (1.13×) | 3.0% |
| libcrux-avx2 | 65.5 (0.39×) | 165.0 (0.21×) | 68.4 (0.59×) | 0.3% |
| pqcrypto-clean | 156.1 (0.92×) | 645.9 (0.82×) † | 152.7 (1.33×) | 0.4% |
| pqcrypto-avx2 | 36.7 (0.22×) | 105.7 (0.13×) † | 37.0 (0.32×) | 0.6% |
| liboqs-avx2 | 41.2 (0.24×) | 101.2 (0.13×) | 40.2 (0.35×) | 0.4% |
| mldsa-native-portable | 121.0 (0.72×) | 451.6 (0.57×) | 117.3 (1.02×) | 1.8% |
| mldsa-native-avx2 | 35.8 (0.21×) | 100.7 (0.13×) | 36.3 (0.31×) | 0.1% |
| aws-lc-rs | 44.4 (0.26×) | 166.0 (0.21×) † | 37.6 (0.33×) | 1.0% |

This build is not stable from run to run, and that includes our own cells, so read this whole table, and its "× ours"
column, with care. The fips204 row's 17.7% spread is not noise from other jobs: its rounds agreed within each pass. A
follow-up diagnostic ran the same binary four times on one core (`pilot/README.md`). In those four runs our one-shot
keygen, sign with rnd = 0 and verify repeated within 0.3%. But fips204 sign took 784 or 665 µs, our `sign_prepared`
with rnd = 0 took 743, 683 or 496 µs, and building our verifying key took 82 or 50 µs, depending on the run and the cell
order, including two runs with the same order. In the later RustCrypto check run, one pass had our keygen at 259 µs
instead of 169 µs and our sign with a given rnd at 992 instead of 770 µs, again with its rounds in close agreement. The
deviations seen so far are slowdowns of whole passes; the values in the table are the usual ones. The cause was not
traced. The interop gate runs every library's code, including AVX2, before anything is timed, so leftover CPU state
from the gate is one candidate, and code or data alignment another. In the pilot the nearcore and `x86-64-v3` tables
showed no spread like this, but they were not put through the same diagnostic.

## Results, aarch64 macOS

No usable pilot. Both variants built, and the interop gate passed (1272 checks per set). The timing ran at load average
20 to 130, and its spreads exceed 100%. The raw files are in `bench/results/2026-12-04-cross-library/pilot/macos/` as a
record that the harness runs. Final numbers need a quieter machine.

## Prepared and cached keys (x86_64, pilot)

Here the key object is built once, outside the timed call. This is the right comparison for a caller that signs or
verifies many times with one key. "Relative" is against our one-shot call of the same operation.

| ML-DSA-65, µs | nearcore flags | relative | `x86-64-v3` | relative |
|---|---|---|---|---|
| ours `verify_prepared` | 14.4 | 0.25× | 10.6 | 0.28× |
| ours `verifying_key` (build it) | 43.8 | 0.76× | 28.1 | 0.74× |
| ours `sign_prepared`, rnd = 0 | 325.6 | 0.79× | 265.7 | 0.77× |
| ours `signing_key` (build it) | 84.4 | 0.20× | 79.5 | 0.23× |
| RustCrypto, decoded `VerifyingKey`, verify | 124.9 | 2.17× | 133.3 | 3.50× |
| RustCrypto, `ExpandedSigningKey` kept, sign rnd = 0 | 1179 | 2.84× | 1175 | 3.43× |
| fips204, `PublicKey` kept, verify | 149.5 | 2.59× | 103.9 | 2.73× |
| fips204, `PrivateKey` kept, sign rnd = 0 | 810.3 | 1.95× | 347.2 | 1.01× |
| aws-lc-rs, `PqdsaKeyPair` kept, sign (own randomness) | 119.8 | 0.29× † | 131.5 | 0.38× † |

libcrux, pqcrypto-mldsa, liboqs and mldsa-native take the key as bytes on every call and have no prepared form. Their
one-shot numbers are in the tables above. Per-set tables, with aws-lc-rs keygen without exporting the secret key:
`bench/results/2026-12-04-cross-library/pilot/linux/`. RustCrypto's seed-only keygen there still has the second
public-key computation; the check run's value is in `pilot/linux-rcfix/`.

## Peak stack (x86_64, nearcore's profile and flags, pilot)

Measured by stack painting. The figures include the caller's output buffers: pk + sk, which is 6.0 KB for ML-DSA-65, or
the signature, 3.3 KB. Heap is not measured. RustCrypto keeps its key objects on the heap (`alloc`, the
pilot build included), and aws-lc-rs and liboqs may allocate, so their figures are stack only. KB = 1000 bytes, ML-DSA-44
/ 65 / 87.

| library | keygen | sign | verify |
|---|---|---|---|
| ours | 59.0 / 102.2 / 152.1 | 85.1 / 125.2 / 181.6 | 63.6 / 90.2 / 131.1 |
| ours, prepared key (`sign_prepared` / `verify_prepared`) | – | 56.0 / 76.7 / 100.4 | 30.0 / 37.1 / 48.4 |
| rustcrypto | 89.7 / 126.3 / 162.7 ‡ | 96.2 / 141.1 / 182.6 | 50.7 / 67.1 / 73.5 |
| fips204 | 102.7 / 159.8 / 243.2 | 119.4 / 176.8 / 268.1 | 87.3 / 131.3 / 204.0 |
| libcrux-portable | 51.6 / 76.3 / 114.1 | 85.5 / 123.0 / 178.2 | 44.0 / 63.5 / 96.2 |
| libcrux-avx2 | 54.6 / 79.3 / 117.1 | 88.4 / 129.9 / 181.0 | 44.6 / 65.1 / 97.9 |
| pqcrypto-clean | 47.8 / 75.1 / 115.7 | 57.3 / 86.7 / 132.3 | 36.6 / 58.1 / 93.2 |
| pqcrypto-avx2 | 35.1 / 46.6 / 59.3 | 56.2 / 89.3 / 126.5 | 25.1 / 29.7 / 38.1 |
| liboqs-avx2 | 31.6 / 41.0 / 52.2 | 54.3 / 85.9 / 122.3 | 21.9 / 25.0 / 31.4 |
| mldsa-native-portable | 40.2 / 63.0 / 95.7 | 55.5 / 83.6 / 123.3 | 30.4 / 47.0 / 74.7 |
| mldsa-native-avx2 | 40.8 / 63.5 / 96.1 | 56.4 / 84.1 / 123.8 | 30.8 / 47.4 / 75.2 |
| aws-lc-rs | 37.2 / 58.0 / 89.0 | 56.4 / 84.5 / 124.1 | 31.6 / 48.3 / 76.0 |

Our one-shot verify uses 90 KB for ML-DSA-65, the most of any library here except fips204. That is the cost of the
4-way verify keeping four Keccak states and its whole chain in one frame ([README](README.md#speed-and-build-flags)).
The same verify with a prepared key uses 37 KB. Building the prepared keys themselves takes 112 KB (`verifying_key_65`)
and 98 KB (`signing_key_65`). The other build variants and macOS are in the results directory.

## Binary size (x86_64, pilot)

This is how much a stripped binary grows when it adds ML-DSA-65 keygen, sign and verify through each library
(`src/bin/size-*.rs`). The baseline is a stripped binary that does none of it, 292 KB with nearcore's profile.

| library | nearcore's profile and flags, KB | cargo's release profile, KB |
|---|---|---|
| ours | 138 | 149 |
| rustcrypto | 95 ‡ | 106 ‡ |
| pqcrypto-mldsa (clean + avx2) | 104 | 106 |
| liboqs | 158 | 159 |
| fips204 | 171 | 259 |
| libcrux (portable + AVX2) | 404 | 474 |
| aws-lc-rs | 2532 | 2539 |

mldsa-native has no row: here it is only `crosscheck/`'s test build, not a crate a user would add.

## Reproduce

On a Linux x86_64 machine with cmake, clang (for bindgen) and a C compiler, from the repository root:

    cd bench/xlib
    bash xb.sh build OUT && bash xb.sh run OUT 5 && bash xb.sh stack OUT && bash xb.sh size OUT && bash xb.sh size OUT release
    python3 -I xtable.py check OUT release v3 nearcore
    python3 -I xtable.py doc OUT nearcore 65      # the tables above; also: v3, release
    python3 -I xtable.py time OUT nearcore        # every cell, every set, with the prepared-key extras
    python3 -I xtable.py stack OUT nearcore

On macOS the variants are `release` and `nearcore`. `xb.sh run` prints the load before every pass. Numbers from a
machine with other work running are not comparable.
