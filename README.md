# ml-dsa-lean

**Formally verified ML-DSA in Rust.** A machine-checked Lean proof shows that, for every input, this implementation of
FIPS 204 post-quantum signatures never panics and computes exactly what the standard specifies.

That covers key generation, signing and verification for ML-DSA-44, ML-DSA-65 and ML-DSA-87, all the way down to the NTT
and the bit packing. Lean also proves that signatures made with a generated key always verify. The proofs use only Lean's standard
axioms, and anyone can re-check them.

The Rust is deliberately plain: one function per FIPS 204 algorithm, fixed-size arrays and loops, `no_std`, no allocation,
no required dependencies. [Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate it to Lean, where it is proved
equal to a Lean transcription of the standard.

## Usage

```rust
use ml_dsa_lean::api::{keygen_65, sign_65, verify_65};

fn main() {
    // The caller supplies all randomness: a 32-byte seed for key generation and 32 bytes for signing
    // (32 zero bytes make signing deterministic). Use a cryptographically secure generator in real code;
    // the all-zero values here are for the example only.
    let seed = [0u8; 32];
    let rnd = [0u8; 32];

    let (pk, sk) = keygen_65(&seed);

    // `ctx` is the FIPS 204 context string (at most 255 bytes); `sign_65` returns `None` if it is longer.
    let ctx = b"example";
    let sig = sign_65(&sk, b"message", ctx, &rnd).expect("context string is at most 255 bytes");

    assert!(verify_65(&pk, b"message", ctx, &sig));
    assert!(!verify_65(&pk, b"another message", ctx, &sig));
}
```

The API is plain functions on byte arrays, one set per parameter set (`_44`, `_65`, `_87`). Sizes in bytes:

| Set | public key | secret key | signature |
|---|---|---|---|
| ML-DSA-44 | 1312 | 2560 | 2420 |
| ML-DSA-65 | 1952 | 4032 | 3309 |
| ML-DSA-87 | 2592 | 4896 | 4627 |

To sign or verify many times with one key, `signing_key_NN`/`sign_prepared_NN` and `verifying_key_NN`/`verify_prepared_NN`
cache the per-key work. `pk_from_sk_NN` validates secret keys loaded from untrusted storage (it recomputes the public key and rejects
inconsistent keys); `sk_is_well_formed_NN` is a cheaper range check only. The docs in `src/api.rs`
cover the rest.

Optional features:

- `zeroize` wipes dropped signing keys and the secret intermediates of KeyGen, Sign and the key constructors, and clears
  the stack each of the 24 `api` functions that handle secret data used, after it returns (`src/api_cleared.rs`). The
  `zeroize` build is extracted and proved like the default one: the same theorems, and each wipe function proved to leave
  its buffer all zero (docs/assurance.md 1.9). That no secret byte is left in the dead stack is checked by CI, not proved,
  and registers and a few other places are not cleared (docs/limitations.md). It raises peak stack to about the clear size,
  for example 291 KB for `sign_87`, whose call itself uses about 206 KB in release on x86_64, and 438 KB for `signing_key_87`
  (115 KB), because the clear is sized for the deepest build measured (`tools/stack/README.md`).
- `avx2` is a deprecated no-op, kept so that `features = ["avx2"]` still resolves. The crate has no `unsafe` and detects nothing at run time. See
  "Speed and build flags" below for how to get AVX2 code.

Requires Rust 1.86 or newer.

## Speed and build flags

How this compares with RustCrypto `ml-dsa`, libcrux, fips204, PQClean, liboqs, mldsa-native and aws-lc-rs, with the method
and each library's own assurance claims: [BENCHMARKS.md](https://github.com/r-near/ml-dsa-lean/blob/main/BENCHMARKS.md).

The crate is plain Rust with no `unsafe` and no run-time CPU detection, so on x86_64 its speed is decided by the target
features it is compiled with, not by the CPU it runs on. ML-DSA-65, µs per call, AMD EPYC 9B14 (Zen 4), rustc 1.99.1,
with the upper register state clean (see below; one run, 7 passes, `bench/results/2026-12-05-build-flags/research/`, r2):

| Build | keygen | sign | verify |
|---|---|---|---|
| no flags (baseline x86-64, SSE2) | 127.7 | 557.5 | 71.5 |
| `-C target-feature=+fma` (the same machine code as `+avx`) | 103.8 | 423.0 | 57.8 |
| nearcore's profile and x86_64 flags (`+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq`) | 117.8 | 384.5 | 57.7 |
| nearcore's profile and flags plus `-C target-feature=+avx,+avx2` | 95.5 | 305.7 | 38.2 |
| `-C target-cpu=x86-64-v3` | 78.0 | 302.3 | 38.0 |
| `-C target-cpu=x86-64-v2` (not recommended, see below) | 122.7 | 479.8 | 64.3 |

Rows use cargo's `release` profile except nearcore's two, which use its `[profile.release]` (fat LTO, one codegen unit);
with that profile and no flags it is 147.5 / 556.2 / 71.7 µs. ML-DSA-44 and 87 and the other operations are in the same
directory. What to take from it:

- **`+fma` is `+avx`.** The crate's arithmetic is integer, so it has no FMA instruction to use; LLVM's `fma` feature
  implies `avx`, and that implies SSE4.2 and below. The disassembly of every crate function is identical under the two.
  The gain over no flags comes from SSE4.1 (`pmulld` and unsigned min/max in the NTT), SSE4.2 (`pcmpgtq`, which lets LLVM
  vectorize the pointwise Montgomery product) and VEX's three-operand forms.
- **Do not use `-C target-cpu=x86-64-v2`.** Its tuning turns every rotate in the scalar Keccak-f into `shldq`, which
  nearly doubles the permutation on Zen 4 (666 against 356 ns), so it is slower than `-C target-feature=+sse4.2`
  (sign −14 % against −23 %).
- **nearcore's flags already include the VEX and BMI gains** (`+fma` brings AVX; BMI1/BMI2 bring `andn` and `rorx` to
  Keccak). The remaining choice is AVX2 (`+avx,+avx2`, or `x86-64-v3`): sign 384.5 to 305.7 µs and verify 57.7 to 38.2 µs,
  and the binary then runs only on CPUs with AVX2. This README does not claim that the CPU features in nearcore's list
  guarantee AVX2 on the machines that run it.
- **Builds with no flags are about 1.4 times slower in a thread where AVX code has returned without `vzeroupper`**
  (sign 557 → 787 µs, verify 71.5 → 115 µs). That leaves the upper halves of the ymm registers in use, and from then on
  every legacy-SSE instruction that writes a register waits for that register's old value. aws-lc's AVX2 assembly (its
  ML-DSA and ML-KEM routines among them) is such code, and in the cross-library benchmark aws-lc-rs was the only library
  whose calls left the state dirty. liboqs, PQClean and mldsa-native's AVX2 backend have inner routines that skip
  `vzeroupper` too, but their compiled C callers end with one, so their calls returned with the state clean there. Any
  build with AVX (`+fma`, `+avx`, nearcore's flags, `x86-64-v3`) is immune. The state
  depends on what ran earlier in the thread, not on the data, so it is not a timing channel. The earlier no-flags figures
  here (115.7 µs verify, `bench/results/2026-11-09-p12.md`) match the slow state and were likely measured in it.
- **Constant-time coverage differs by flag set.** BINSEC 0.11.3 cannot lift VEX instructions (`docs/assurance.md` §4.1):
  - no target features (the checkct cells `default` and `nearcore`, the latter nearcore's profile without its flags):
    every secret-touching probe has a verdict;
  - nearcore's exact flags (`nearcore-exact`): 49 of 113 probes are `unknown`, 46 of them cut at VEX instructions, so the
    NTT, `hint_step` and `response` have no verdict there; `nearcore-exact-novec` covers a different, non-vectorized binary;
  - `+avx2` (`avx2`, `nearcore-avx2`): NTT probes only, which end `unknown` at the vector code;
  - `+fma`, `+avx` and `x86-64-v3` on their own have no cell, and as VEX builds they can have at most the partial
    coverage of `nearcore-exact`; `+sse4.1`, `+sse4.2` and `x86-64-v2` have no cell either (not VEX, untested).

  What changes between the flag sets is branch-free instruction selection, and no crate function gains a conditional jump
  under any of them (a count per function, not a proof; `bench/results/2026-12-05-build-flags/research/`, "Constant time").

Verify always runs a 4-way code path (four Keccak states side by side, plain Rust, proved equal to the scalar verify in
Lean); what the compiler makes of it depends on the flags, as above. On aarch64 the 4-way verify is 42 to 61 % faster than
scalar with no flags (`bench/results/2026-11-09-p12.md`).

Stack: the 4-way verify uses more stack than the scalar one did. One-shot `verify_NN` 64 / 90 / 132 KB (63 / 90 / 131 KB under fat LTO), `verifying_key_NN` 50 / 74 / 111 KB (ML-DSA-44 / 65 / 87), measured; see `src/api.rs`
and `bench/results/2026-11-09-p13.md`. On 32-bit targets (Cortex-M4, riscv32imac) the 4-way verify executes 17 to 23 % fewer instructions than the scalar one (instruction counts under an emulator, not cycles).

## How it's checked

- **Proof.** 415 Lean theorems, from the top-level API down to the arithmetic (listed in `lean/headline-theorems.txt`), and
  89 more for the 4-way verify (`lean/fast-verify-theorems.txt`, `lean/keccak4-theorems.txt`).
- **Constant time.** [BINSEC](https://binsec.github.io/) checks the compiled secret-handling code for secret-dependent
  branches and memory accesses on x86_64, 32-bit Arm, RISC-V and AArch64.
- **Tests.** Differential testing against RustCrypto, aws-lc-rs, libcrux and mldsa-native, NIST ACVP and Wycheproof
  vectors, and differential fuzzing.

[docs/reproduce.md](https://github.com/r-near/ml-dsa-lean/blob/main/docs/reproduce.md) has the commands to re-run all of
it, from re-extracting the Rust to Lean through the constant-time harness. The trusted base, the exact scope and the known
limitations are in [docs/limitations.md](https://github.com/r-near/ml-dsa-lean/blob/main/docs/limitations.md); every claim
and its evidence is in [docs/assurance.md](https://github.com/r-near/ml-dsa-lean/blob/main/docs/assurance.md).

## Security

Please report vulnerabilities privately; see [SECURITY.md](https://github.com/r-near/ml-dsa-lean/blob/main/SECURITY.md).

## License

MIT OR Apache-2.0, at your option (`LICENSE-MIT`, `LICENSE-APACHE`). An independent personal project, not affiliated with
or endorsed by NEAR or any employer.

The code started from a skeleton derived from RustCrypto's [`ml-dsa`](https://github.com/RustCrypto/signatures) (MIT OR
Apache-2.0), which is also the main differential-test oracle. The constant-time harness in `checkct/` is ported from the same
project. `crosscheck/` vendors parts of [mldsa-native](https://github.com/pq-code-package/mldsa-native) (Apache-2.0 OR ISC
OR MIT). Test vectors come from NIST ACVP and C2SP [Wycheproof](https://github.com/C2SP/wycheproof) (sources and licenses in
`tests/data/*/README.md`), and `xspec/` compares the specification against
[ocaml-pq](https://github.com/thevilledev/ocaml-pq) (ISC). Built with Charon, Aeneas, Lean 4 and Mathlib; checked with
BINSEC and cargo-checkct.
