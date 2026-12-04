# bench/xlib: ml-dsa-lean against other ML-DSA libraries

The harness behind [BENCHMARKS.md](../../BENCHMARKS.md). It is its own workspace with its own `Cargo.lock`, so its library
versions do not follow `bench/` and `crosscheck/`, which keep the pins of the differential tests. It reuses two things from
`bench/`: the timing loop (`measure`) with its input PRNG, and mldsa-native v2.0.0 as `crosscheck/` builds it.

## Libraries

| crate (exact pin) | code timed | how it is called |
|---|---|---|
| `ml-dsa-lean` (path) | this crate, public `api` | `keygen_NN`, `sign_NN`, `verify_NN` |
| `ml-dsa` 0.1.2 (RustCrypto), feature `alloc` (its default) | Rust | `SigningKey::from_seed` (its public key as `from_seed` built it); sign through `ExpandedSigningKey::from_expanded` (deprecated, the only way in from FIPS 204 key bytes) and `sign_internal` with M' = 0 ‖ \|ctx\| ‖ ctx ‖ M; `VerifyingKey::decode` + `verify_with_context` |
| `libcrux-ml-dsa` 0.0.12 | Rust: `portable`, and the top-level functions, which pick AVX2 (`simd256`) on x86_64 or the "neon" backend (`simd128`: portable arithmetic, NEON SHA-3) on aarch64 at run time | `generate_key_pair`, `sign`, `verify` |
| `fips204` 0.5.0 | Rust | `KG::keygen_from_seed`, `PrivateKey::try_from_bytes` + `try_sign_with_seed`, `PublicKey::try_from_bytes` + `verify` |
| `pqcrypto-mldsa` 0.1.2 | PQClean C: `clean`, and `avx2` / `aarch64` as its top-level functions pick them | `keypair`, `detached_sign_ctx`, `verify_detached_signature_ctx`; `clean` through its `ffi` module |
| `oqs-sys` 0.11.0 (liboqs 0.13.0) | C, pq-crystals ref and avx2 code with run-time dispatch (`OQS_DIST_BUILD`), liboqs's own SHA-3, no OpenSSL | `OQS_SIG_ml_dsa_NN_{keypair, sign_with_ctx_str, verify_with_ctx_str}` |
| mldsa-native v2.0.0 | C: portable, and AVX2 on x86_64 Linux (crosscheck's build) | crosscheck's `xc_*` wrappers |
| `aws-lc-rs` 1.18.2 (aws-lc-sys 0.46.0) | AWS-LC 5.11.0 C and assembly, run-time dispatch | `PqdsaKeyPair::from_seed`, `from_raw_private_key` + `sign`, `UnparsedPublicKey::verify` |

`oqs-sys` is the FFI layer of the `oqs` crate; it is used directly so that no call allocates.

## Same inputs everywhere

- **Inputs.** One splitmix64 stream per parameter set gives 64 keygen seeds, 256 messages of 64 bytes, 256 signing
  randomness values and the key pair. The timed cells use the empty context, because aws-lc-rs has no context parameter.
- **Byte-identical libraries.** Ours, RustCrypto, libcrux, fips204, liboqs and mldsa-native take the seed and the signing
  randomness from the caller, and produce byte-identical keys and signatures. So in "sign, rnd = 0" and "sign, given rnd"
  every one of them runs exactly the same rejection-loop attempts, and the difference is implementation speed.
- **liboqs randomness.** liboqs normally reads its seed and rnd from the OS. The harness installs a custom `OQS_randombytes`
  (`src/oqsrng.rs`) that hands out exactly the value armed before each call, and aborts if a call asks for anything else.
- **Libraries that draw from the OS.** pqcrypto-mldsa (keygen and signing) and aws-lc-rs (signing) cannot be given the
  randomness. Their outputs are not comparable byte for byte, and each signature runs a random number of attempts. They
  are set against ours in "sign, fresh rnd": ours signs with a new rnd from a PRNG on every call, so both sides average
  over the same distribution of attempts. Those cells use rounds four times longer, and their pass filter is 10%.

## The interop gate

Every run (`interop`, `time` and `stack`) first runs the gate and aborts with `INTEROP FAIL` on any disagreement.
`src/libs.rs` (`interop`) checks, for each parameter set:

1. **Same seed, same keys.** For 8 seeds, every seeded library's keygen, and aws-lc-rs's `from_seed` with the expanded
   key exported, equals ours byte for byte.
2. **OS-RNG key pairs are consistent.** Four key pairs each from pqcrypto (dispatched and clean): `pk_from_sk` gives back
   their public key and `sk_is_well_formed` accepts the secret key. Ours signs with their key and they verify it; they sign
   and ours verifies.
3. **Same signatures.** For messages of 0, 1, 64 and 1000 bytes, contexts of 0, 1 and 255 bytes, and rnd = 0 or random,
   every seeded library's signature equals ours byte for byte.
4. **Everyone verifies ours.** Every library verifies our signature, and rejects it with one bit flipped and under another
   context. That includes both pqcrypto builds, and aws-lc-rs for the empty context.
5. **Everyone accepts theirs.** Signatures from pqcrypto and aws-lc-rs, made with our secret key, verify under ours and
   under every seeded library. A second signature of the same input differs from the first (they really are hedged).

That is 1272 checks per set on aarch64 and 1432 on x86_64 Linux, which adds mldsa-native AVX2. Changing fips204's
rnd to zero makes the gate fail at the first signature, which is how it was tested. Producing ours from the FIPS 204 final
keygen and signing (with the domain-separated M'), and getting the same bytes from every library, is the evidence used here
that each library implements FIPS 204 final, not Dilithium round 3 or the draft standard.

## Timing method

`xb.sh run OUT PASSES`:

- **Passes.** Each pass runs every build variant once. Within a binary, each cell (set, operation, library) is timed by
  `bench/`'s `measure`: warm-up, then rounds of whole passes over the inputs, each round about 0.12 s, giving ns per call
  per round.
- **Order.** The cell order is shuffled every pass (`--shuffle PASS`), with ours first in each parameter set, because
  ours provides the reference outputs.
- **Placement.** On Linux each variant runs on its own idle physical core (its hyper-thread sibling idle too), all
  variants at once, under `env -i PATH=... setarch -R taskset -c CPU`, so ASLR is off and the stack offset is fixed. On
  macOS the variants run one after another, the order rotated each pass, unpinned.

`xtable.py time OUT VARIANT` makes the tables:

- **Pass filter.** A pass is dropped for a cell when its own rounds differ by more than 3% (10% for "fresh rnd"), because
  that means another job disturbed it.
- **Reported values.** The median over the kept passes, in µs. The ratio is the median over passes of the per-pass ratio
  to ours, from the same binary and the same pass. The spread is the min-to-max range of the kept passes.
- **Gate check.** `xtable.py check` fails unless every TSV has `INTEROP OK` and `TIME DONE`.

## Build variants

| variant | profile | RUSTFLAGS |
|---|---|---|
| `release` | cargo's `release` (opt-level 3, 16 codegen units, no LTO) | none (x86-64 baseline: SSE2) |
| `v3` (x86_64) | `release` | `-Ctarget-cpu=x86-64-v3` |
| `nearcore` | `nearcore` in `Cargo.toml`: opt-level 3, fat LTO, 1 codegen unit, `panic = "abort"`, overflow checks | on x86_64, nearcore's: `-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y`; on macOS none |

RUSTFLAGS reach the C libraries only partly:

- **cc-built C.** `cc` 1.13 (PQClean and mldsa-native) maps `-Ctarget-feature=+x` to `-mx` on x86, so the `nearcore`
  variant compiles that C with SSE4.1, BMI2 and the rest. It does not pass on `-Ctarget-cpu`, so in `v3` the C is
  compiled for the baseline.
- **CMake-built C.** liboqs and aws-lc-sys are built by CMake in Release mode.
- **SIMD paths.** The SIMD code of every C library (PQClean avx2, liboqs avx2, mldsa-native avx2 and AWS-LC) is compiled
  with its own flags and picked at run time, so the RUSTFLAGS do not change it. Rust code (ours, RustCrypto, libcrux,
  fips204) is compiled with the variant's flags. libcrux's AVX2 backend is picked at run time in every variant.

## Stack and size

- **Stack.** `xb.sh stack OUT` runs `xbench stack`: each operation once on a fresh 16 MiB thread, after 12 MiB below the
  stack pointer were painted. The number is from the stack pointer before the call into the measuring closure, so it
  includes that closure's output buffers (pk + sk, or the signature) and everything the library calls, under the variant's
  inlining. The largest of three runs is reported. Heap use is not measured: RustCrypto (with `alloc`) keeps its key
  objects on the heap, and aws-lc-rs and liboqs may allocate, so their figures are stack only.
- **Size.** `xb.sh size OUT [VARIANT]` builds `src/bin/size-*.rs`. Each does ML-DSA-65 keygen, sign and verify through
  one library, with symbols stripped. It reports each file size minus that of `size-none`.

## Running

From `bench/xlib/`:

    bash xb.sh build OUT && bash xb.sh run OUT 5 && bash xb.sh stack OUT && bash xb.sh size OUT
    python3 -I xtable.py check OUT release v3 nearcore
    python3 -I xtable.py time OUT nearcore 65
    python3 -I xtable.py stack OUT nearcore

On the build box, run it as an `rx submit` job and set `OUT` under `~/rx/scratch`.
