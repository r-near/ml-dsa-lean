# bench/xlib: ml-dsa-lean against other ML-DSA libraries

The harness behind [BENCHMARKS.md](../../BENCHMARKS.md). It is its own workspace with its own `Cargo.lock`, and it depends
on nothing else in the repository except the crate itself. So its library versions do not follow `bench/` and
`crosscheck/`, which keep the pins of the differential tests. `src/common.rs` is a copy of `bench/`'s timing loop
(`measure`), input PRNG and machine facts.

## Libraries

| crate (exact pin) | code timed | how it is called |
|---|---|---|
| `ml-dsa-lean` (path, 0.3.0) | this crate, public `api` | `keygen_NN`, `sign_NN`, `verify_NN` |
| `ml-dsa` 0.1.2 (RustCrypto), feature `alloc` (its default) | Rust | `SigningKey::from_seed` (its public key as `from_seed` built it); sign through `ExpandedSigningKey::from_expanded` (deprecated, the only way in from FIPS 204 key bytes) and `sign_internal` with M' = 0 ‖ \|ctx\| ‖ ctx ‖ M; `VerifyingKey::decode` + `verify_with_context` |
| `libcrux-ml-dsa` 0.0.12 | Rust: `portable`, and the top-level functions, which pick AVX2 (`simd256`) on x86_64 or the "neon" backend (`simd128`: portable arithmetic, NEON SHA-3) on aarch64 at run time | `generate_key_pair`, `sign`, `verify` |
| `fips204` 0.5.0 | Rust | `KG::keygen_from_seed`, `PrivateKey::try_from_bytes` + `try_sign_with_seed`, `PublicKey::try_from_bytes` + `verify` |
| `pqcrypto-mldsa` 0.1.2 | PQClean C: `clean`, and `avx2` / `aarch64` as its top-level functions pick them | `keypair`, `detached_sign_ctx`, `verify_detached_signature_ctx`; `clean` through its `ffi` module |
| `oqs-sys` 0.11.0 (liboqs 0.13.0) | C, pq-crystals ref and avx2 code with run-time dispatch (`OQS_DIST_BUILD`), liboqs's own SHA-3, no OpenSSL | `OQS_SIG_ml_dsa_NN_{keypair, sign_with_ctx_str, verify_with_ctx_str}` |
| mldsa-native v2.1.0 (commit `c9999d7`), vendored in `vendor/mldsa-native` | C: portable everywhere; AVX2 on x86_64 Linux and the AArch64 (NEON) backend on aarch64, each with its assembly | `csrc/xb_wrap.inc` (`xb_*`), a copy of crosscheck's wrapper with its own namespace; `src/mn.rs` |
| `aws-lc-rs` 1.19.0 (aws-lc-sys 0.47.0) | AWS-LC 5.12.0 C and assembly, run-time dispatch; its ML-DSA is mldsa-native v2.0.0 (its sources are identical to that release) | `PqdsaKeyPair::from_seed`, `from_raw_private_key` + `sign`, `UnparsedPublicKey::verify` |

`oqs-sys` is the FFI layer of the `oqs` crate; it is used directly so that no call allocates. mldsa-native is vendored
because it is not a Rust crate: `build.rs` compiles three namespaced multi-level builds (portable, AVX2, NEON) with `cc`,
so they link into one binary next to AWS-LC's copy. `vendor/mldsa-native/mldsa` is the release's `mldsa/` directory,
unchanged (tarball SHA-256 `6983c47f9df878dc327d09bf512ccbf092b8077f8dcde8c7c4c43935f5220a5f`).

## Same inputs, same work

- **Inputs.** One splitmix64 stream per parameter set gives 64 keygen seeds, 256 messages of 64 bytes, 256 signing
  randomness values and the key pair. The timed cells use the empty context, because aws-lc-rs has no context parameter.
- **Bytes in, bytes out.** Keygen takes the 32-byte seed and returns the encoded public key and the encoded (expanded,
  skEncode) secret key. Sign takes the encoded secret key, verify the encoded public key and signature. Decoding a key
  into a library's own object is part of the timed call; the extras below build such objects once, outside it.
- **Byte-identical libraries.** Ours, RustCrypto, libcrux, fips204, liboqs and mldsa-native take the seed and the signing
  randomness from the caller, and produce byte-identical keys and signatures. So in "sign, rnd = 0" and "sign, given rnd"
  every one of them runs exactly the same rejection-loop attempts, and the difference is implementation speed.
- **liboqs randomness.** liboqs normally reads its seed and rnd from the OS. The harness installs a custom `OQS_randombytes`
  (`src/oqsrng.rs`) that hands out exactly the value armed before each call, and aborts if a call asks for anything else.
- **Libraries that draw from the OS.** pqcrypto-mldsa (keygen and signing) and aws-lc-rs (signing) cannot be given the
  randomness. Their outputs are not comparable byte for byte, and each signature runs a random number of attempts. They
  are set against ours in "sign, fresh rnd": ours signs with a new rnd from a PRNG on every call, so both sides average
  over the same distribution of attempts. Those cells use rounds four times longer, and their pass filter is 10%. They
  pay one OS RNG call per signature (`getrandom`, `RAND_bytes`) that ours does not; that is well under 1 µs.

### Work the APIs force (cannot be removed)

An audit of every wrapper against the library sources found these differences. The harness keeps them because the
public APIs offer no way around them; BENCHMARKS.md marks the affected cells.

- **aws-lc-rs sign from key bytes recomputes the public key.** `PqdsaKeyPair::from_raw_private_key` runs mldsa-native's
  `pk_from_sk` (range-check s1 and s2, ExpandA, Â·s1, Power2Round, H(pk), compare t0 and tr), which FIPS 204 Sign does not
  need, and then signing decodes the key and runs ExpandA again. The cell `aws-lc-rs+key-pair` times that construction
  alone, and `aws-lc-rs+cached-sk` signs with the key pair built once.
- **aws-lc-rs has no rnd and no context parameter.** Signing is hedged from `RAND_bytes`; the context is always empty.
- **RustCrypto keygen does more than KeyGen.** `SigningKey::from_seed`, its only seeded keygen, also builds the signing
  and verifying precomputations (extra NTTs, a second H(pk), a copy of Â on the heap), and the public key is re-encoded
  from them. `rustcrypto+seed-only` skips encoding the expanded secret key and pays the rest.
- **fips204 keygen returns key objects, not bytes.** `keygen_from_seed` returns NTT-domain objects, and `into_bytes`
  converts them back with inverse NTTs.
- **fips204 checks the secret key.** `PrivateKey::try_from_bytes` range-checks s1 and s2 on every call (not required by
  FIPS 204; cheap).
- **The kept-key extras keep different things.** Ours (`signing_key_NN`, `verifying_key_NN`) and RustCrypto keep Â and
  the NTT-domain vectors. fips204's kept keys hold the NTT-domain vectors but not Â, so they re-run ExpandA per call.
  aws-lc-rs's kept key pair holds only the raw secret key, so it skips `pk_from_sk` but still decodes the key and runs
  ExpandA per call.
- **Heap.** RustCrypto (with `alloc`), PQClean (each incremental SHAKE context), aws-lc-rs and liboqs allocate inside
  some calls; ours, fips204, libcrux and mldsa-native do not.

## The interop gate

Every `interop`, `time` and `stack` run first runs the gate and aborts with `INTEROP FAIL` on any disagreement.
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

That is 1432 checks per set, on x86_64 Linux (with mldsa-native AVX2) and on aarch64 (with mldsa-native NEON). Changing
fips204's rnd to zero makes the gate fail at the first signature, which is how it was tested. Producing ours from the FIPS
204 final keygen and signing (with the domain-separated M'), and getting the same bytes from every library, is the
evidence used here that each library implements FIPS 204 final, not Dilithium round 3 or the draft standard. The timed
cells are checked too: after each parameter set, every output of a compared cell must equal ours.

## Timing method

`xb.sh run OUT PASSES`:

- **Passes.** Each pass runs every build variant once. Within a binary, each cell (set, operation, library) is timed by
  `measure`: warm-up, then rounds of whole passes over the inputs, each round about 0.12 s, giving ns per call per round.
- **One process per implementation.** Each pass runs the interop gate in its own process, then every implementation
  (ours, rustcrypto, libcrux-avx2, ...) in its own fresh process with only its own cells (`--skip-gate --exclusive
  --only IMPL`), the implementations in an order shuffled per pass and the cells within a process shuffled too
  (`--shuffle PASS`). The process builds only that implementation's cells. See "Process state" below for why.
- **Ratios across processes.** "× ours" divides by ours from the same pass of the same binary on the same core, a few
  seconds to minutes apart.
- **Placement.** On Linux each variant runs on its own idle physical core (its hyper-thread sibling idle too at the
  start), all variants at once, under `env -i PATH=... setarch -R taskset -c CPU`. On macOS the variants run one after
  another, the order rotated each pass, unpinned.
- **Contention monitor.** Around every cell, `xbench` reads `/proc/stat` for its core's hyper-thread sibling and its own
  steal time, and writes both into the row (`sibling_busy_pct`, `steal_jiffies`).

`xtable.py` makes the tables:

- **Pass filter.** A pass is dropped for a cell when its own rounds differ by more than 3% (10% for "fresh rnd"), or when
  the sibling was more than 5% busy or the core had steal time during the cell.
- **Reported values.** The median over the kept passes, in µs. The ratio is the median of the per-pass ratio to ours,
  from the same binary and the same pass, over the paired passes: those in which both the cell and ours were kept. The
  spread is the min-to-max range of the kept passes; a ratio has its own spread, over its paired passes.
- **Acceptance.** As in [the zeroize-fix run](../results/2026-12-03-zeroize-fix/README.md): a cell is resolved only with
  at least 3 kept passes and a spread of at most 3% (5% for "fresh rnd"); otherwise it prints as "not resolved". A ratio
  is shown only when its paired passes meet the same rule (at least 3, ratio spread within the same bound); otherwise it
  prints as "n/r", next to the time if the time itself is resolved. The
  control is aws-lc-rs keygen and verify, the same C code in every variant: `xtable.py control` prints its spread and the
  number of dropped cell-passes.
- **Completeness and state check.** `xtable.py check` fails unless every TSV is one complete pass, timed in a clean
  upper state where that matters (see "Process state" below): the gate process ends with
  `INTEROP OK`; every later process ends with `TIME DONE` and times one implementation, each once; every pass has the
  same cells as the variant's other passes; and, where present, the `# PASS DONE impls=...` line that `xb.sh` writes
  after every implementation's process has succeeded lists exactly the implementations timed. A pass cut off after some
  of its processes fails.

### Process state: why one process per implementation

On x86_64, a build of a Rust crate with no target features is all legacy-SSE code, and it runs about 1.4 times slower
when the upper halves of the ymm registers are "in use": after AVX code has returned without `vzeroupper`, every
legacy-SSE instruction that writes a register merges with that register's old upper bits, which turns independent
instructions into one dependency chain on Zen 4. VEX-encoded builds (any AVX target feature, including `+fma`) are
immune. aws-lc's AVX2 assembly returns without `vzeroupper`; gcc-compiled AVX2 C (PQClean, liboqs, mldsa-native's
backend) ends its functions with it, which cleans the state again. The evidence, and the step-by-step codegen of each
flag set, are in [`../results/2026-12-05-build-flags/research/`](../results/2026-12-05-build-flags/research/README.md).

That explains the two speed states that [`bench/results/2026-11-06.md`](../results/2026-11-06.md) ("Process state") and
the first full cross-library run saw: in one process that times every library, aws-lc-rs dirtied the state and the
gcc-compiled AVX2 C cleaned it, so the same cell read, for example, 559 or 790 µs (our ML-DSA-65 sign) from pass to pass
(`../results/2026-12-04-cross-library/linux-inprocess/`). Running each implementation in its own process was not
enough: until 2026-12-05 every process built every library's cells first, and building aws-lc-rs's cached key pair runs
aws-lc's assembly, so every `release` process timed in the slow state. Now:

- **One process per implementation, and only its cells.** With `--exclusive --only IMPL`, `xbench` builds only that
  implementation's cells, so no other library's code runs in the process, setup included. aws-lc-rs's cached key pair is
  built on the cell's first (warm-up) call. A fresh process is the state a program that uses one ML-DSA library starts in.
- **The upper-state guard.** Every timing process prints whether its Rust code is VEX (`# vex build:`), and every ROW
  records XINUSE (`xgetbv` with ECX = 1, `src/upper.rs`) at the start and the end of the cell (`xinuse_start`,
  `xinuse_end`). For a non-VEX build, `xtable.py check` fails if the first cell of a process starts with the upper state
  dirty (YMM_Hi128 or ZMM_Hi256 in use), or if a cell starts dirty when no earlier cell of the same implementation
  dirtied it: only the timed implementation's own code may dirty it, even in a process that times several (a
  hand-run `--only a,b` or a run without `--exclusive`). It prints which implementations' own cells did (in the
  `release` run, only aws-lc-rs). Output from before the guard fails `check`.
- **Proof that the guard works.** `--eager-setup` (diagnostic) builds every library's cells and the aws-lc-rs key pair up
  front, as before. In a `release` pass run that way, `check` rejects every process; the same pass without it passes
  (`../results/2026-12-05-build-flags/guard/`).

### Why the contention monitor

The first pilot (`../results/2026-12-04-cross-library/pilot/`) saw some cells run up to 1.5 times slower in one pass than
in the others, with all rounds of that pass alike, so the round filter kept them. `diag.sh OUT VARIANT` runs one binary
under a fixed layout, with ASLR, without the gate, with 16 heap offsets, and with a deliberate load on the sibling. With
the sibling idle, every cell repeated within about 2% in every one of those configurations. Loading the sibling slowed
every cell by 1.31 to 1.66 times, and the slow runs that happened on their own were exactly the ones in which the monitor
saw the sibling busy (`../results/2026-12-04-cross-library/diag/`). The cause was other jobs on the shared
machine landing on the sibling, not the build, the layout or the cell order.

## Build variants

| variant | profile | RUSTFLAGS |
|---|---|---|
| `release` | cargo's `release` (opt-level 3, 16 codegen units, no LTO) | none (x86-64 baseline: SSE2) |
| `nearcore` | `nearcore` in `Cargo.toml`: opt-level 3, fat LTO, 1 codegen unit, `panic = "abort"`, overflow checks | on x86_64, nearcore's: `-Ctarget-feature=+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq -Cforce-unwind-tables=y`; on macOS none |
| `nearcore-avx2` (x86_64) | `nearcore` | nearcore's, plus `-Ctarget-feature=+avx,+avx2` |
| `v3` (x86_64, on request) | `release` | `-Ctarget-cpu=x86-64-v3` |

RUSTFLAGS reach the C libraries only partly:

- **cc-built C.** `cc` 1.13 (PQClean and mldsa-native) maps `-Ctarget-feature=+x` to `-mx` on x86, so the `nearcore`
  variants compile that C with SSE4.1, BMI2 and the rest. It does not pass on `-Ctarget-cpu`.
- **aws-lc-sys and liboqs.** liboqs is built by CMake in Release mode. aws-lc-sys's build follows `-Ctarget-feature`
  too: its SSE4 and VEX instruction counts rise with `+sse4.1` and `+avx` (`../results/2026-12-05-build-flags/research/`,
  "How to read the control").
- **SIMD paths.** The SIMD code of every C library (PQClean avx2, liboqs avx2, mldsa-native AVX2 and NEON, AWS-LC) is
  compiled with its own flags; PQClean, liboqs and AWS-LC pick it at run time, and the harness checks for AVX2 before it
  calls mldsa-native's AVX2 build. Rust code (ours, RustCrypto, libcrux, fips204) is compiled with the variant's flags.
  libcrux's AVX2 backend is picked at run time in every variant.

## Stack and size

- **Stack.** `xb.sh stack OUT` runs `xbench stack`: each operation once on a fresh 16 MiB thread, after 12 MiB below the
  stack pointer were painted. The number is from the stack pointer before the call into the measuring closure, so it
  includes that closure's output buffers (pk + sk, or the signature) and everything the library calls, under the variant's
  inlining. The largest of three runs is reported. Heap use is not measured.
- **Size.** `xb.sh size OUT [VARIANT]` builds `src/bin/size-*.rs`. Each does ML-DSA-65 keygen, sign and verify through
  one library, with symbols stripped. It reports each file size minus that of `size-none`. mldsa-native has no probe.

## Running

From `bench/xlib/` on Linux x86_64 (cmake, clang for bindgen, a C compiler):

    bash xb.sh build OUT && bash xb.sh run OUT 7 && bash xb.sh stack OUT
    bash xb.sh size OUT nearcore && bash xb.sh size OUT release
    python3 -I xtable.py check OUT release nearcore nearcore-avx2
    python3 -I xtable.py control OUT nearcore
    python3 -I xtable.py doc OUT nearcore 65      # the BENCHMARKS.md tables
    python3 -I xtable.py time OUT nearcore        # every cell, every set, with the extras
    python3 -I xtable.py stack OUT nearcore
    bash diag.sh OUT release                      # the stability diagnostic

On macOS the variants are `release` and `nearcore`. On the build box, run it as an `rx submit` job and set `OUT` under
`~/rx/scratch`.
