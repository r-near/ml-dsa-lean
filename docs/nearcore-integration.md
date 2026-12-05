# nearcore integration notes

Notes from an outside reader of nearcore at cd5a94457 (2026-11-03), read-only; nothing in nearcore was built or run, and
the notes may be out of date or wrong for later commits. File:line cites are repo-relative paths into that tree. This
document lists facts and options; the decisions are nearcore's. `ml-dsa-lean` is an independent personal project, not
affiliated with or endorsed by NEAR, and nearcore is only an example of a consumer. Our side: `src/api.rs`,
`tools/stack/README.md`, `docs/assurance.md`.

## 0. Starting point: nearcore already ships ML-DSA-65

nearcore at this commit has ML-DSA-65 (FIPS 204) accepted in transactions and as access keys since protocol version
85, plus an `ml_dsa_verify` host function behind a config gate, all backed by `aws-lc-rs` 1.18.2
(`docs/architecture/how/post_quantum_signatures.md` lines 8–35; `Cargo.toml:143`, `Cargo.lock` for the version). ML-DSA-44
and ML-DSA-87 are not present. So this crate is not a first ML-DSA integration but a candidate alternative backend
for the existing ML-DSA-65 paths, and a possible source of 44/87 if nearcore ever wants them. Verification of the
existing 65 paths is consensus-critical: every node must return the same verdict for every (key, message, signature),
including malformed ones. The nearcore doc states the message is passed with an empty context string
(`post_quantum_signatures.md` §7), which is `ctx = &[]` in our `api`. Our crate's evidence that its Verify equals
the Lean transcription of FIPS 204's Verify on every input on which either returns (the transcription is trusted, not
the standard itself) is in `docs/assurance.md` §1.1; the verdict differential against aws-lc-rs 1.18.2
(`tests/awslc_diff.rs`, `docs/assurance.md` §4) found 0 differences in about 3.2M verify comparisons, incl. malformed
inputs, with ctx = "" as nearcore uses it. It is a test, not a proof about aws-lc. The §1.1 statement is about the function
`api::verify_65` runs, which is the 4-way verify in every build: it is proved equal to the scalar one (`docs/assurance.md` §1.5), nothing
chooses between them at run time, and the crate has no `unsafe` and no CPU detection. What is not proved, on the verify paths, is the
compilation of the proved source by rustc and LLVM for the target features of the build (`docs/assurance.md` §3 item 3, §5),
which matters for a consensus-critical verdict (§4, §5 item 6).

## 1. Key and signature representation today

`core/crypto/src/signature.rs`:

| Item | Where | ML-DSA-65 detail |
|---|---|---|
| `KeyType { ED25519 = 0, SECP256K1 = 1, MLDSA65 = 2 }` | :39–43; `TryFrom<u8>` :81–92; strings `"ml-dsa-65"` :62, :75 | the only ML-DSA variant |
| Sizes | :20–31 | pk 1952, sk (raw) 4032, sig 3309, seed 32, handle 32 |
| `PublicKey::MLDSA65(MlDsa65PublicKey(Box<[u8; 1952]>))` | enum :248–255, `len()` :262–271 | boxed so the enum stays small (:149–151) |
| Borsh `PublicKey` | :398–425: 1-byte tag (`KeyTag`, :352) then raw bytes; tag 2 = full ML-DSA-65 key | 1 + 1952 bytes; tag 3 is rejected here (:422–425) |
| `PublicKeyHandle::MlDsa65(32-byte SHA3-256)` | :515–523, hash derivation :164–172 | the trie stores the hash, not the key (`trie_id_len` :326–337); domain tag `near:ml-dsa-65-pubkey-hash:v1` (`hash_domain.rs:9,15`) |
| `Signature::MLDSA65(MlDsa65Signature(Box<[u8; 3309]>))` | enum :1024–1028 | borsh = 1-byte `KeyType` (2) then 3309 bytes (:1131–1149, :1151–1180) |
| `SecretKey::MLDSA65(Box<[u8; 4032]>)` | :735–739; sign :783–794 | raw FIPS 204 private key; validated by `PqdsaKeyPair::from_raw_private_key` at parse (:898) |
| serde / `Display` / `FromStr` | `"ml-dsa-65:<bs58>"` for keys and signatures (:387, :1181–) | JSON is a string, borsh is binary |

Byte sizes for all three sets (FIPS 204 Table 2; ours are the `[u8; N]` types in `src/api.rs`):

| Set | pk | sk (expanded) | signature | borsh `PublicKey` (tag + pk) | borsh `Signature` (tag + sig) |
|---|---|---|---|---|---|
| ML-DSA-44 | 1312 | 2560 | 2420 | 1313 | 2421 |
| ML-DSA-65 | 1952 | 4032 | 3309 | 1953 | 3310 |
| ML-DSA-87 | 2592 | 4896 | 4627 | 2593 | 4628 |

**Where 44/87 would plug in** (if nearcore wanted them; each is a protocol decision): a new `KeyType` and `KeyTag` value
and string (:39, :81, :352, :62/:75), new variants in `PublicKey`, `PublicKeyHandle`, `Signature` and `SecretKey`
(each match is exhaustive by design, :49–53), new length constants, a hash domain tag per set (`hash_domain.rs`), the
`Signature::verify` arm (:1108–1111), `PublicKeyBuffer::new` for host-function key decoding
(`runtime/near-vm-runner/src/logic/logic.rs:172–`), `trie_id_len`, the `ProtocolSchema` hash cascade
(`post_quantum_signatures.md` Caveat 8), gas parameters, Rosetta and test utilities. The existing doc records that
borsh tags are permanent once a network accepts them (Caveat 1). For ML-DSA-65 alone, using this crate changes only the
function bodies: `Signature::verify` (:1108–1111, now `UnparsedPublicKey::new(&ML_DSA_65, pk).verify(data, sig)`),
`SecretKey::sign` (:783–794), `SecretKey::public_key` (:798–818) and seed derivation (`ml_dsa_65_secret_from_seed`, :844).
Our equivalents: `verify_65(&pk, m, &[], &sig)`, `sign_65(&sk, m, &[], &rnd)`, `keygen_65(&xi)`, all taking the boxed arrays by
reference without copying (`src/api.rs:287–307`, `:278–283`). `sign_65` takes `rnd` explicitly (32 random bytes or 32
zero bytes), which aws-lc-rs's `sign` hides, so deterministic-versus-hedged behavior must be chosen. One caveat for
`from_raw_private_key`-style validation: `sign_65` does not validate the key; `sk_is_well_formed_65` and `pk_from_sk_65`
are the optional checks (`docs/assurance.md` §1.4).

## 2. Where signatures are verified

All of these call `Signature::verify(data, &PublicKey) -> bool` (`signature.rs:1069`), so a backend swap behind that
function reaches every site. Validator keys are ed25519-only today (`is_valid_staking_key`,
`core/crypto/src/key_conversion.rs:6–12`; `post_quantum_signatures.md` §8), so block, chunk, approval and endorsement
verification never sees ML-DSA at this commit; the sites are listed because they would if validator keys changed.

| Site | Location |
|---|---|
| Transaction signature, on admission | `core/primitives/src/transaction.rs:339–343` (`ValidatedTransaction::new`); `validate_transaction` `runtime/runtime/src/verifier.rs:112–119`; run in parallel on rayon in `runtime/runtime/src/lib.rs:1999–2025`; `verify_transaction_signature` tries a list of keys, `transaction.rs:1208–1215` |
| Delegate actions (inner signer) | `core/primitives/src/action/delegate.rs:89`, `:213`; `runtime/runtime/src/actions.rs:453` |
| Block header | `core/primitives/src/block_header.rs:1740–1742`; `chain/chain/src/signature_verification.rs:78–85` |
| Chunk header | `chain/chain/src/signature_verification.rs:35–75` |
| Block approvals (one message, up to one signature per validator) | `chain/chain/src/approval_verification.rs`: the two verify calls are at `:33` and `:71`; each loop verifies the same `message_to_sign` against each approver's key |
| Chunk endorsements | `core/primitives/src/stateless_validation/chunk_endorsement.rs:88–97`, `:133–134` (V2 verifies two signatures); `core/primitives/src/spice/chunk_endorsement.rs:97`, `:178` |
| Partial witnesses, contract distribution | `stateless_validation/partial_witness.rs:73`, `:185`; `stateless_validation/contract_distribution.rs`: 8 `.verify(` call sites, at `:139`, `:210`, `:332`, `:459`, `:806`, `:879`, `:946`, `:1005` (the `verify_signature` wrappers at `:113`, `:138`, `:300`, `:413`, `:765` dispatch to them) |
| Generic validator signature | `chain/epoch-manager/src/adapter.rs:787–796` |
| Network (account data), on a rayon pool | `chain/network/src/accounts_data/mod.rs:235–300` via `chain/network/src/concurrency/rayon.rs:10–17` |
| Host functions | `ed25519_verify` `runtime/near-vm-runner/src/logic/host.rs:2028–`; `ml_dsa_verify` `:2261–2321` (65 only: `MlDsa65Signature`, `MlDsa65PublicKey`, length check, then `Signature::verify` at :2320) |

**Gas pattern of the host functions** (`host.rs:2259–2260`): `input_cost(sig) + input_cost(msg) + input_cost(pk) + base +
byte · message_len`. Parameters (`core/parameters/res/runtime_configs/parameters.yaml`): `ed25519_verify` base
210,000,000,000 and 9,000,000 per message byte (:215–216); `ml_dsa_verify` base 540,000,000,000 and 11,000,000 per
message byte (:220–221, "derived from measurements relative to ed25519"). The host function is gated by
`ml_dsa_verify_host_fn` (`parameters.yaml:350`, enabled in `87.yaml:14`, import list `imports.rs:162`).
Transaction-level ML-DSA-65 verification is charged at conversion as `ml_dsa_65_verification_cost` = 100 Ggas per
signature, including each `Delegate` action's inner signer (`parameters.yaml:404`, `core/primitives/src/fees.rs:624–668`;
rationale and the per-signature wording in `post_quantum_signatures.md` §6, which cites
mean ≈ 80 µs on aws-lc and says pricing must cover the worst observed case, Caveat 4). These costs were calibrated for aws-lc.
Changing backend changes the measured time (section 6 has our numbers, with aws-lc-rs measured in the same runs, but on
hardware that is not the machine behind the ≈ 80 µs figure), so the gas calibration would need re-measuring on one machine;
this is a nearcore decision.

## 3. Stack: nearcore's threads against our measured worst case

Our figures (`tools/stack/README.md`, release, x86_64 static walk of the final tree, round 14; KB below the caller's frame; ML-DSA-44 / 65 / 87):

| Call | KB |
|---|---|
| `verify_*` (one-shot) | 64 / 90 / 132 |
| `verify_prepared_*` | 31 / 38 / 50 |
| `verifying_key_*` (plus 20.5 / 36.9 / 65.6 KB key object in the caller's frame) | 50 / 74 / 111 |
| `sign_*` | 96 / 139 / 201 |
| `keygen_*` | 62 / 96 / 144 |
| debug (opt-level 0, with debug assertions; `cargo test` without `--release`) | see the next table |

Dev profile (opt-level 0), x86_64 painted, bytes, from the dev-profile column of the `tools/stack/README.md` results
table (release static walk in parentheses; the ratio is not uniform, from 1.4 times for `keygen_87` to 4.2 times for `verify_prepared_44`):

| Call | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|---|---|---|---|
| `verify_*` | 258,776 (64,232) | 313,464 (89,816) | 398,968 (131,848) |
| `sign_*` | 160,784 (96,288) | 223,488 (139,200) | 310,608 (200,928) |
| `keygen_*` | 100,936 (62,008) | 143,824 (95,864) | 204,176 (144,472) |
| `verifying_key_*` | 172,424 (49,688) | 232,872 (74,296) | 331,176 (111,032) |
| `signing_key_*` | 172,760 (52,872) | 260,840 (77,464) | 416,424 (116,408) |
| `verify_prepared_*` | 129,376 (31,144) | 144,608 (38,296) | 168,504 (49,576) |
| `sign_prepared_*` | 131,824 (53,968) | 175,072 (72,304) | 229,424 (95,120) |

Both tables are the run of `tools/stack` of 2026-12-04 (`nightly-2026-10-06`), after the 4-way ExpandA in KeyGen, `pk_from_sk` and Sign's key half; the verify rows equal the round-14 run except the dev-profile column (16 to 48 B smaller). The one-shot `verify_*` and `verifying_key_*` rows are the 4-way verify's (round 12): 19 / 19 / 21 KB and 15 / 17 / 76 KB more than in 0.1.0; the 87 figure of `verifying_key_*` includes a second copy of the key that the compiler does not elide (`bench/results/2026-11-09-p13.md` section 2). The key
constructors also place the returned key object in the caller's frame (20.5 / 36.9 / 65.6 KB for
`verifying_key_*`, 28.8 / 48.2 / 81.0 KB for `signing_key_*`). The largest dev-profile figure is `signing_key_87`,
about 416 KB below the caller's frame plus the 81 KB result slot. (The dev-profile `verify_*` figures, 259 / 313 / 399 KB, are opt-level 0 numbers; the same function in a release build with
fat LTO takes 63 / 90 / 131 KB, below.)

nearcore's `[profile.release]` is `lto = "fat"` with `codegen-units = 1` and its flags have no AVX2, so the numbers that apply to it are the `lto` rows of `bench/results/2026-11-09-p12.md`. The verify chain is `#[inline(always)]` (commit 4d4bedb), which keeps
the frames 32-byte aligned and the stack-offset scan clean in a build **with** `+avx2`; it is a stack cost in a build without it. Measured, fat LTO, `verify_*` in KB for ML-DSA-44 / 65 / 87:
static walk 63 / 90 / 131 with the attribute against 48 / 72 / 110 without it (fv-p11: 45 / 71 / 102). (The round 12 version of this paragraph also gave painted figures of 259 / 313 / 399 and 85 / 115 / 170 KB; they were read from the dev-profile block of the harness output and are withdrawn. A painted release build with fat LTO agrees with the static walk: 63.0 / 89.7 / 130.6 KB with the attribute, `bench/results/2026-11-09-p13.md`.)
The scan of the tree without the attribute (a0292a3) under nearcore's flags (no AVX2), run while other jobs loaded the box, had no padding above 1.1 times the median for `verify` or for ML-DSA-44 / 65 `vk`
(three of 257 for 87 `vk` and five of 257 for 87 `prepared`; the box ran three BINSEC containers during that scan, and no cause is given for those outliers); with `+avx,+avx2` it had 30 of 257 for 44 `verify` (largest 34.4 µs against a median of 26.2), 77 of 257 for 44 `vk`, and some for 65. So the attribute buys layout robustness
only for builds with AVX2, and nearcore's flags are not such a build. A consumer that builds with nearcore's flags, wants the smaller stack and does not enable AVX2 can remove the attribute (the change is commit 4d4bedb, with its re-extraction and the check script that expects the attribute; the stack figures in the documents of 06cbdef would then go back to the 56 / 80 / 118 KB of the default profile, and the `+avx2` stack scan fails).

Thread stacks found in nearcore (a grep for `stack_size`, `RUST_MIN_STACK` and thread builders over the whole tree
found only the two entries marked explicit; no `actix` appears in `Cargo.toml`):

| Thread | Stack | Where |
|---|---|---|
| rayon global pool (explicit) | 8 MiB | `neard/src/main.rs:58–60`; parallel transaction validation (:1999–2025 above) and `RayonAsyncComputationSpawner` (`core/async/src/futures.rs:171–176`) run on it unless a local pool is installed there (not checked) |
| compiler-daemon workers (explicit) | 8 MiB default (`DEFAULT_THREAD_STACK_SIZE_BYTES`), configurable: the parent passes `thread_stack_size_bytes` to the child in `COMPILER_DAEMON_STACK_SIZE_ENV` (`protocol.rs:10`, `parent.rs:94`, `:118`, `child.rs:94`) | `runtime/near-vm-runner/src/compiler_daemon/mod.rs:52`, `child.rs:47–49` (wasm compilation, not signatures) |
| Chunk-application workers (`apply_chunks_spawner`, `chain/chain/src/chain.rs:303`, `:461`; it was not traced whether the VM, and so `ml_dsa_verify`, runs on exactly these threads) | no `stack_size` call, so the std default (2 MiB, or `RUST_MIN_STACK`) | `ApplyChunksSpawner::Default` is `ThreadPool` (`core/async/src/thread_pool.rs:414–432`), whose workers on unix come from `thread_priority::ThreadBuilder` with name, policy and priority only (`:223–239`; the `std::thread::Builder` at :242–252 is the non-unix branch) |
| `StdThreadAsyncComputationSpawner` | std default | `core/async/src/futures.rs:155–160` |
| Actor runtimes: one tokio worker each | tokio default (2 MiB), no `thread_stack_size` | `core/async/src/tokio/runtime_handle.rs:117–120`, `core/async/src/tokio/futures.rs:12–15`, `neard/src/cli.rs:577–580` |
| Main thread | OS default (not set by nearcore) | |

Against a 2 MiB stack: Verify 44 uses 3.1%, Verify 65 4.3%, Verify 87 6.3% and Sign 87 9.6% (201 KB; `tools/stack/README.md` "Notes for
nearcore" has the same figures). **Against a 64 KB (65,536 B) stack**, with the figures above: one-shot `verify_44` (64,232 B) leaves only about
1.3 KB and `keygen_44` (62,008 B) about 3.4 KB before any frame above the call, which is no margin (the figure was about 16 KB for `verify_44` before the 4-way verify of round 12, and this document said so until round 14);
one-shot Verify 65/87, KeyGen 65/87 and Sign do not fit. The prepared calls do fit: `verify_prepared_44` / `65` / `87` use 31.1 / 38.3 / 49.6 KB and leave 34.4 / 27.2 / 16.0 KB, with the key held by the
caller (heap or static), before the frames above the call. The key constructors need the callee plus the key object in the caller's frame: `verifying_key_44` is 49.7 + 20.5 = 70.2 KB, more than 64 KiB, so a key has to be
built on a larger stack and kept on the heap. On a 128 KiB stack one-shot Verify 44 and 65 fit (66.8 and 41.3 KB to spare) and `verify_87` (131,848 B) does not, by 0.8 KB; on 256 KiB every function fits,
Sign 87 with 52.9 KB to spare. Under nearcore's fat LTO (the second table of `tools/stack/README.md`, static walk) the one-shot figures are 1 to 1.3 KB lower: `verify_44` takes 63.0 KB (2.5 KB to spare in 64 KiB) and `verify_87` 130.6 KB (0.5 KB to spare in 128 KiB), so the margin is still too small to use. What is not measured: the frames
already on the stack when verification starts. For `ml_dsa_verify` those include the VM's own frames (wasmtime sets
`max_wasm_stack(1 GiB)` and relies on instrumented stack metering, `runtime/near-vm-runner/src/wasmtime_runner/mod.rs:193`;
`max_stack_height` is 262,144, `parameters.yaml:303`) and async state machines, none of which this repository measured
(`tools/stack/README.md` says the same for a VM). If any call site runs on a thread with a reduced stack, the one-shot
`verify_*` frame is the large one; `verify_prepared_*` is about half.

## 4. Build configuration

- `[profile.release]`: `overflow-checks = true`, `panic = 'abort'`, `lto = "fat"`, `codegen-units = 1`
  (`Cargo.toml:388–392`). `dev-release` inherits it with `lto = false`, `codegen-units = 16`, `debug-assertions = true`
  (:395–399). Under the Aeneas model arithmetic overflow is a `fail`, and the `_exact` theorems say the extracted code never
  fails (`docs/assurance.md` §1.1), but the compiled code under overflow checks is only tested empirically:
  `scripts/ci.sh` steps `nearcore-test`, `nearcore-test-avx2` and `nearcore-test-zeroize` run the test suite (ACVP,
  Wycheproof, the differentials; the last one `tests/zeroize.rs` with the `zeroize` feature) with nearcore's release
  settings and its x86_64 rustflags, on 1.95.0, and `nearcore-build` checks that `-C overflow-checks=on` is on the crate's
  rustc line and that `target_feature="sse4.2"`, `"bmi2"`, `"lzcnt"` and `"movbe"` are in rustc's cfg. Both passed on a Linux machine on 2026-11-03,
  with and without the `avx2` feature (a no-op since round 12). The step prints cargo's unit graph first: every unit is `opt=3 lto=fat cgu=1
  overflow_checks=True`; the library build unit is `panic=abort`, the test units are `panic=unwind` because cargo ignores
  `panic = "abort"` for test targets (so the tests exercise overflow checks, not the abort path). A passing run is an empirical
  check on those inputs, not a proof that no overflow can occur in the compiled code.
- Dev and test builds: `[profile.dev]` is `panic = 'abort'` (`Cargo.toml:385–386`). Per-package overrides give seven named
  crates `opt-level = 3` (`:408–421`) and **every other non-workspace dependency `opt-level = 1`** via
  `[profile.dev.package."*"]` (`:422–423`); cargo's `"*"` override does not apply to workspace members. `dev-release` is
  release without LTO (:395–399). So there are two cases for this crate in a dev or test build:
  1. As a registry or git dependency (a non-workspace package), it builds at `opt-level = 1`.
  2. Vendored as a workspace member (a path crate under the root `Cargo.toml` `members`, `:22`), the `"*"` override does
     not apply and it builds at the dev default, `opt-level = 0`. That is where the `zeroize` stack-residue scans fail
     and where the stacks are largest (the dev-profile table in section 3).

  Our stack figures are measured for release and for opt-level 0, not for 1. The `zeroize` feature's stack-residue tests
  (`tests/zeroize.rs`: 27 scan tests, nine per parameter set) pass in release (27 of 27, also under nearcore's profile on
  1.95.0). At opt-level 0, now that the
  `api` clears its stack with `zeroize`, the 15 that go through the `api` pass and the 9 that call a single Sign attempt
  directly fail (x86_64 Linux, three runs; Z-1 in `docs/assurance.md` §6). Before that, 21 of the 24 failed at opt-level 0.
  Run with `CARGO_PROFILE_DEV_OPT_LEVEL=1` (the whole crate and test at opt-level 1, which approximates case 1) all 28 tests
  of the file then passed on a Linux x86_64 machine on the tree with the extended KeyGen wipes (before them, 26 of 28: `keygen_44` and
  `keygen_65` failed), and all 28 on an aarch64 macOS machine (before and after that change). The 3 scans of `sample_in_ball`'s
  sign bits added since (a regression test for a wipe that LLVM 22, nearcore's 1.95.0, deleted before c53ee71) fail at opt-level 1
  on both machines: a register-allocator copy of the bits (Z-1); through the `api` the stack clear covers it. `scripts/ci.sh`
  runs the 15 scans that pass at opt-level 0 (all but the attempt scans) in `test-zeroize` and all 27 in release (`test-zeroize-release`, and `nearcore-test-zeroize` under
  nearcore's profile). So the wipe behavior documented in `src/api.rs` should be read as a property of optimized builds on
  the measured toolchain; drop and the explicit wipes (`signing_key_*` drop, `Shake::wipe`, the decoded-key wipes) are not
  affected, which the `signing_key_drop_wipes` and `shake_wipe_zeroes_the_sponge` tests check, and they pass at opt-level 0
  and in release. A nearcore test run in its dev profile would not show the stack-residue results.
- x86_64 target features: `+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq`, plus
  `-Cforce-unwind-tables=y` (`.cargo/config.toml:9`; the profiling config adds frame pointers). **There is no `avx` or `avx2`**
  in that list, but `+fma` turns on AVX in LLVM (and with it SSE4.2 and VEX encoding); it does not turn on AVX2. The crate has no FMA instruction to use:
  its machine code under `+fma` is identical to that under `+avx` (`bench/results/2026-12-05-build-flags/research/`). Verify runs the 4-way Keccak in every build, and what the compiler makes of it depends on
  those flags: under nearcore's flags as they stand the integer arithmetic is 128-bit VEX code and only the Keccak's bitwise steps use 256-bit registers, which takes ML-DSA-65 one-shot verify 57.9 µs against 88.4 µs for the scalar functions (`docs/assurance-history.md` §5,
  Benchmarks; `bench/results/2026-11-09-p12.md`). The 38.4 µs figure needs AVX2 at compile time: nearcore would add `-C target-feature=+avx,+avx2` or
  `-C target-cpu=x86-64-v3` to its target features, and the binary would then require a CPU with AVX2. **This document does not claim that nearcore's current feature floor
  (FMA, BMI1/2, MOVBE and the others) guarantees AVX2 on the machines that run nearcore**, so changing the flags is nearcore's decision after it knows its validator hardware.
  The crate no longer has a run-time choice: the `avx2` Cargo feature is a deprecated no-op (0.1.0 had a feature that dispatched the NTT, `verify_NN` and `verifying_key_NN`
  at run time on a cached CPUID check; that dispatch and its `unsafe` are gone, and with them the assumption that a CPU check is right). What the compiler does with the proved source is
  the ordinary compiler trust (`docs/assurance.md` §1.5, §3, §5). Because nothing depends on the CPU at run time, two validators run the same compiled code for the same input as long as
  they run the same build; `scripts/ci.sh` runs the tests under nearcore's flags (`nearcore-test`), with AVX2 target features added (`nearcore-test-avx2`), and checks that
  the 4-way permutation is 256-bit code in the latter (`avx2-inlining`). The CT results for the `nearcore` profile do not cover nearcore's exact build (`docs/assurance.md` §4.1).
- What the flags are worth (README.md, "Speed and build flags", from `bench/results/2026-12-05-build-flags/`): against no
  flags, nearcore's flags take ML-DSA-65 sign from 556 to 385 µs and verify from 72 to 58 µs under nearcore's profile.
  They already include the VEX gain (through `+fma`) and the BMI1/BMI2 gain in Keccak, so AVX2 is the one choice left
  (sign 306 µs, verify 38 µs, and an AVX2-only binary). `-C target-cpu=x86-64-v2` should not be used: its tuning turns
  Keccak's rotates into `shldq`, which is slow on Zen 4. A build of this crate without AVX (no flags) runs about 1.4
  times slower in a thread where AVX code has returned without `vzeroupper`, as aws-lc's AVX2 assembly does; nearcore's
  flags are immune, because they make all the crate's vector code VEX. Constant-time coverage: BINSEC cannot lift VEX, so
  `nearcore-exact` has 49 of 113 probes `unknown` (`docs/assurance.md` §4.1), and an `+avx2` build has NTT probes only.
- Toolchain: `rust-toolchain.toml:12` pins 1.95.0 with a comment not to bump past 1.87-era wasm behavior for contract
  developers (:6–10); workspace `rust-version = "1.95.0"`, edition 2024 (`Cargo.toml:4–5`). Our `rust-version` is 1.86
  (set by the old `avx2` feature's safe `#[target_feature]` functions, which are gone, and kept because CI builds with it;
  `Cargo.toml` comment), edition 2024. `scripts/ci.sh` builds on 1.86.0 and on 1.95.0.
- Linting policy: nearcore's workspace `[lints.clippy]` denies correctness, suspicious and perf (`Cargo.toml:95–99`); nothing
  there forbids `unsafe`. Our crate has no `unsafe` (`#![forbid(unsafe_code)]` in every configuration).
- `deny.toml`: licenses allow only MIT, Apache-2.0 and Apache-2.0 WITH LLVM-exception; `unknown-git = "deny"`;
  `multiple-versions = "deny"`. Our crate is `MIT OR Apache-2.0`, has no non-optional dependencies, and its optional one
  is `zeroize` (already in nearcore's lockfile; version compatibility not checked). The RustCrypto git dependency in our
  `[dev-dependencies]` is used only by our tests and is not part of a downstream's graph; `deny.toml` in this repo checks
  that graph (`scripts/ci.sh`, step `deny`).
- **wasm32:** nearcore does not appear to need this crate on wasm32. Contracts are separate crates (for example
  `runtime/near-test-contracts/test-contract-rs/Cargo.toml` depends on `base64` and `serde_json`, not `near-crypto`) and
  verify signatures through the host functions; `near-crypto` itself pulls in `aws-lc-rs` and `secp256k1`. The toolchain file installs the
  `wasm32-unknown-unknown` target (`rust-toolchain.toml:14`) for contract builds. Our crate is `no_std` and builds for wasm32
  (`scripts/ci.sh` steps `wasm32`, `wasm32-zeroize`, 1.95.0, `wasm32-unknown-unknown`, library only; both passed on 2026-11-03), so an in-contract verifier is possible, with the
  shadow-stack caveat in `tools/stack/README.md` (Verify 87 about 131 KB against rust-lld's 1 MiB default).

## 5. Public API and semver

`src/lib.rs` makes only `pub mod api` public; the other modules are public only under the `internals` feature, which is for
tests and fuzzing and is turned on by the crate's self dev-dependency (`Cargo.toml:29–37`). The crate is
published on crates.io as `ml-dsa-lean` (0.2.1 at the time of writing), `license = "MIT OR Apache-2.0"`.

Public surface of `api` (39 functions and 6 types, the same per set NN ∈ {44, 65, 87}; `src/api.rs`):

| Function | Signature shape |
|---|---|
| `keygen_NN(xi: &[u8; 32])` | `([u8; PK], [u8; SK])` |
| `sign_NN(sk, m: &[u8], ctx: &[u8], rnd: &[u8; 32])` | `Option<[u8; SIG]>` (`None`: `ctx.len() > 255` or κ budget exhausted) |
| `verify_NN(pk, m, ctx, sig)` | `bool` |
| `sign_internal_NN(sk, m_prime, rnd)`, `verify_internal_NN(pk, m_prime, sig)` | FIPS 204 Algorithms 7/8, M′ supplied by the caller |
| `verifying_key_NN(pk)`, `verify_prepared_NN(vk, m, ctx, sig)`, `verify_internal_prepared_NN` | `VerifyingKeyNN` (`Clone`; 20,544 / 36,928 / 65,600 B; private field) |
| `signing_key_NN(sk)`, `sign_prepared_NN(ssk, m, ctx, rnd)`, `sign_internal_prepared_NN` | `SigningKeyNN` (not `Clone`; 28,768 / 48,224 / 80,992 B; wipes on drop with `zeroize`) |
| `sk_is_well_formed_NN(sk)`, `pk_from_sk_NN(sk)` | `bool`, `Option<[u8; PK]>`; optional checks, not FIPS steps |

Cargo features: `zeroize` (optional dependency; the zeroize build is extracted and proved too, `docs/assurance.md` §1.9; it also
clears the stack each secret-handling `api` call used, which raises peak stack to up to 438 KB, `tools/stack/README.md`), `avx2` (a deprecated no-op), `internals` (not a supported surface).

What would need to stabilize, as options rather than recommendations:

1. **Version.** A 0.x version promises little across minor versions (Cargo treats 0.2 and 0.3 as incompatible). nearcore could
   pin an exact version or vendor the crate as a path or git dependency.
2. **Naming and types.** The API is 3 × 13 free functions with literal array sizes in signatures and no exported length
   constants; options are to export `PK_LEN`/`SK_LEN`/`SIG_LEN` per set, to add newtypes, or to keep the arrays
   (they let near-crypto pass its `Box<[u8; N]>` contents by reference).
3. **Errors.** `sign_*` returns `Option` with two failure causes (|ctx| > 255, κ budget) folded into `None`; Verify returns `bool`.
   A typed error would be a breaking change later, so decide before 1.0.
4. **`*_internal_*` functions.** They expose M′ (Algorithms 7/8) and are not part of FIPS 204's external interface; they are
   `pub` for the Lean theorems and tests. Options: keep, or move behind a feature.
5. **Prepared-key types.** `VerifyingKeyNN` is `Clone` with a private field and size in the tens of KB (meant to be boxed);
   `SigningKeyNN` is deliberately not `Clone`. Whether these are public API or an implementation detail of a cache is open.
6. **Feature semantics.** `avx2` is a deprecated no-op (AVX2 code comes from `-C target-feature=+avx2`, section 4); `zeroize` changes `Drop` behavior, runs
   KeyGen and `pk_from_sk_NN` through `_into` variants (proved equal to the functions they replace, `docs/assurance.md` §1.9) and
   clears the stack after each secret-handling `api` call; Cargo unifies features across a dependency graph, so enabling `internals`
   anywhere in the graph exposes panicking internals (E-1 in `docs/assurance.md` §6), and enabling `zeroize` anywhere gives every
   user of the crate in that graph the larger stack peaks of the clearing.
7. **Behavior contracts.** Verify returns `false` for malformed hint encodings and `ctx.len() > 255` (it equals the verdict of the Lean
   transcription of FIPS 204's Verify on every input on which either returns, `docs/assurance.md` §1.1); the possible non-termination of ExpandA/SampleInBall on adversarial input (probability
   negligible but not zero) is documented in `Divergence.lean`, not by a timeout. Sign can return `None`.
8. **MSRV.** 1.86 today; the policy for raising it is not written down.

## 6. Verify time, and the prepared verifying-key cache: the options and their numbers

**One-shot verify.** Measured on 2026-11-09 with nearcore's `[profile.release]` settings (the `nearcore` profile of `bench/Cargo.toml`) and its x86_64 target features, on rustc 1.99.1, median over 4 passes of
7 rounds, one pinned core of an AMD EPYC 9B14 (Zen 4) virtual machine that was not idle (load average about 3), interleaved binaries (`bench/ab.sh`; the setup, the aarch64 numbers and the other implementations are in
`docs/assurance-history.md` §5 and `bench/results/2026-11-09-p12.md`). Verify always runs the 4-way code now, so the rows are build flags, not a feature.
"Scalar" is the proved scalar verify, which `api` no longer calls (it is the reference the 4-way code is proved equal to) and is listed for comparison only.

| Verify, µs, rustc 1.99.1 | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|---|---|---|---|
| this crate under nearcore's flags (no AVX2) | 38.6 | 57.9 | 96.2 |
| this crate under nearcore's flags plus `-C target-feature=+avx,+avx2` | 26.1 | 38.4 | 60.7 |
| the scalar functions under nearcore's flags (for comparison only) | 52.5 | 88.4 | 152.6 |
| aws-lc-rs 1.18.2 (the backend nearcore ships; earlier run, same machine) | 22.5 | 36.4 | 56.6 |
| mldsa-native 2.0.0, AVX2 (earlier run, same machine) | 21.0 | 34.3 | 53.3 |

**Under nearcore's current flags this crate's verify runs at 38.6 / 57.9 / 96.2 µs** (for ML-DSA-65: 57.9 µs, 1.6 times aws-lc-rs on this machine); the figures in the second row need AVX2 target
features, which nearcore's flags do not have (1.06 times aws-lc-rs for ML-DSA-65). These were measured on one machine, not on the hardware behind nearcore's ≈ 80 µs aws-lc figure (§2), so they say
which backend is faster on this machine, not what the gas calibration should be. aws-lc-rs verifies faster than this crate in every row. The 4-way code is the same proved source in every row; the
target features only decide the vector width (`docs/assurance.md` §1.5). Earlier rounds measured a run-time dispatch to an AVX2 wrapper (26.1 / 38.7 / 61.1 µs on rustc 1.95.0 with the
`avx2` feature); the AVX2 target-feature build runs the same code at the same speed (26.1 / 38.4 / 60.7 µs), and without AVX2 target features the dispatch ran the scalar functions, so a validator
without AVX2 is now 26 to 37 % faster than the old fallback. On rustc 1.95.0, nearcore's pinned toolchain, this round did not re-measure; the 1.95.0 behavior of earlier rounds was within 1 % of 1.99.1 on the AVX2 rows.

**The cost does not depend on where the caller's stack is** in a build with AVX2 target features. Before the stack-frame work of earlier rounds, a call took up to 7, 13 and 24 µs longer than the median
(ML-DSA-44, 65, 87) at about one stack offset in seven, because LLVM spilled the 4-way Keccak's 256-bit vectors to 16-byte aligned slots and a slot that straddled a 4 KiB page made each access a page
split (`bench/results/2026-11-07-p6.md`). `PreparedVk` and the scratch that `verify_core` computes in are `#[repr(align(32))]`, which gives the functions that own them a 32-byte aligned frame (no code
exists only for that, and nothing in the proofs depends on the attribute), and `bench/stackscan.sh` scans 257 stack offsets (`docs/assurance-history.md` §5, Benchmarks). Not measured: the stack of a real nearcore thread.

**Prepared key.** `verifying_key_NN(pk)` computes Â = ExpandA(ρ), NTT(t1·2^d) and tr once; `verify_prepared_NN` returns exactly what
`verify_NN` returns for that key (proved: `verify_prepared_NN_eq`, `docs/assurance.md` §1.4). Same runs:

| rustc 1.99.1, µs | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|---|---|---|---|
| `verifying_key_NN`, nearcore's flags / plus AVX2 | 27.4 / 17.9 | 45.0 / 27.6 | 79.5 / 47.0 |
| `verify_prepared_NN`, nearcore's flags / plus AVX2 | 12.4 / 9.5 | 14.6 / 10.9 | 20.1 / 15.4 |

The table is the 2026-11-09 run. Since then (`bench/results/2026-12-03-montgomery-fuse/`) verify reduces each coefficient of the matrix-vector row with one Montgomery
reduction instead of two, and the NTT⁻¹ that follows takes the factor 2³² into its final constant. Against the tree before the change, on the same machine type with nearcore's flags,
`verify_prepared_NN` went from 12.3 / 14.9 / 20.2 to 12.0 / 14.4 / 19.8 µs. That is 2 to 3 %: the earlier studies' rule (beyond spread and control at every stack offset) resolves it
for ML-DSA-65 and 87 in the one run on a less loaded machine, and the median over three runs is −2.2 / −2.9 / −2.3 %. With AVX2 (9.5 / 11.1 / 14.9 to 9.4 / 10.9 / 14.6 µs,
about −1.7 %) the aws-lc-rs control moved almost as much, so the change is not resolved there. One-shot verify changed by about 1 % or less, which most cells do not resolve.

`verify_prepared_NN` runs no ExpandA, so it has no 4-way body: it is the proved scalar function, compiled with the build's target features. A prepared-key verify is faster than aws-lc-rs's
uncached verify (36.4 µs) in both columns, which matters only if nearcore holds prepared keys: the aws-lc-rs figure is
`UnparsedPublicKey::new(..).verify(..)` on every call, as nearcore calls it.
Building the key and verifying costs a little more than one one-shot verify (ML-DSA-65 with AVX2 target features: 27.6 + 10.9 = 38.5 µs against
38.4 µs), so a prepared key pays off from the second verify with the same key. `verifying_key_NN` needs 50 / 74 / 111 KB of stack below the caller's frame, plus the returned key
(`docs/assurance.md` §5).

Where a cache could apply in nearcore: any place the same public key verifies many signatures. Approval verification
runs one message over many validators' keys each block (`approval_verification.rs:33`, `:71`), but those keys are ed25519 today;
transactions from one ML-DSA account reuse its access key, but nearcore has the full 1952-byte key only on the wire, and the
trie holds only the 32-byte handle, which can serve as the cache key (`signature.rs:164–172`, hashing cost of one SHA3-256 over
the key). The cost side: a key object is 36,928 bytes (65) or 65,600 (87), so a cache must be bounded: an attacker
presenting many distinct keys makes each verification build a key (about the cost of one one-shot verify plus the memory churn),
never cheaper than not caching. Options: (a) no cache, one-shot `verify_65` only; (b) a bounded LRU keyed by the key handle;
(c) a per-epoch table for validator keys if those ever become ML-DSA. The hit rate on real traffic is unmeasured.

## 7. Things to check before any decision

- The differential of this crate against `aws-lc-rs` ML-DSA-65 Verify on valid, mutated and random inputs exists
  (`tests/awslc_diff.rs`, `docs/assurance.md` §4); rerun it against whichever aws-lc-rs version a deployment pins, since the
  verdict is consensus-critical.
- Re-measure verify time and the two gas parameters on one machine for both backends, including the worst-case signature
  shape nearcore's own benches probe (`core/crypto/benches/ml_dsa_worst_case.rs`); our numbers (section 6) used the benchmark
  inputs (256 messages of 64 bytes), not worst-case shapes.
- Whether to build with AVX2 target features (`-C target-feature=+avx,+avx2`): it is the difference between 57.9 and 38.4 µs for ML-DSA-65 one-shot verify (and 385 and 306 µs for sign), and the binary then requires AVX2 on
  every machine that runs it. Nothing is detected at run time any more. nearcore's flags already give the VEX and BMI gains, so this is the only flag decision with a measured effect; `x86-64-v2` is slower than nearcore's flags and should not be used.
- Frames above the call on the real threads (section 3), and whether any signature check runs on a reduced stack.
- If nearcore keeps aws-lc for 65 and wants 44 or 87: aws-lc-rs 1.18.2 supports all three sets, so adding sets does not
  require this crate. (A source comment in aws-lc-rs, `src/pqdsa/signature.rs:125–126`, reads "# FIPS" / "Approved for all
  supported algorithms: ML-DSA-44, ML-DSA-65, ML-DSA-87." That is aws-lc-rs's own statement; this repository does not
  assess or endorse it.) The case for this crate is the Lean evidence in `docs/assurance.md`, its portability (`no_std`, wasm32, no C toolchain) and the
  prepared-key API.
