# Cross-library pilot, 2026-12-04

This is the first run of `bench/xlib` (BENCHMARKS.md), on tree b3a6444 plus the new `bench/xlib/`. It is a pilot: three
timing passes on x86_64 with shortened rounds, and a macOS run on a heavily loaded machine. It exists to prove the
harness, not to give final numbers.

## x86_64 Linux (`linux/`)

- **Machine.** AMD EPYC 9B14, Ubuntu 24.04.5, Linux 7.0, rustc 1.99.1. The box was shared with other jobs (load average
  6.6 to 7.1 during the run, no steal).
- **Build and gate.** `xb.sh build`, then `xbench-release interop`. The gate passed: 1432 checks per set.
- **Timing.** `TIME_ARGS="--rounds 5 --round-secs 0.1 --warm-secs 0.2 --lat 1" xb.sh run OUT 3`. The three variants ran at
  once on cores 9, 10 and 11, one pass after another, each pass about 3.4 minutes.
  `python3 -I bench/xlib/xtable.py check linux release v3 nearcore` prints `XTABLE CHECK OK`.
- **Stack and size.** `xb.sh stack OUT` and `xb.sh size OUT nearcore` / `release`.
- **Files.**
  - `out-VARIANT-PASS.tsv`: the ROW lines, with the machine, build, versions and interop header.
  - `stack-VARIANT.tsv` and `size-VARIANT.tsv`.
  - `cksum.txt`: the three binaries.
  - `rustc.txt`.
- **Sanity check against the zeroize-fix run.** Our ML-DSA-65 cells and aws-lc-rs under nearcore's flags agree with
  `bench/results/2026-12-03-zeroize-fix` (`bench/` harness, same machine):

  | cell | this pilot (µs) | zeroize-fix (µs) |
  |---|---|---|
  | our keygen | 142.9 | 145.3 |
  | our sign, rnd = 0 | 414.7 | 413.3 |
  | our verify | 57.6 | 58.1 |
  | aws-lc-rs verify | 36.9 | 37.4 |
  | aws-lc-rs keygen | 42.5 | 41.8 |

### Diagnostic: why the default build is slow

In the `release` variant (cargo's release profile, no RUSTFLAGS) our ML-DSA-65 sign took 794 µs and verify 115 µs. Under
nearcore's profile and flags they took 415 and 58 µs. The README's flag table already shows the verify part. To find
out which setting matters, a set of single-run diagnostics timed only our cells (`xbench time --sets 65 --only zzz
--rounds 5`), pinned to core 12. Each row changes one thing against `release`:

| build | keygen µs | sign, rnd = 0, µs | verify µs |
|---|---|---|---|
| `release` | 169.5 | 795.3 | 115.3 |
| `release`, `codegen-units = 1` | 193.0 | 799.3 | 115.8 |
| `release`, `lto = "fat"` | 168.2 | 791.5 | 115.6 |
| `release`, `lto = "thin"` | 171.7 | 796.9 | 115.2 |
| `release`, `panic = "abort"` | 168.6 | 795.5 | 115.2 |
| `nearcore` profile, no RUSTFLAGS | 189.2 | 794.8 | 115.6 |
| `release`, `-Ctarget-feature=+sse4.1` | 163.9 | 722.5 | 104.2 |
| `release`, `-Ctarget-cpu=x86-64-v2` | 216.3 | 794.5 | 108.4 |
| `release`, `-Ctarget-feature=+bmi1,+bmi2` | 158.8 | 750.5 | 114.7 |
| `release`, `-Ctarget-feature=+fma` | 145.4 | 458.6 | 57.8 |
| `release`, nearcore's RUSTFLAGS | 205.1 | 621.1 | 57.4 |

In these runs the profile settings changed little, and of nearcore's list `+fma` alone (which turns on AVX in LLVM)
recovered most of the gap. That is an observation, not an explanation: these are single runs, not repeated, and why
`+fma` helps was not traced. One row was not even consistent with itself: with nearcore's RUSTFLAGS on the release
profile, signing with fresh rnd took 417 µs while signing with rnd = 0 took 621 µs, in the same binary. The binaries
were not kept in the repository.

### Diagnostic: run-to-run and order effects in the `release` binary

In the pilot's `release` timing, some cells were stable within each pass but differed between passes: fips204 had a
17.7% spread, our `sign_prepared` with rnd = 0 read 684, 501 and 682 µs, and our `verify_prepared` 21.5, 21.5 and
33.2 µs. To see whether that follows the cell order, the same `xbench-release` binary was run four times on core 12,
`time --sets 65` with the cells shuffled by seed 1, 1 and 2, then with `--only zzz` (ours only). Every run starts with
the interop gate. The output is `linux/order-diag-release.txt` (ns per call there, µs here):

| cell | seed 1 | seed 1 again | seed 2 | ours only |
|---|---|---|---|---|
| our keygen | 169.3 | 169.4 | 169.1 | 169.2 |
| our sign, rnd = 0 | 794.9 | 796.0 | 796.5 | 794.7 |
| our verify | 115.2 | 115.3 | 115.2 | 115.3 |
| our `sign_prepared`, rnd = 0 | 743.0 | 683.3 | 496.4 | |
| our `sign_prepared`, given rnd | 477.4 | 475.3 | 479.8 | |
| build our verifying key | 82.5 | 82.5 | 50.3 | |
| build our signing key | 118.2 | 116.2 | 98.2 | |
| fips204 sign, rnd = 0 | 783.7 | 784.9 | 665.3 | |

In these four runs our one-shot keygen, sign with rnd = 0 and verify repeated within 0.3%, with or without other
libraries' cells around them. Some other cells moved by up to 1.5×, with the order and even between two runs with the
same order. Our own cells are not immune: in the later check run (below), pass 2 of the `release` binary had our
ML-DSA-65 keygen at 259 µs instead of 169 µs and our sign with a given rnd at 992 instead of 770 µs, each with close
rounds, while the box load average was 7 to 14. `sign_prepared` with rnd = 0 should cost about the same as with a given
rnd, since both run a similar number of attempts, so 496 µs is the expected value and 743 µs is an anomaly. The cause
was not traced. Candidates: CPU state left by the AVX2 code the gate runs first (in every run), and code or data
alignment. Neither was tested. (The pilot passes ran under `setarch -R`, the diagnostic without it, and both showed the
effect.) The nearcore and `x86-64-v3` pilot tables showed no spread like this, but they were not put through this
diagnostic.

### Check run after the RustCrypto keygen fix (`linux-rcfix/`)

After the pilot, two harness changes for RustCrypto: `ml-dsa` is built with its default `alloc` feature (the pilot build
already had `module-lattice/alloc` through feature unification with crosscheck's `ml-dsa`, so its key objects were boxed
there too), and keygen takes the public key that `SigningKey::from_seed` already built, where the pilot computed it a
second time from the expanded key. The check run rebuilt all three variants and timed ours and RustCrypto only
(`TIME_ARGS="--rounds 5 --round-secs 0.1 --warm-secs 0.2 --lat 1 --only rustcrypto" xb.sh run OUT 3`, box load average
7 to 14). It also re-measured the stack (`stack-*.tsv`) and the binary size (`size-*.tsv`, after the same fix in
`src/bin/size-rustcrypto.rs`: RustCrypto 95 KB with nearcore's profile, 106 KB with cargo's release profile, against 97
and 107 in the pilot). RustCrypto's keygen is about 20% faster than in the pilot
(ML-DSA-65 under nearcore's flags: 342 against 411 µs), its keygen stack is slightly larger (ML-DSA-87: 163 against
145 KB), and its sign and verify did not change. BENCHMARKS.md takes RustCrypto's keygen time and stack, and its size, from this
run, marked ‡.

## aarch64 macOS (`macos/`)

- **Machine.** Apple M5 Pro, macOS 27.0.1, rustc 1.98.0.
- **Gate.** Both variants built, and the gate passed: 1272 checks per set, without mldsa-native AVX2.
- **Stack.** `stack-*.tsv` was measured; it does not depend on load.
- **Timing.** The two timing passes ran at load average 20 to 130, from other jobs on the machine. Most cells fail the 3%
  pass filter, and the unfiltered spreads exceed 100%, so the timing files are kept only as a record that the harness
  runs. `run.log` has the load before every pass. Tables can be made with `XT_NOFILTER=1`, but they mean nothing.
