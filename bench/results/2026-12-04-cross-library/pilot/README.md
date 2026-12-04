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

So the profile settings change little. What matters is a target feature, and of nearcore's list, `+fma` alone recovers
most of it. In LLVM, `+fma` turns on AVX too, so this is very likely the VEX-encoded SSE code.

These are single runs and were not repeated. One row did not repeat within its own run: with nearcore's RUSTFLAGS on the
release profile, signing with fresh rnd took 417 µs while signing with rnd = 0 took 621 µs, in the same binary. That
points to a layout or alignment effect in that build, which was not traced. The binaries were not kept in the repository.

## aarch64 macOS (`macos/`)

- **Machine.** Apple M5 Pro, macOS 27.0.1, rustc 1.98.0.
- **Gate.** Both variants built, and the gate passed: 1272 checks per set, without mldsa-native AVX2.
- **Stack.** `stack-*.tsv` was measured; it does not depend on load.
- **Timing.** The two timing passes ran at load average 20 to 130, from other jobs on the machine. Most cells fail the 3%
  pass filter, and the unfiltered spreads exceed 100%, so the timing files are kept only as a record that the harness
  runs. `run.log` has the load before every pass. Tables can be made with `XT_NOFILTER=1`, but they mean nothing.
