# Build flags and the fixed harness, 2026-12-05

The raw results behind [BENCHMARKS.md](../../../BENCHMARKS.md) and the README's
[Speed and build flags](../../../README.md#speed-and-build-flags). The harness is [`bench/xlib`](../../xlib/README.md).
ml-dsa-lean is main at bbbaa10, whose `src/` is identical to tag v0.3.0 (41a4e35), used as a path dependency. The
library versions are those of the December 4 run.

## Why this run exists

The December 4 run ([`../2026-12-04-cross-library/`](../2026-12-04-cross-library/README.md)) built every library's
cells in every timing process, even with `--only ours`. That setup built an aws-lc-rs key pair, which runs AWS-LC's
AVX2 assembly, and that assembly returns without `vzeroupper`. The upper halves of the ymm registers stayed marked in
use (XINUSE `0xa6` instead of `0xa2`), and from then on every legacy-SSE instruction took a false dependency on Zen 4.
So the `release` build (no target features, all legacy SSE) was timed about 1.4 times slower than it runs in a clean
thread: our ML-DSA-65 sign 791 µs instead of 556. `research/` has the investigation that found it.

The fix, in [`bench/xlib`](../../xlib/README.md#process-state-why-one-process-per-implementation):

- with `--exclusive`, each process builds only the cells of the implementation it times;
- aws-lc-rs's cached key pair is built on that cell's first (warm-up) call, not up front;
- every ROW records XINUSE at the start and end of the cell (`xinuse_start`, `xinuse_end`), and `xtable.py check`
  fails a non-VEX build's pass in which a cell started dirty when no earlier cell of the same implementation had
  dirtied it. Output from before the guard has no such record, and `check` rejects it: the December 4 files fail with
  "no upper-state record".

## `guard/`: the guard catches the old setup and passes the fixed one

One short pass, ML-DSA-65 only, 3 rounds of 0.05 s, one process per implementation, `release` and `nearcore`, with the
fixed harness and with `--eager-setup` (a diagnostic switch of the harness that restores the old setup: every
library's cells and the aws-lc-rs key pair built up front):

    T="--sets 65 --rounds 3 --round-secs 0.05 --warm-secs 0.05 --lat 0"
    TIME_ARGS="$T" bash xb.sh run guard/fixed-release 1 release
    TIME_ARGS="$T --eager-setup" bash xb.sh run guard/eager-release 1 release
    # and the same for nearcore
    python3 -I xtable.py check guard/eager-release release

| run | `check` | XINUSE in our process | ours, ML-DSA-65 keygen / sign (rnd = 0) / verify, µs |
|---|---|---|---|
| `fixed-release` | OK; only aws-lc-rs's own cells left the state dirty | `0xa2` start and end | 121.7 / 556.9 / 71.7 |
| `eager-release` | fails: all 11 timing processes "started with the upper state dirty (0xa6, first cell)" | `0xa6` | 165.8 / 789.6 / 115.2 |
| `fixed-nearcore`, `eager-nearcore` | OK (a VEX build; the state stays `0xa2` in both) | `0xa2` | |

These are short passes with no acceptance rule; they show the guard, not publishable numbers.

## `linux/`: the published x86_64 numbers

- **Machine.** AMD EPYC 9B14 (Zen 4), a cloud VM shared with other jobs. Ubuntu 24.04.5, Linux 7.0, rustc 1.99.1,
  gcc 13.3.0.
- **Build.** `xb.sh build OUT` builds `release`, `nearcore` and `nearcore-avx2` (`cksum.txt`, `rustc.txt`).
- **Timing.** `xb.sh run OUT 7`, with the default timing options. The three variants ran at the same time, each on its
  own physical core. Each pass ran the interop gate in its own process, then each implementation in its own fresh
  process, in an order shuffled per pass. Files: `out-VARIANT-PASS.tsv`.
- **Check.** `python3 -I bench/xlib/xtable.py check linux release nearcore nearcore-avx2` prints `XTABLE CHECK OK`:
  every pass is complete, and no non-VEX process started a cell with the upper state dirty. In `release`, the only
  implementation whose own cells left the state dirty is aws-lc-rs, and each implementation runs in its own process,
  so that reaches no other library.
- **Control.** `control linux VARIANT` reports the aws-lc-rs control's worst spread: release 0.79%, nearcore 2.76% (one
  cell, ML-DSA-44 verify; the others are at most 0.44%), nearcore-avx2 1.55%. Of 1218 cell-passes per variant, the round
  and contention filters dropped 29, 43 and 32.
- **Stack.** `stack-VARIANT.tsv`, from this build; `xtable.py stack linux nearcore` gives the same table as December 4.
- **Size.** Not rerun: binary size does not depend on the harness, and the library code is unchanged, so BENCHMARKS.md
  keeps the December 4 `size-*.tsv`.

What changed against December 4 is listed in BENCHMARKS.md ("What changed on December 5"). In short: in `release`, ours
is 24% to 42% faster on every cell, fips204 5% to 19%, RustCrypto and libcrux portable up to 3.3% on signing, and the
rest within 3.2% except libcrux's AVX2 ML-DSA-87 keygen (+10.5%). The VEX variants are within 3% except three cells.

## `research/`: what each target feature is worth

The investigation behind the README's build-flag guidance ([research/README.md](research/README.md)): the
dirty-state diagnosis; a run of our crate under thirteen builds (no flags; `+sse4.1`, `+sse4.2`, `+avx`, `+fma`, `+avx2`
and `+avx2,+fma`; `x86-64-v2` and `x86-64-v3`; nearcore's flags with cargo's release profile; nearcore's profile with no
flags, with its flags, and with its flags plus AVX2); codegen and microbenchmark evidence; and what BINSEC's
constant-time cells cover. Its r2 numbers were measured with a `vzeroupper` at every clock read, which keeps the state
clean. For our ML-DSA-65 keygen, sign and verify they agree with `linux/` within 0.6% in the three variants both have,
except keygen under nearcore's flags (117.8 µs there, 120.9 µs here).

## macOS: pending

As in the December 4 run, aarch64 timing is not published.
