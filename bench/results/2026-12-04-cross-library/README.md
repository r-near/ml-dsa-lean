# Cross-library ML-DSA benchmark, 2026-12-04

The raw results behind the first version of [BENCHMARKS.md](../../../BENCHMARKS.md). The harness is
[`bench/xlib`](../../xlib/README.md). ml-dsa-lean is main at 41a4e35, which is tag v0.3.0, used as a path dependency.

**Superseded by [`../2026-12-05-build-flags/`](../2026-12-05-build-flags/README.md).** Every timing process here built
every library's cells, including an aws-lc-rs key pair, whose AVX2 assembly left the upper ymm state dirty before any
cell ran. The `release` rows were therefore timed in the slow legacy-SSE state (ours about 1.4 times slower than in a
clean thread); the VEX variants were not affected. The current `xtable.py check` rejects these files, because they have
no upper-state record ("output from before the guard"); the `XTABLE CHECK OK` below is from the harness of that day.

## `linux/`: the x86_64 numbers published on December 4

- **Machine.** AMD EPYC 9B14 (Zen 4), a cloud VM shared with other jobs. Ubuntu 24.04.5, Linux 7.0, rustc 1.99.1, gcc 13.3.0.
- **Build.** `xb.sh build OUT` builds `release`, `nearcore` and `nearcore-avx2` (`cksum.txt`, `rustc.txt`).
- **Timing.** `xb.sh run OUT 7`. The three variants ran at the same time, each on its own physical core. Each pass ran the
  interop gate in its own process, then each implementation in its own fresh process, in an order shuffled per pass.
  - Files: `out-VARIANT-PASS.tsv`. Each holds the gate's header, with machine, build, versions and the interop result,
    then the ROW lines of every implementation's process.
  - `python3 -I bench/xlib/xtable.py check linux release nearcore nearcore-avx2` prints `XTABLE CHECK OK`: every pass is
    complete (one finished process per implementation, the same cells as the other passes). These files predate the
    `# PASS DONE` marker that `xb.sh` now appends, so `check` relies on the per-process and cross-pass checks here.
  - `control linux VARIANT` reports the aws-lc-rs control's worst spread: release 3.66% (one cell, ML-DSA-44 verify; the
    others are at most 1.15%), nearcore 1.02%, nearcore-avx2 1.67%. Of 1218 cell-passes per variant, the round and
    contention filters dropped 157, 169 and 146.
- **Stack and size.** `stack-VARIANT.tsv` and `size-{nearcore,release}.tsv` come from the build of the first full run
  (the in-process run below), which has the same library code (`cksum-stack-size.txt`, `rustc-stack-size.txt`). Stack
  painting and binary size do not depend on the process protocol.

## `linux-inprocess/`: the first full run, superseded

The same build and 7 passes, but with every implementation timed in one process after the gate. It is kept as evidence
for the process-state effect described in [bench/xlib/README.md](../../xlib/README.md#process-state-why-one-process-per-implementation).
In the baseline `release` build, our cells and fips204's switch between two speed states from pass to pass, depending on
which other libraries' AVX2 code ran before them in the shuffled order. For example, our ML-DSA-65 sign reads about 559 µs
in some passes and about 790 µs in others. VEX builds (`nearcore-avx2`) do not show it. Do not quote these numbers.

## `diag/`: the stability diagnostic

`bash diag.sh OUT release` on one idle core, with our cells, their prepared-key extras and fips204, ML-DSA-65 only
(`diag-release-*.tsv`; `summary-release.tsv` is the printed summary).

- The runs: fixed layout with the gate (`fixed`), with ASLR (`aslr`), without the gate (`nogate`), with the inputs' heap
  addresses shifted in 256-byte steps (`pad`), and with another xbench on the core's hyper-thread sibling (`sibload`).
- In the 24 runs where the contention monitor saw the sibling at most 5% busy, every cell's max/min is at most 1.022, and
  all but one are at most 1.020. That holds across fixed layout, ASLR, no gate and the heap pads, so layout and the gate
  are not the cause.
- With the sibling deliberately loaded (`sibload`), cells slow by 1.31× to 1.66×.
- Four runs had the sibling busy on their own, from other jobs on the machine: `nogate-2` to `nogate-4` at 32%, 41% and
  100%, and `pad-1280` at 96% (the last row of the summary). Those are the runs with the slow cells. That is why xtable
  now drops any cell-pass with the sibling more than 5% busy, or with steal time.

## macOS: pending

There is no `macos/` directory. A 5-pass run on an Apple M5 Pro passed the interop gate, but the machine had other work
running (load average 2 to 4.4). The aws-lc-rs control's spread reached 4.3% under nearcore's profile, and most portable
cells did not resolve, so its timing is not published.

## `pilot/`

The pilot run of the harness on an earlier tree, superseded ([pilot/README.md](pilot/README.md)).
