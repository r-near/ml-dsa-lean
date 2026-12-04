# One Montgomery reduction per coefficient in verify's matrix-vector row, b35509a against the change, 2026-12-03

## The change

`verify_core` computes each row of Â ∘ NTT(z) − NTT(c) ∘ NTT(t1 · 2^d) with `verify_arith::mac_row_pub` and then runs
`ntt_inverse_pub` on it. At b35509a the row already summed the L + 1 products of each coefficient in 64 bits before
reducing (one reduction per sum, not per product), but it reduced twice: `mont_reduce(s)` leaves s · 2⁻³², and a second
`mont_reduce(p · (2⁶⁴ mod q))` cancelled the 2⁻³², as `field::mul_mont` does. The change drops the second reduction:

- `mac_row_mont_pub` returns `small_reduce(mont_reduce(s))`, canonical and congruent to the row times 2⁻³². The bound is
  unchanged: s < (L + 1) · q², below 2³² · q (the input range of `mont_reduce`) for L ≤ 511, so for every parameter set
  (L ≤ 7, s < 8 · q² < 2⁵⁰). The proofs assume L ≤ 255, as before.
- `ntt_inverse_mont_pub` is the same eight lazy layers, but its final scaling multiplies by `F_MONT` = 256⁻¹ · 2³² mod q
  = 2²⁴ mod q = 16382 (Shoup companion 8395782) instead of 256⁻¹ = 8347681. Its result is NTT⁻¹ of 2³² times its input,
  so the pair gives exactly NTT⁻¹ of the row: the same bits as before (`tests/verify_arith.rs` asserts that, including
  all-(q − 1) inputs with L = 7; the end-to-end differential steps `diff-awslc` and `fuzz-verify_diff` of `scripts/ci.sh`
  pass).

The review that proposed this gave the final constant as 41978. That is 2⁵⁶ mod q, the constant of the reference
implementation's Montgomery-form multiply. With the Shoup multiply used here the constant must be 2²⁴ mod q = 16382.

The change saves 256 · K 64-bit multiplies and 256 · K Montgomery reductions per verify. It is the same for `verify_NN`
(the 4-way one-shot verify, the only one `api` runs) and `verify_prepared_NN`: both call `verify_core`. No function that
Sign or KeyGen use changed (`ct-compare.txt`: the checkct driver's machine code is identical, function by function, on
riscv32imac, thumbv7em and x86_64).

## Method

That of `../2026-12-03-zeroize-fix/README.md`, section 2, restricted to the verify cells. `mfab.sh` is a trimmed copy of
its `zab.sh`: `bench/`'s `bench` binary in the `nearcore` profile (opt-level 3, fat LTO, one codegen unit, abort on
panic) with overflow checks on. There are no `zeroize` builds and no zbench. Variants:

- `def`: x86_64 with no `RUSTFLAGS` (the x86-64 baseline, SSE2).
- `nc`: nearcore's x86_64 `RUSTFLAGS` (`docs/nearcore-integration.md`), no AVX2.
- `avx2`: `nc` plus `-Ctarget-feature=+avx,+avx2`.
- `mac`: macOS aarch64, no `RUSTFLAGS`.

Cells: `ours verify` (one-shot `verify_NN`, the 4-way path), `ours+prepared-vk verify` (`verify_prepared_NN`),
`ours+verifying-key` (`verifying_key_NN`, code this change does not touch), aws-lc-rs 1.18.2 keygen and verify (the
control). All three sets, 64-byte messages, 0.12 s rounds.

The old tree is b35509a's: on macOS a `git archive` of the worktree's HEAD, whose tree equals b35509a's; on Linux a copy of
the synced worktree taken before the first edit. Both had the same `src/` digest. The new tree is the worktree with the
change, copied before the builds.

- **x86_64 Linux**: AMD EPYC 9B14, rustc 1.99.1. Each binary pinned with `taskset` to a physical core whose sibling
  was idle at the start, under `env -i PAD=... setarch -R` (fixed stack offset, ASLR off). Paddings 0, 672 and 2752
  bytes, one per core, all at once. Run 1: 6 binaries, 7 passes, load average 12.5 to 54.9 (the machine was shared with
  other jobs). Run 2: the same, at load 27 to 41. Run 3: the nc and avx2 binaries only, 7 passes, load 16 to 25.
  0 steal jiffies in every run.
- **aarch64 macOS**: Apple M5 Pro, rustc 1.98.0, no pinning, ASLR on. Run 1: 12 passes, load 3.1 to 7.8. Run 2: 20
  passes, load 2.4 to 13.6. Run 3: 16 passes with 9 rounds each, load 2.4 to 8.7. The machine was shared with other jobs.

Statistic: `zab_table.py`, unchanged from the earlier study. A pass is dropped for a cell when its own rounds differ by
more than 3%. A change is real only if, at every padding, |change| > spread and |change| > control, with at least 3
paired passes, all of one sign, and the same sign at every padding.

Both machines were busy, and on Linux some passes were slowed as a whole, by 20 to 50%: a pass whose rounds agree with
each other passes the 3% filter, but it widens the spread of its padding to 20 to 70%. So almost no cell gets the
all-paddings verdict. `paired.py` is a second view of the same data. It pools every pass where both binaries were clean,
over all paddings and runs, and gives per cell the number of pairs, how many of them B won, the median ratio and the 10th
to 90th percentile. It does not change any verdict.

## Results

**Strict verdict** (`zab_table.py`, all paddings of one run; the rule of the earlier study):

- x86_64, runs 1 and 2 (load 12 to 55): no cell resolves. Whole disturbed passes widen the spread past the change at
  some padding in every cell.
- x86_64, run 3 (nc and avx2 only, load 16 to 25): **`verify_prepared` faster** for nc 65 (−2.5 to −3.3%), nc 87 (−2.1
  to −2.6%) and avx2 87 (−1.5 to −1.9%; its aws-lc-rs control moved by 1.3 to 1.7%, so this one only just clears the
  rule). Every other cell: no resolved change.
- macOS: **`verify_prepared` faster** for 44 and 65 in run 1, 87 in run 2, and 44, 65 and 87 in run 3 (the
  quietest). One-shot verify 65 is faster in runs 1 and 3.
- **No cell is slower** in any run, at any padding.

Per padding, single runs resolve more often. "Strict" in the tables below counts the paddings × runs where
`zab_table.py` says "faster": 9 for nc and avx2, 6 for def, 3 on macOS (one per run).

**Pooled view** (`paired.py`, written for this study and not part of the earlier method): the median of B / A − 1 over
every pass where both binaries were clean, at all paddings and runs, with how many paired passes the new tree won and
the 10th to 90th percentile. µs is the new tree at padding 0 of run 1 (Linux) or run 3 (macOS). Full tables:
`summary-linux.md`, `summary-macos.md`, `summary-paired.md`.

**`verify_prepared_NN`**

| variant | set | old → new µs | pooled change (won / pairs; p10 .. p90) | strict |
|---|---|---|---|---|
| nc | 44 | 12.28 → 11.98 | −2.2% (41/42; −2.8 .. −1.8) | 5 of 9 |
| nc | 65 | 14.87 → 14.44 | −2.9% (42/42; −3.7 .. −2.3) | 5 of 9 |
| nc | 87 | 20.20 → 19.75 | −2.3% (43/46; −2.8 .. −1.6) | 6 of 9 |
| avx2 | 44 | 9.52 → 9.38 | −1.6% (40/41; −2.7 .. −1.2) | 2 of 9 |
| avx2 | 65 | 11.05 → 10.85 | −1.8% (33/36; −2.4 .. −0.3) | 1 of 9 |
| avx2 | 87 | 14.85 → 14.58 | −1.8% (34/36; −2.2 .. −0.8) | 5 of 9 |
| def | 44 | 25.80 → 25.32 | −1.8% (28/30; −14.9 .. −1.6) | 1 of 6 |
| def | 65 | 33.63 → 32.83 | −2.4% (31/32; −14.9 .. −1.9) | 0 of 6 |
| def | 87 | 45.55 → 44.49 | −2.3% (31/32; −4.2 .. −2.1) | 0 of 6 |
| mac | 44 | 6.55 → 6.36 | −2.9% (15/15; −3.2 .. −2.4) | 2 of 3 |
| mac | 65 | 7.88 → 7.58 | −3.7% (15/15; −4.7 .. −3.1) | 2 of 3 |
| mac | 87 | 10.66 → 10.29 | −3.2% (12/12; −4.5 .. −2.0) | 2 of 3 |

**`verify_NN` (one-shot, 4-way)**

| variant | 44 | 65 | 87 |
|---|---|---|---|
| nc | 38.96 → 38.58 µs, −0.8% (42/44), strict 4 of 9 | 58.16 → 57.81, −0.8% (37/38), 2 of 9 | 95.50 → 95.31, −0.5% (41/46), 1 of 9 |
| avx2 | 25.6 → 25.5, −0.6% (40/41), 0 of 9 | 38.3 → 38.0, −0.6% (30/35), 0 of 9 | 60.5 → 60.1, −0.5% (40/46), 0 of 9 |
| def | 76.7 → 76.3, −0.6% (25/26), 0 of 6 | 115.7 → 114.8, −0.8% (30/32), 0 of 6 | 188.9 → 188.0, −0.5% (27/30), 0 of 6 |
| mac | 16.25 → 16.08, −1.1% (11/11), 0 of 3 | 24.37 → 24.05, −1.3% (12/12), 2 of 3 | 39.16 → 38.81, −1.0% (12/14), 0 of 3 |

**Controls** (pooled medians). aws-lc-rs keygen and verify are the same code in both binaries. They moved by −0.5 to
+0.1% on nc and −0.3 to +0.2% on macOS. On def they moved by +0.9 to +1.6% and on avx2 by −0.9 to −1.5%, which is
link layout alone. `verifying_key_NN` is this crate's code that the change does not touch; it moved by −0.1 to +0.1%
in every variant.

## Reading

- **`verify_prepared_NN` under nearcore's flags: 2 to 3% faster.** The pooled change is −2.2 / −2.9 / −2.3%
  (ML-DSA-44 / 65 / 87). The new tree won almost every paired pass, against an aws-lc-rs control of at most 0.5%. The
  strict rule resolves 65 and 87 in the one run on a less loaded box, and 5 to 6 of 9 single paddings.
- **macOS: about 3 to 4% faster.** −2.9 / −3.7 / −3.2%; run 3 resolves all three sets.
- **AVX2 and no flags: not resolved.** With AVX2 the pooled change is −1.6 to −1.8%, but the aws-lc-rs control moved
  by up to 1.5% in the same direction. Only 87 clears the strict rule, and only just. The in-crate control
  (`verifying_key`, within ±0.1%) suggests the change is real, but the method does not separate it from layout. With
  no flags (def) the pooled change is −1.8 to −2.4%, against a control of +0.9 to +1.6% in the other direction, and only
  one single padding resolves.
- **The review estimated 3 to 7%**, from timing the MAC + NTT⁻¹ kernel alone. The measured whole-call effect is
  smaller on x86_64.
- **One-shot `verify_NN`: under 1.5%, mostly not resolved.** −0.5 to −1.3%: the same absolute saving (0.2 to 0.9 µs),
  but against the cost of ExpandA. It resolves only at a few single paddings (nc 44, 65 and 87; macOS 65). Call it
  "about 1%, not resolved in most cells", not a measured speedup.
- Every timing used rustc 1.99.1 (x86_64) or 1.98.0 (macOS). nearcore's pinned 1.95.0 was not measured.
- The x86_64 machine was busy and shared (load 12 to 55). A quiet machine should narrow the spreads; nothing here
  suggests it would change the sign.

## Files

- `mfab.sh`: build and interleaved run. `zab_table.py`: an unchanged copy from `../2026-12-03-zeroize-fix/`.
  `paired.py`: the pooled view.
- `linux/`, `macos/`: every per-pass TSV and the run logs. TAGs: `pad*` is Linux run 1, `r2pad*` Linux run 2, `r3pad*`
  Linux run 3 (nc and avx2 only), `mac`, `mac2` and `mac3` the macOS runs.
- `summary-linux.md`, `summary-macos.md`, `summary-paired.md`: the tables, regenerated by
  `python3 zab_table.py DIR TAG PAIR...` and `python3 paired.py DIR TAGS PAIR...`.
- `ct-compare.txt`: `checkct/compare-code.sh` of the checkct driver, b35509a against the change.
