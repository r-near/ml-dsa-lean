# Zeroize fix of KeyGen and pk_from_sk: stack residue and timing, v0.2.1 against 7b5485d, 2026-12-03

Commit 1d104f4 wipes the KeyGen and `pk_from_sk` intermediates (Â ∘ NTT(s1), NTT⁻¹ of it, t = Â·s1 + s2, the packed
2¹² − t0) under the `zeroize` feature and wipes `sample_in_ball`'s sponge; 7b5485d is the tree measured here (its `src/` is
1d104f4's plus comments). This directory compares it with the v0.2.1 tag (e344674) in two ways: the stack-residue tests, and
timing with the harness of `bench/` (aws-lc-rs as the reference point).

Machines:

- **x86_64 Linux**: AMD EPYC 9B14 (30 cores, 60 threads), shared with other jobs (load average 9 to 33 during the runs;
  0 steal jiffies in every run). rustc 1.99.1 (58cf8f9c3 2026-10-13); nearcore's 1.95.0 where marked.
- **aarch64 macOS**: Apple M5 Pro (6 performance and 12 efficiency cores), shared with other jobs (load 1.8 to 7.5 in
  the timing run used below). rustc 1.98.0 (88d9e12ae 2026-08-18).

Both trees were clean `git worktree` checkouts (v0.2.1 detached at e344674, HEAD detached at 7b5485d), so in-flight edits
in the main checkout did not reach these numbers.

## 1. Stack residue (`tests/zeroize.rs`, 28 tests)

`zmeas.sh TREE 3 CONFIG...` runs `cargo test --features zeroize --test zeroize` three times per configuration. "v0.2.1" is
the v0.2.1 tree with 7b5485d's `tests/zeroize.rs` copied in (the new needles: t, Â ∘ NTT(s1), NTT⁻¹ of it, 2¹² − t0).
Every configuration gave the same per-test result in all three runs (no flaky test). Raw per-test lines: `zeroize/`.

| machine | build | v0.2.1 | 7b5485d |
|---|---|---|---|
| x86_64 Linux, 1.99.1 | dev, opt-level 0 (`test-zeroize`'s profile) | not run | 7 / 28 |
| | dev, `CARGO_PROFILE_DEV_OPT_LEVEL=1` | 22 / 28 | 28 / 28 |
| | `--release` | 22 / 28 | 28 / 28 |
| x86_64 Linux, 1.95.0 | nearcore's release profile and x86_64 flags: `nearcore_env` of `scripts/ci.sh` without `PANIC=abort`, which cargo ignores for tests | 22 / 28 | 28 / 28 |
| aarch64 macOS, 1.98.0 | dev, opt-level 0 | not run | 7 / 28 |
| | dev, opt-level 1 | 22 / 28 | 28 / 28 |
| | `--release` | 22 / 28 | 28 / 28 |

- The 6 failures of v0.2.1 are `stack_residue_keygen` and `stack_residue_pk_from_sk` for 44, 65 and 87, in every row.
- At opt-level 0 the same 21 scans fail on both machines: `keygen`, `pk_from_sk`, `sign`, `sign_prepared` and the three
  `attempt` scans, for each set. The 7 that pass are `signing_key` (3), `signing_key_drop_wipes` (3) and
  `shake_wipe_zeroes_the_sponge`. That is the set `test-zeroize` in `scripts/ci.sh` skips and keeps.

### The autopsy's blind-recovery repro

This is the autopsy's own `tests/neon_repro_zeroize.rs` (17 tests), copied unchanged from its worktree and run in both trees.
It was not rebuilt from the report's description. Run with `--release --features zeroize -- --nocapture --test-threads=1`,
three times each, with identical results every time. The two `blind_full_s1_s2_t0_recovery_*_87` tests read the dead stack
after `keygen_87` / `pk_from_sk_87` and try to rebuild t0, s2 and s1 from it, using only the public key.

| machine | v0.2.1 | 7b5485d |
|---|---|---|
| aarch64 macOS, release | 9 / 17 pass. **s1 fully recovered** after both `keygen_87` and `pk_from_sk_87`. It found 6 of 8 rows of t, plus 7 of 8 rows of Â ∘ NTT(s1) after `keygen_87` and 8 of 8 after `pk_from_sk_87`, and any 7 rows give s1. t0 and s2 were not recovered | 17 / 17. 0 of 8 rows of t found, nothing recovered |
| x86_64 Linux, release (1.99.1) | 11 / 17 pass. Not recovered: 6 of 8 rows of t and 6 of 8 of Â ∘ NTT(s1), one row short of the 7 that s1 needs | 17 / 17, 0 of 8 |
| x86_64 Linux, nearcore profile (1.95.0) | 13 / 17 pass. Not recovered: 6 of 8 rows of t, and 6 (`keygen_87`) or 5 (`pk_from_sk_87`) of 8 of Â ∘ NTT(s1) | 17 / 17, 0 of 8 |

On Linux before the fix the residue was still there, even though blind recovery fell short. The repro's 16-word probes find
the first words of every row of Â ∘ NTT(s1) after `keygen_87`/`pk_from_sk_87`, and of every row of t after `keygen_44`/`_65`.
They fail only on full 256-word windows. After the fix every probe reports NONE on both machines (162 probe lines). The
pass/fail counts match the report: macOS 8 of 17 fail, Linux release 6, nearcore profile 4.

## 2. Timing

### Method

- **Binaries.** `zab.sh build` builds `bench/`'s `bench` binary and `zbench/` in each tree. `zbench` times
  `pk_from_sk_{44,65,87}` with `bench/`'s own `measure()`, because `bench` has no `pk_from_sk` cell. Both use the `nearcore`
  profile of `bench/Cargo.toml` (opt-level 3, fat LTO, one codegen unit, abort on panic) with overflow checks on, as
  `bench/fast-verify.sh` and `bench/ab.sh` do. The variants:
  - `nc`: nearcore's x86_64 `RUSTFLAGS` (no AVX2).
  - `avx2`: `nc` plus `-Ctarget-feature=+avx,+avx2`. These are target features, not the deprecated `avx2` Cargo feature.
  - `mac`: macOS, no `RUSTFLAGS`.
  - `-z`: each of the above with `--features ml-dsa-lean/zeroize`. `cargo tree -e features -i ml-dsa-lean` confirms that
    only the `-z` builds have it; crosscheck does not turn it on.
- **Cells.** `ours` keygen, deterministic and hedged sign, one-shot verify, `verifying_key`, and the prepared-key verify;
  `pk_from_sk`; aws-lc-rs 1.18.2 keygen, hedged sign and verify. `--rounds 7` (5 in macOS run 2), 0.12 s rounds, all three
  sets.
- **Interleaving.** `zab.sh run CPU PASSES NAME...` runs every binary once per pass, rotating the order each pass. On
  Linux each binary runs pinned (`taskset`) to an idle physical core whose sibling was idle at the start (`zab.sh cores`).
  It runs under `env -i PAD=... setarch -R` at a fixed stack offset with ASLR off, as `bench/ab.sh` does.
  - Linux run 1: all 8 binaries, 5 passes, at paddings 0, 672 and 2752 bytes, one padding per core on three cores at once.
  - Linux run 2: the 4 `avx2` binaries again, 7 passes, paddings 0 and 2752, because run 1 had whole slow passes in them.
  - macOS: no pinning, ASLR on. Run 1: 7 passes at load 4 to 10, superseded by run 2 (12 passes at load 1.8 to 7.5). The
    tables below use run 2. Run 1 agrees with it where its spreads allow (`summary-macos-run1.md`).
- **Statistic** (`zab_table.py`). Each binary gets one median per pass. A pass is dropped for a cell when its own rounds
  differ by more than 3%: another job hit it. A clean pass typically varies by well under 1%. Over the kept passes:
  - A and B are the medians.
  - change = B / A − 1.
  - paired = the same ratio pass by pass.
  - spread = the larger min-to-max range of the two binaries.
  - control = the largest |change| of aws-lc-rs keygen and verify in the same pair. aws-lc-rs is the same code in both
    binaries, so it shows how much link layout and machine state alone move a cell. The `pk_from_sk` rows come from
    `zbench`, a separate binary without aws-lc-rs, so they have no control of their own: they are judged against
    `bench`'s control (marked † below).

  A change is **real** only if, at every padding: |change| > spread, |change| > control, at least 3 paired passes, all
  of one sign, with the same sign at every padding. Everything else is reported as no resolved change.

### Results

Each comparison cell gives the change, as a range over the paddings, with "± largest spread". † = `pk_from_sk`, judged
against `bench`'s control, not one in its own binary. A † verdict of about 2% or less is not a resolved change (see below). The µs columns are 7b5485d at
padding 0, in µs per call. aws-lc-rs rows are the control. Full tables, with A, B and the paired range per padding:
`summary-*.md`.

**x86_64, nearcore flags (run 1; controls 0.1 to 0.7%)**

| cell | 7b5485d default µs | 7b5485d zeroize µs | default v0.2.1 → 7b5485d | zeroize v0.2.1 → 7b5485d | cost of zeroize at 7b5485d |
|---|---|---|---|---|---|
| 44 keygen | 67.8 | 70.9 | −0.0..+0.2% (±0.8) | +0.1% (±0.5) | +4.1..+4.8% (±0.8) **real** |
| 44 pk_from_sk † | 58.8 | 63.8 | −0.2..+0.1% (±0.4) | +0.1..+1.4% (±1.0) | +8.1..+8.6% (±1.0) **real** |
| 44 sign (deterministic) | 260.4 | 287.1 | −0.0..+0.3% (±0.6) | −0.2..+0.1% (±3.4) | +8.8..+11.2% (±0.5) **real** |
| 44 sign (hedged) | 248.0 | 273.3 | −0.2..+0.3% (±0.6) | −0.2..+0.1% (±2.4) | +8.8..+10.7% (±2.4) **real** |
| 44 verify | 38.8 | 38.8 | −0.2..+0.0% (±0.5) | −0.2..+0.1% (±0.8) | −0.0..+0.1% (±0.8) |
| 44 prepared verify | 12.3 | 12.2 | −0.4..+0.2% (±1.4) | −0.3..−0.2% (±0.8) | −0.4..−0.1% (±1.0) |
| 44 verifying_key | 26.6 | 26.6 | −0.2..+0.0% (±1.2) | −0.1..−0.0% (±0.6) | −0.3..+0.3% (±1.2) |
| 44 aws-lc-rs keygen / verify | 24.4 / 23.2 | 24.3 / 23.1 | ≤ 0.6% | ≤ 0.7% | ≤ 0.7% |
| 65 keygen | 145.3 | 149.6 | −0.1..+0.0% (±0.6) | −0.3..+0.2% (±0.7) | +2.9..+3.2% (±0.7) **real** |
| 65 pk_from_sk † | 103.3 | 108.9 | −1.5..−1.4% (±1.5) **real** | −0.5..+0.6% (±0.5) | +5.5..+6.7% (±1.5) **real** |
| 65 sign (deterministic) | 413.3 | 454.3 | −0.1..+0.2% (±0.9) | −0.1..+0.1% (±0.6) | +9.0..+10.0% (±0.7) **real** |
| 65 sign (hedged) | 401.4 | 440.9 | −0.1..−0.0% (±1.1) | −0.1% (±0.7) | +9.0..+9.8% (±0.8) **real** |
| 65 verify | 58.1 | 58.2 | −0.1..+0.1% (±0.9) | −0.2..+0.0% (±0.9) | −0.0..+0.3% (±0.9) |
| 65 prepared verify | 14.9 | 14.9 | −0.2..+0.1% (±1.1) | −0.4..−0.2% (±1.4) | −0.5..−0.1% (±1.4) |
| 65 verifying_key | 43.9 | 43.8 | −0.2..+0.0% (±1.8) | −0.2..−0.0% (±1.3) | −0.2..+0.5% (±1.8) |
| 65 aws-lc-rs keygen / verify | 41.8 / 37.4 | 41.7 / 37.4 | ≤ 0.4% | ≤ 0.3% | ≤ 0.6% |
| 87 keygen | 191.7 | 198.2 | −0.2..−0.1% (±0.8) | −0.9..−0.3% (±0.7) | +2.9..+3.4% (±0.5) **real** |
| 87 pk_from_sk † | 177.4 | 185.1 | +1.8..+2.3% (±0.8) **real** | +1.0..+1.2% (±0.5) **real** | +4.0..+4.3% (±0.5) **real** |
| 87 sign (deterministic) | 523.1 | 570.2 | −0.0..+0.1% (±0.6) | −0.2..−0.0% (±0.4) | +8.8..+9.0% (±0.6) **real** |
| 87 sign (hedged) | 473.4 | 515.2 | −0.1..+0.1% (±0.5) | −1.0..+0.1% (±0.6) | +8.7..+8.8% (±0.4) **real** |
| 87 verify | 95.5 | 95.5 | −0.1..+0.1% (±0.7) | −0.2..+0.0% (±0.4) | −0.1..+0.1% (±0.4) |
| 87 prepared verify | 20.2 | 20.2 | −0.1..+0.1% (±0.9) | −0.1..−0.0% (±0.6) | −0.8..+0.2% (±0.9) |
| 87 verifying_key | 76.0 | 76.0 | −0.2..+0.0% (±1.7) | −0.0..+0.0% (±1.5) | −0.1..+0.0% (±1.7) |
| 87 aws-lc-rs keygen / verify | 65.6 / 57.8 | 65.5 / 57.5 | ≤ 0.2% | ≤ 0.7% | ≤ 0.6% |

**x86_64, nearcore flags plus `-Ctarget-feature=+avx,+avx2` (run 2; controls 0.2 to 2.0%)**

| cell | 7b5485d default µs | 7b5485d zeroize µs | default v0.2.1 → 7b5485d | zeroize v0.2.1 → 7b5485d | cost of zeroize at 7b5485d |
|---|---|---|---|---|---|
| 44 keygen | 63.2 | 67.8 | −0.2..+0.1% (±1.9) | −1.0..−0.2% (±1.0) | +7.3..+7.5% (±1.9) **real** |
| 44 pk_from_sk † | 54.0 | 58.8 | −1.5..−1.3% (±2.4) | +1.0% (±0.7) | +9.0..+9.7% (±2.4) **real** |
| 44 sign (deterministic) | 223.7 | 251.1 | −0.3..−0.1% (±1.8) | −0.2..+0.0% (±52.9) | +9.9..+12.3% (±52.9) |
| 44 sign (hedged) | 212.2 | 239.1 | −0.1..+0.0% (±1.0) | −0.2..−0.0% (±1.6) | +10.5..+12.7% (±0.7) **real** |
| 44 verify | 25.7 | 25.6 | −0.2..−0.0% (±3.0) | −0.0..+0.1% (±0.8) | −0.2..−0.1% (±0.6) |
| 44 prepared verify | 9.5 | 9.5 | −0.2..+0.1% (±3.9) | −0.4..+0.1% (±1.3) | +0.1..+0.3% (±1.3) |
| 65 keygen | 139.8 | 142.8 | −0.1..−0.0% (±49.1) | −3.1..−2.6% (±0.6) **real** | +2.1..+2.2% (±0.6) **real** |
| 65 pk_from_sk † | 94.5 | 101.4 | −1.1..−0.9% (±3.7) | −1.6..−1.1% (±1.9) | +7.2..+7.4% (±3.7) **real** |
| 65 sign (deterministic) | 358.3 | 395.9 | −0.3..+0.1% (±45.1) | −0.0..+0.1% (±0.7) | +10.5..+11.5% (±0.7) **real** |
| 65 sign (hedged) | 349.3 | 384.6 | −0.1..+0.3% (±51.7) | −0.1..+0.1% (±0.9) | +10.1..+11.2% (±51.7) |
| 65 verify | 38.3 | 38.3 | −1.0..−0.2% (±38.9) | −0.0..+0.3% (±1.1) | +0.1..+0.4% (±1.1) |
| 65 prepared verify | 11.1 | 11.1 | +0.0..+0.5% (±49.9) | −0.0..+0.0% (±2.1) | −0.9..+0.1% (±1.7) |
| 87 keygen | 180.9 | 191.9 | −0.1..−0.0% (±3.3) | +0.6..+1.1% (±1.1) | +6.1..+6.7% (±0.6) **real** |
| 87 pk_from_sk † | 161.0 | 174.8 | +0.0..+0.1% (±2.8) | −1.5..−1.4% (±2.3) | +8.1..+8.6% (±2.8) **real** |
| 87 sign (deterministic) | 447.2 | 504.7 | −0.1..+0.1% (±38.4) | +0.3..+0.7% (±54.4) | +11.8..+12.9% (±54.4) |
| 87 sign (hedged) | 405.0 | 455.2 | +0.0..+0.1% (±0.9) | +0.6..+1.1% (±0.7) | +12.3..+12.4% (±0.7) **real** |
| 87 verify | 60.4 | 60.5 | −0.1..+0.2% (±0.6) | −0.2..+0.2% (±1.1) | +0.1..+0.2% (±0.6) |
| 87 prepared verify | 14.9 | 14.8 | −0.0..+0.2% (±0.7) | −0.2..+0.1% (±2.4) | −0.4..−0.0% (±2.4) |
| aws-lc-rs keygen / verify, all sets | 24.3 to 64.1 | 22.5 to 63.3 | ≤ 0.4% | 0.8 to 1.7% | 0.8 to 2.0% |

The spreads of 38 to 54% come from one whole pass that ran about 1.5 times slower throughout, with all its rounds slow, so the
3% filter cannot catch it. The changes themselves are steady across the two paddings and match run 1
(`summary-linux-run1.md`). aws-lc-rs hedged sign varies by more than 3% within every pass (its signing is randomized), so the
filter drops it. As a reference only, its unfiltered median over the passes is 102 / 154 / 209 µs for 44 / 65 / 87 with
nearcore flags, 101 / 153 / 204 with AVX2 and 51 / 78 / 108 on macOS, in the default-build binaries of 7b5485d.

**aarch64 macOS (run 2, 12 passes; controls 0.3 to 2.5%)**

| cell | 7b5485d default µs | 7b5485d zeroize µs | default v0.2.1 → 7b5485d | zeroize v0.2.1 → 7b5485d | cost of zeroize at 7b5485d |
|---|---|---|---|---|---|
| 44 keygen | 36.1 | 40.7 | +0.3% (±1.5) | +2.6% (±2.4) **real** | +13.0% (±1.8) **real** |
| 44 pk_from_sk † | 32.0 | 38.3 | −0.2% (±1.5) | +2.2% (±1.8) **real** | +19.9% (±1.3) **real** |
| 44 sign (deterministic) | 142.0 | 184.1 | +0.1% (±3.6) | +0.7% (±3.6) | +29.7% (±3.6) **real** |
| 44 sign (hedged) | 136.4 | 173.8 | +1.0% (±3.2) | +0.1% (±2.6) | +27.4% (±3.2) **real** |
| 44 verify | 16.3 | 16.3 | −0.0% (±1.4) | +0.0% (±1.4) | −0.1% (±1.4) |
| 44 prepared verify | 6.6 | 6.6 | +0.3% (±1.5) | −0.2% (±1.2) | +0.4% (±1.5) |
| 65 keygen | 75.1 | 83.0 | +1.3% (±4.0) | +2.4% (±3.1) | +10.6% (±4.0) **real** |
| 65 pk_from_sk † | 55.9 | 65.4 | +0.4% (±1.0) | +1.4% (±2.1) | +17.1% (±1.3) **real** |
| 65 sign (deterministic) | 230.6 | 299.3 | +0.2% (±4.1) | −0.2% (±3.0) | +29.8% (±4.1) **real** |
| 65 sign (hedged) | 224.8 | 290.7 | +0.4% (±3.2) | +0.1% (±2.6) | +29.3% (±3.2) **real** |
| 65 verify | 24.4 | 24.4 | −0.2% (±2.0) | +0.0% (±1.1) | +0.0% (±1.3) |
| 65 prepared verify | 7.9 | 7.9 | −0.1% (±1.0) | −0.0% (±1.2) | +0.3% (±1.2) |
| 87 keygen | 104.4 | 119.9 | −0.3% (±2.7) | **−15.2%** (±3.3) **real** | +14.9% (±3.3) **real** |
| 87 pk_from_sk † | 97.1 | 112.1 | +0.4% (±2.2) | −1.9% (±2.5) | +15.5% (±2.1) **real** |
| 87 sign (deterministic) | 301.1 | 380.7 | +0.1% (±2.4) | +0.2% (±6.5) | +26.4% (±3.4) **real** |
| 87 sign (hedged) | 270.4 | 339.8 | +0.0% (±1.7) | +0.6% (±5.0) | +25.6% (±5.0) **real** |
| 87 verify | 39.4 | 39.5 | +0.1% (±1.0) | +0.4% (±1.7) | +0.2% (±1.7) |
| 87 prepared verify | 10.7 | 10.7 | +0.2% (±1.4) | +0.3% (±1.6) | +0.2% (±1.6) |
| aws-lc-rs keygen / verify, all sets | 11.3 to 33.3 | 11.3 to 33.3 | ≤ 0.4% | ≤ 0.3% | ≤ 2.5% |

On macOS, v0.2.1's zeroize `keygen_87` took 141.4 µs and 7b5485d's takes 119.9 µs. Every one of the 9 paired passes was 13 to
17% faster, and macOS run 1 shows the same (137 → 121 µs). The default build stayed at 104 µs, so the cost of zeroize in
`keygen_87` fell from about 35% to 15% on this machine. Neither Linux build shows this; the cause was not traced. The macOS
`keygen_44` (+2.6% against a spread of 2.4%) and `pk_from_sk_44` (+2.2% †) verdicts are marginal: one run, no stack-offset
control on macOS, and run 1 is too noisy to confirm them.

### Against the expectation

- **Default build unchanged:** confirmed for keygen, sign, verify, prepared verify and `verifying_key` on all three targets.
  No change is resolved; every one is within ±1.3% and inside its spread (with nearcore flags, within ±0.4%).
  `pk_from_sk` with nearcore flags moved by −1.5% (65) and +1.8 to +2.3% (87). Those pass the rule only against `bench`'s
  control (†), and opposite signs while keygen, which shares the t computation, is flat look like layout. The default-build
  source of that path is unchanged: v0.2.1 → 7b5485d only adds `cfg(feature = "zeroize")` lines and drops `mut` where it
  was unused. With addresses masked, the two `zbench` binaries differ in 326 of about 95,000 disassembly lines (the new one has 16
  more instructions), and their layout differs too.
  So this is not reported as a change. With AVX2 and on macOS it is within noise.
- **zeroize keygen / pk_from_sk / sign slightly slower:** mostly not seen. The one solid change is macOS `keygen_87`, which
  is 15% faster. Marginal: macOS `keygen_44` +2.6% and `pk_from_sk_44` +2.2% †; with nearcore flags `pk_from_sk_87` +1.1% †;
  with AVX2 `keygen_65` −2.6 to −3.1%, faster, beyond its 1.7% control. Sign shows no resolved change on any target (all
  within ±1.1%).
- **zeroize verify very slightly slower:** not resolved. The change in verify, prepared verify and `verifying_key` is at
  most ±0.4% on every target, below both spread and control. Wiping one SHAKE sponge per call is too small to measure
  against a 16 to 95 µs verify.
- **Cost of zeroize at 7b5485d** (zeroize over default, same tree):
  - keygen: +3 to +5% (nearcore flags), +2 to +8% (AVX2), +11 to +15% (macOS).
  - `pk_from_sk`: +4 to +9%, +7 to +10%, +16 to +20%.
  - sign: +9 to +11%, +10 to +13%, +26 to +30%.
  - verify: none.

## Files

- **Scripts:** `zab.sh` (build, run, idle-core pick), `zab_table.py` (tables and verdicts), `condense.py` (the tables above),
  `zmeas.sh` (the residue runs), `zbench/` (the `pk_from_sk` timer). To rerun, copy `zab.sh` and `zbench/` to the root of each
  checkout and add `bench/Cargo.lock` as `zbench/Cargo.lock`. No lockfile is committed here, because `scripts/check-lockfiles.py`
  checks every committed `Cargo.lock`.
- **Timing data:** `linux/` and `macos/` hold the per-pass TSVs (`out-TAG-BINARY-PASS.tsv`, `bench`'s ROW format plus the
  `pk-from-sk` rows), and the run logs, with the load before every binary (and, on Linux, the binaries' md5 sums and the
  cores used).
- **Residue data:** `zeroize/` holds the per-test lines of `zmeas.sh`.
- **Generated tables:** `summary-linux-run1.md`, `summary-linux-run2-avx2.md`, `summary-macos-run1.md` and
  `summary-macos-run2.md`.
