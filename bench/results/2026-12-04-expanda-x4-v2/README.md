# 4-way ExpandA in KeyGen, pk_from_sk and Sign's key half, on main b3a6444: timing and stack, 2026-12-04

This is the rerun of `bench/results/2026-12-03-expanda-x4/` (on the old base d6e352d; it lives on the branch
`perf/batch-expanda-keccak-base-d6e352d`). The method, scripts and verdict rule are the same. Only the trees changed.

The change (`src.patch` = `git diff b3a6444 91d8c31 -- src/`):

- `sampling::expand_a_hat_into` is new. It is `#[inline(never)]` and wraps the inlined `sampling::expand_a_into_x4`.
  `keygen_internal`, `pk_from_sk` and `sign::prepare_sk_into` call it in place of the scalar `sampling::expand_a`. It
  writes Â into a matrix that the caller owns. `prepare_sk_into` is what `sign_*` and `signing_key_*` use. Verify already
  used the 4-way sampler. The outputs are identical.
- `field::small_reduce_barrier` (in `rounding::mod_plus_minus`) is `small_reduce` with its mask behind `barrier_u32` on
  RISC-V and the identity elsewhere. It does not change x86_64 or aarch64 code, and the timing here is x86_64 and aarch64
  only. It does change the riscv32imac stack figures (section 1).

The two trees:

- **Baseline:** b3a6444 (origin/main). `base-src.md5` / `base-src.sha256`.
- **New tree:** 91d8c31 (this branch's HEAD at every submit and macOS run). `new-src.md5` / `new-src.sha256`.
- Both checksum lists leave out `src/api_cleared.rs`. That file is compiled only with the `zeroize` feature, which no build
  here enables, and another job regenerates it. Its sha256 is in `base-api_cleared.sha256` / `new-api_cleared.sha256`.
  It was the same in both trees, 3665d24f…952b. Every box job logged it.
  - It was unchanged at every timing, micro and stack submit and macOS run (`submits.txt`).
  - Another job changed it later, before the final `checkbase` job. That job only re-checks the baseline and the
    binaries.
- Every box job checks the snapshot's `src/` against `new-src.md5`. `box.sh setup` reverse-applies `src.patch` to a copy of
  the snapshot and checks the result against `base-src.md5`.
- The setup job's log was cut off before its check lines, so a final `box.sh checkbase` job re-checked the same base copy. It
  printed `BASE SRC OK (b3a6444)`, and `BINARIES OK`: every timed binary still has the md5 in `linux/md5.txt`.
- On the Mac both trees are `git archive` copies (b3a6444 and HEAD), checked against the same lists before building.
- `submits.txt` records HEAD and `git status --short` at every rx submit and macOS run.

Machines:

- **x86_64 Linux:** AMD EPYC 9B14 (30 cores, 60 threads), rustc 1.99.1 (58cf8f9c3 2026-10-13). The stack tool uses its
  pinned nightly-2026-10-06.
  - The timing ran from 18:31 to 19:53 UTC. The 1-minute load average was 2.8 to 20.0, with a median of 3.0. It was 18 to 20
    during the first two passes, from the builds and two BINSEC containers of other jobs. After that it stayed at 2.8 to
    4.2, and the box was quiet.
  - The ExpandA micro and the stack runs came after the timing, at load 18 to 25, while other jobs' BINSEC containers ran.
- **aarch64 macOS:** Apple M5 Pro (6 performance and 12 efficiency cores), rustc 1.98.0 (88d9e12ae 2026-08-18). The Mac
  was shared, with load 2.6 to 16.9 during the timing (19:32 to 20:26 UTC).

## Summary

Each cell gives the change for ML-DSA-44 / 65 / 87. On x86_64 it is the range over paddings 0 / 672 / 2752.

| | macOS (M5 Pro) | x86_64, nearcore flags (`nc`) | `nc` + AVX2 | x86_64, no RUSTFLAGS (`plain`) |
|---|---|---|---|---|
| keygen | −32 / −27 / −38% | −24 / −21 / −30% | −38 / −33 / −46 to −47% | −5.5 / −4.1 to −4.3 / −7.8% |
| pk_from_sk | −37 / −37 (not resolved)¹ / −20%² | −28 / −27 to −28 / −34% | −36 to −44 / −44 to −45 / −52% | −25 / −22 to −25 / −25 to −29%³ |
| signing_key | −47 / −48 / −51% | −33 / −31 to −32 / −39 to −51%⁴ | −53 / −52 / −58 to −60% | −32 to −33 / −27 to −32 / −33 to −42%³ |
| sign, deterministic | −8 / −9 / −14% | −7 / −7 / −11% | −11 to −12 / −13 to −14 / −19 to −20% | −1.0 (not resolved) / −0.8 (not resolved) / −1.9 to −2.1% |
| sign, hedged | −9 (not resolved)¹ / −9 / −15% | −7 / −7 / −12 to −13% | −11 / −13 to −14 / −21% | −1.1 (not resolved) / −0.9 (not resolved) / −2.1 to −2.3% |
| verify, prepared verify, verifying_key (code unchanged) | −0.3 to +0.3%, not resolved | −0.3 to +0.4%, not resolved | −0.4 to +0.3%, not resolved | −0.2 to +0.2%, not resolved |
| control (aws-lc-rs, same binary) | ≤ 2.5% | ≤ 0.8% | ≤ 0.5% | ≤ 1.6% |

Every cell with a percentage and no note is **real** under the zeroize-fix rule as written. On the box that holds after the
invocation pre-filter, with at least 9 clean paired passes at every padding. On the Mac, cells have 3 to 9.

¹ macOS, not resolved because the spread is larger than the change. Every paired pass has the same sign, and there are
enough of them. For 65 `pk_from_sk` one b3a6444 pass took 76.7 µs, against 55.2 to 56.0 for the other eight, so the spread is
±38.7%. For 44 hedged sign the spread is ±14.9% against −8.6%.

² macOS `pk_from_sk_87` is most likely at the same slow stack offset as in the d6e352d run (its section 3). That is inferred
from the level, not swept: the new code took 77.9 µs, which is the slow band's level. That run's whole-period sweep found −41% at most offsets. The sweep was not repeated here.

³ x86_64 `plain`, one set per process, as in the d6e352d run. That run found that with all three sets in one process,
`pk_from_sk`/`signing_key` 65 and 87 change by only −3 to −8% (process history). The set check was not repeated here.

⁴ `nc` `signing_key_87`: the b3a6444 binary is slow at padding 0, 188.9 µs against 151.8 and 150.8 µs at the other two
paddings.
So the change is −51.4% at padding 0 and −39.1 to −39.7% at 672 and 2752. The d6e352d run saw the same thing (166.8 µs at
padding 0).

- **Against the d6e352d run** (`../2026-12-03-expanda-x4/README.md`, same cells):
  - Every x86_64 cell that was real is real again and within 2 percentage points at every padding. The two exceptions are
    `nc` 87 `signing_key` at padding 0 (note ⁴) and `avx2` 87 `signing_key` at padding 0 (−62.2 → −60.0%).
  - On x86_64 `plain`, three cells that were not resolved now are: 65 keygen (−1.4 to −1.6 → −4.1 to −4.3%, spread 0.4%),
    and 87 deterministic and hedged sign (−1.5 to −1.9 → −1.9 to −2.3%, spread 0.5%). 44 and 65 sign are still not
    resolved.
  - The `plain` keygen cells grew because the baseline slowed, not the new tree: b3a6444 is 2.6% and 2.3% slower than
    b35509a for 65 and 87 (190.8 against 186.0 µs, 263.0 against 257.2). The new tree is unchanged (182.7 against 183.0,
    242.4 against 241.8).
  - The macOS changes agree within 2.5 points, but the Mac was noisier. The 3% within-pass rule kept 360 of 1080 cells
    per binary, against 462 of 648. So 44 hedged sign and 65 `pk_from_sk` are not resolved here (note ¹).
- **The box was quiet this time.** The pre-filter dropped 80 of 1296 invocations, against 340 last time, and at most 3 of
  24 per cell and padding.
  - With it, 41 of the 45 x86_64 non-verify cells are real. Without it, 37 are (`summary-linux-unfiltered.md`).
  - The four that need it are `plain` 65 keygen, `plain` 87 deterministic and hedged sign, and `nc` 65 hedged sign.
  - Unfiltered, their changes are the same (−1.9 to −7.3%). But disturbed passes widen the spread to 4.9 to 8.3%, which
    is past |change|. In the three `plain` cells, a disturbed pass also flips the sign of one paired change.

## 1. Stack (`tools/stack/run.sh`, both trees, default features)

- Built and run on the box, with the same nightly for both trees. The full table, all 39 functions and every column, is in
  `stack/stack-table.md`. The reports are in `stack/{base,new}/`.
- The figures are bytes, worst case below the caller's frame. The differences in brackets are in units of 1024 bytes.
- **Check against main's `tools/stack/README.md`.** The b3a6444 run matches it except in 13 values, none of which this
  change moves:
  - 12 are the x86_64 dev-profile (painted) `verify*` rows, 16 to 48 bytes lower here;
  - 1 is `verify_prepared_44` riscv32imac under fat LTO: 30,016 here, 30,048 in the README.

  The d6e352d run matched that README to the byte, so these rows have drifted on main since d6e352d. They are
  identical in both trees here (`stack_table.py`'s last lines).

**x86_64 static walk, default profile, KB, b3a6444 → new.** These are byte for byte the d6e352d run's before → after
figures:

- `signing_key_*`: 59 / 98 / 164 → **53 / 77 / 116**, plus the returned key (28.8 / 48.2 / 81.0).
- `sign_*`: 99 / 140 / 209 → **96 / 139 / 201**. `sign_prepared_*`: 57 / 73 / 103 → **54 / 72 / 95**. Their
  `_internal_` variants move the same way.
- `keygen_*`: 64 / 98 / 143 → 62 / 96 / 144. `pk_from_sk_*`: 61 / 94 / 143 → 63 / 96 / 147.
- `verify*`, `verifying_key_*`, `sk_is_well_formed_*`: unchanged in every column.
- **Fat LTO (x86_64 static, the exported wrapper):** only `signing_key_*` moves, 59 / 98 / 164 → 82 / 126 / 197 KB. The
  wrapper now holds the callee plus the returned key, as in the default profile.

**What differs from the d6e352d run: riscv32imac only (`small_reduce_barrier`).** Apart from the 13 drifted `verify*` values
above, which are the same in both trees, the following equal that run: every x86_64, thumbv7em and wasm32 cell, and every
riscv32imac cell of `sign*` and `signing_key*`. The riscv32imac rows of `keygen_*` and
`pk_from_sk_*` do not:

| function | riscv32imac default, d6e352d run | riscv32imac default, this run | riscv32imac fat LTO, d6e352d run | riscv32imac fat LTO, this run |
|---|---|---|---|---|
| `keygen_44` | 64,176 → 61,952 | 64,176 → 63,952 (−0.2 KB) | 63,088 (=) | 63,088 → 68,096 (+4.9 KB) |
| `keygen_65` | 98,032 → 95,824 | 98,032 (=) | 96,144 (=) | 96,144 → 92,880 (−3.2 KB) |
| `keygen_87` | 142,528 → 142,464 | 142,528 → 144,496 (+1.9 KB) | 141,488 (=) | 141,488 → 143,600 (+2.1 KB) |
| `pk_from_sk_44` | 67,280 → 60,112 | 67,280 → 67,232 (−0.0 KB) | 59,968 (=) | 59,968 → 65,024 (+4.9 KB) |
| `pk_from_sk_65` | 101,712 → 92,496 | 101,712 → 101,680 (−0.0 KB) | 91,328 (=) | 91,328 → 96,544 (+5.1 KB) |
| `pk_from_sk_87` | 138,144 → 138,224 | 138,144 → 140,256 (+2.1 KB) | 137,024 (=) | 137,024 → 139,136 (+2.1 KB) |

- So the riscv32imac fat-LTO `keygen_*` and `pk_from_sk_*` rows of `tools/stack/README.md`'s LTO table now change, as well
  as `signing_key_*` in all four LTO columns.
- **Do the targets still agree within 4%?** For the functions `src/api.rs` quotes, yes: thumbv7em and riscv32imac agree with
  the x86_64 static walk within 2.2% (the largest is the unchanged `verify_44`). Two functions are not in that list:
  - `keygen_*` agrees within 3.1%;
  - `pk_from_sk_*` does not. riscv32imac is +6.4 / +5.6 / −4.8% from x86_64 (67,232 against 63,208 for 44), and thumbv7em
    is −6.0 / −4.7 / +0.1%.

## 2. Timing

### Method

This is the d6e352d run's method (`../2026-12-03-expanda-x4/README.md`, section 2), which is the zeroize fix's method. The
scripts are copied from there with only paths, names and the `api_cleared.rs` exclusion changed.

- **Binaries.** `xab.sh build` builds `bench/`'s `bench` and `xbench/` in each tree. Both use `bench/`'s `nearcore` profile
  (opt-level 3, fat LTO, one codegen unit, abort on panic) with overflow checks. `xbench` times `pk_from_sk_NN` and
  `signing_key_NN`, and runs aws-lc-rs keygen and verify as `aws-lc-rs-x`, which is the control for its own rows. md5s:
  `linux/md5.txt`, `macos/md5.txt`.
- **Builds:**
  - `plain`: x86_64, no RUSTFLAGS;
  - `nc`: nearcore's x86_64 RUSTFLAGS;
  - `avx2`: `nc` plus `-Ctarget-feature=+avx,+avx2`;
  - `mac`: macOS, no RUSTFLAGS.
- **Cells.** Ours: keygen, deterministic and hedged sign, one-shot verify, `verifying_key`, prepared-key verify, `pk_from_sk`
  and `signing_key`. aws-lc-rs: keygen and verify in both binaries. `--rounds 7`, 0.12 s rounds.
- **Statistic and rule** (`xab_table.py`), unchanged:
  - A cell is dropped from a pass when its own rounds differ by more than 3%.
  - change = B / A − 1, with A and B the medians over the kept passes.
  - spread = the larger min-to-max range of the two binaries.
  - control = the largest |change| of the aws-lc-rs cells in the same binary pair.
  - **real** only if, at every padding, |change| > spread, |change| > control, and there are at least 3 paired passes, all
    of one sign; and the sign is the same at every padding.
- **x86_64** (`linux/`, `box.sh run2 12`, tag `f`): 12 passes.
  - Before every pass, the three idlest physical cores are picked again.
  - Each pass runs paddings 0, 672 and 2752 bytes at once, one per core, each binary under
    `env -i PAD=... setarch -R taskset -c CPU`.
  - Within a pass, old and new of a build run back to back, in an order that alternates from pass to pass.
  - There is one invocation per set and binary. Each logs an `INV` line with wall time against user+sys time and the busy
    fraction of the core's hyper-thread sibling.
- **The pre-filter** (`xab_table.py --inv`, `condense.py`): before the rule, an invocation is dropped whole if its sibling was
  more than 5% busy or its CPU time was below 97% of wall time.
  - It never looks at a cell's own timing.
  - It dropped 80 of 1296 invocations. The "dropped" column counts them per padding (old and new together, out of 2 × 12).
- **macOS** (`macos/`): 30 passes of `xab.sh run` with the same binaries. It ran as 5 + 6 + 6 + 1 + 6 + 6 passes with
  `START=`, all logged in `mac-run.log`. There is no pinning, ASLR is on, and all three sets run in one process.
  - After the first 18 passes, 5 of our non-verify cells had fewer than 3 clean paired passes: 44 `signing_key`, 44 hedged
    sign, 65 `signing_key`, 87 keygen and 87 `signing_key`. So 12 more passes were run.
  - With 30 passes the rule resolves 4 of those 5. 44 hedged sign is still not resolved.
  - 65 `pk_from_sk`, which was real after 18 passes, became not resolved, because one slow b3a6444 pass widened its spread
    (note ¹).
- **Cleanliness check.** For these cells, the b3a6444 binaries come within 1% of the d6e352d run's b35509a figures:
  - `nc` keygen 67.7 / 145.5 / 191.6 µs against 68.0 / 146.9 / 190.3;
  - `nc` deterministic sign 260.4 / 413.2 / 522.0 against 259.8 / 413.2 / 520.9.
  - b3a6444's `src/` is b35509a's plus main's zeroize work (#18, #20).

### Results

The µs columns are at padding 0. "min paired n" is the smallest number of clean paired passes at any padding. These tables
are `condensed.md`, printed by `condense.py`. The per-padding A, B and paired ranges are in `summary-macos.md`,
`summary-linux.md` (pre-filtered) and `summary-linux-unfiltered.md`.

**aarch64 macOS, 30 passes**

| cell | b3a6444 µs | new µs | change (± largest spread) | min paired n | verdict |
|---|---|---|---|---|---|
| 44 keygen | 36.2 | 24.4 | −32.5% (±18.3) | 8 | **real** |
| 44 pk_from_sk | 32.2 | 20.4 | −36.8% (±2.1) | 6 | **real** |
| 44 signing_key | 24.4 | 12.9 | −47.0% (±7.4) | 5 | **real** |
| 44 sign (deterministic) | 142.9 | 131.3 | −8.1% (±1.3) | 7 | **real** |
| 44 sign (hedged) | 136.1 | 124.4 | −8.6% (±14.9) | 5 | not resolved |
| 44 verify | 16.2 | 16.2 | +0.2% (±7.0) | 2 | not resolved |
| 44 verifying_key | 10.0 | 10.0 | +0.3% (±6.9) | 3 | not resolved |
| 44 prepared verify | 6.4 | 6.4 | +0.2% (±1.8) | 2 | not resolved |
| 65 keygen | 75.1 | 55.3 | −26.5% (±25.8) | 9 | **real** |
| 65 pk_from_sk | 55.6 | 35.0 | −37.2% (±38.7) | 6 | not resolved |
| 65 signing_key | 42.8 | 22.4 | −47.6% (±8.3) | 3 | **real** |
| 65 sign (deterministic) | 232.5 | 211.5 | −9.0% (±1.8) | 7 | **real** |
| 65 sign (hedged) | 225.6 | 204.8 | −9.2% (±1.5) | 6 | **real** |
| 65 verify | 24.3 | 24.3 | −0.0% (±7.6) | 4 | not resolved |
| 65 verifying_key | 16.9 | 17.0 | +0.1% (±13.5) | 4 | not resolved |
| 65 prepared verify | 7.7 | 7.6 | −0.3% (±27.4) | 3 | not resolved |
| 87 keygen | 105.2 | 65.1 | −38.1% (±28.1) | 5 | **real** |
| 87 pk_from_sk | 96.9 | 77.9 | −19.6% (±2.5) | 7 | **real** |
| 87 signing_key | 75.6 | 36.9 | −51.1% (±9.4) | 6 | **real** |
| 87 sign (deterministic) | 303.2 | 261.9 | −13.6% (±6.2) | 7 | **real** |
| 87 sign (hedged) | 272.2 | 231.8 | −14.8% (±6.7) | 6 | **real** |
| 87 verify | 39.2 | 39.2 | +0.0% (±12.7) | 4 | not resolved |
| 87 verifying_key | 28.8 | 28.8 | −0.1% (±17.9) | 3 | not resolved |
| 87 prepared verify | 10.4 | 10.4 | +0.2% (±18.8) | 4 | not resolved |

control (largest aws-lc-rs |change|, both binaries): 2.5% (87 verify `aws-lc-rs-x`, 2 paired passes; every other control
cell is within 0.3%)

**x86_64, nearcore flags (`nc`), 12 passes, pre-filtered**

| cell | b3a6444 µs | new µs | change at pad0 / pad672 / pad2752 (± largest spread) | min paired n | verdict | dropped |
|---|---|---|---|---|---|---|
| 44 keygen | 67.7 | 51.5 | −24.0% (±0.4) | 11 | **real** | 0 / 1 / 1 of 24 |
| 44 pk_from_sk | 58.9 | 42.6 | −28.0..−27.6% (±1.1) | 12 | **real** | 0 / 0 / 0 of 24 |
| 44 signing_key | 47.6 | 32.0 | −32.9..−32.8% (±0.7) | 12 | **real** | 0 / 0 / 0 of 24 |
| 44 sign (deterministic) | 260.4 | 242.0 | −7.1..−6.6% (±0.9) | 11 | **real** | 0 / 1 / 1 of 24 |
| 44 sign (hedged) | 248.1 | 230.0 | −7.3..−7.1% (±1.0) | 11 | **real** | 0 / 1 / 1 of 24 |
| 44 verify | 38.5 | 38.6 | −0.1..+0.1% (±0.7) | 11 | not resolved | 0 / 1 / 1 of 24 |
| 44 verifying_key | 26.6 | 26.6 | +0.1..+0.3% (±1.5) | 11 | not resolved | 0 / 1 / 1 of 24 |
| 44 prepared verify | 12.0 | 12.0 | −0.2..−0.0% (±1.0) | 11 | not resolved | 0 / 1 / 1 of 24 |
| 65 keygen | 145.5 | 115.4 | −20.9..−20.7% (±0.5) | 10 | **real** | 3 / 3 / 3 of 24 |
| 65 pk_from_sk | 102.3 | 74.9 | −27.5..−26.8% (±0.6) | 9 | **real** | 3 / 2 / 3 of 24 |
| 65 signing_key | 84.1 | 57.7 | −32.0..−31.4% (±2.1) | 9 | **real** | 3 / 2 / 3 of 24 |
| 65 sign (deterministic) | 413.2 | 383.7 | −7.1..−6.9% (±1.9) | 10 | **real** | 3 / 3 / 3 of 24 |
| 65 sign (hedged) | 401.4 | 372.1 | −7.3..−7.1% (±0.7) | 10 | **real** | 3 / 3 / 3 of 24 |
| 65 verify | 57.6 | 57.8 | +0.2..+0.4% (±1.0) | 10 | not resolved | 3 / 3 / 3 of 24 |
| 65 verifying_key | 43.8 | 43.9 | +0.1..+0.2% (±1.5) | 10 | not resolved | 3 / 3 / 3 of 24 |
| 65 prepared verify | 14.4 | 14.4 | −0.1..+0.3% (±0.9) | 10 | not resolved | 3 / 3 / 3 of 24 |
| 87 keygen | 191.6 | 133.4 | −30.4..−29.8% (±0.7) | 9 | **real** | 3 / 2 / 3 of 24 |
| 87 pk_from_sk | 177.7 | 118.2 | −34.2..−33.5% (±0.5) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 signing_key | 188.9 | 91.8 | −51.4..−39.1% (±6.3) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 sign (deterministic) | 522.0 | 463.8 | −11.3..−11.2% (±0.5) | 9 | **real** | 3 / 2 / 3 of 24 |
| 87 sign (hedged) | 472.3 | 414.4 | −12.6..−12.2% (±0.6) | 9 | **real** | 3 / 2 / 3 of 24 |
| 87 verify | 94.9 | 94.9 | −0.0..+0.1% (±0.5) | 9 | not resolved | 3 / 2 / 3 of 24 |
| 87 verifying_key | 76.0 | 76.1 | +0.1..+0.3% (±1.9) | 9 | not resolved | 3 / 2 / 3 of 24 |
| 87 prepared verify | 19.7 | 19.7 | −0.3..+0.3% (±1.0) | 9 | not resolved | 3 / 2 / 3 of 24 |

control (largest aws-lc-rs |change|, both binaries, all paddings): 0.8%

**x86_64, `nc` plus `-Ctarget-feature=+avx,+avx2`, 12 passes, pre-filtered**

| cell | b3a6444 µs | new µs | change at pad0 / pad672 / pad2752 (± largest spread) | min paired n | verdict | dropped |
|---|---|---|---|---|---|---|
| 44 keygen | 63.8 | 39.3 | −38.5..−38.1% (±0.9) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 pk_from_sk | 53.6 | 34.3 | −43.9..−36.1% (±1.4) | 9 | **real** | 3 / 2 / 2 of 24 |
| 44 signing_key | 44.8 | 21.3 | −53.0..−52.5% (±0.9) | 9 | **real** | 3 / 2 / 2 of 24 |
| 44 sign (deterministic) | 223.5 | 198.5 | −11.6..−11.2% (±1.6) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 sign (hedged) | 211.5 | 188.4 | −11.1..−10.9% (±1.6) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 verify | 25.5 | 25.4 | −0.4..+0.1% (±0.9) | 11 | not resolved | 1 / 1 / 1 of 24 |
| 44 verifying_key | 16.4 | 16.4 | −0.4..−0.2% (±2.1) | 11 | not resolved | 1 / 1 / 1 of 24 |
| 44 prepared verify | 9.4 | 9.4 | −0.2..+0.1% (±1.3) | 11 | not resolved | 1 / 1 / 1 of 24 |
| 65 keygen | 139.2 | 93.6 | −32.8..−32.7% (±0.9) | 10 | **real** | 1 / 0 / 0 of 24 |
| 65 pk_from_sk | 93.4 | 51.7 | −44.6..−44.4% (±2.3) | 11 | **real** | 1 / 1 / 0 of 24 |
| 65 signing_key | 79.4 | 37.8 | −52.5..−51.6% (±0.5) | 11 | **real** | 1 / 1 / 0 of 24 |
| 65 sign (deterministic) | 357.7 | 311.1 | −13.5..−13.0% (±1.0) | 11 | **real** | 1 / 0 / 0 of 24 |
| 65 sign (hedged) | 348.1 | 301.3 | −13.9..−13.4% (±0.9) | 11 | **real** | 1 / 0 / 0 of 24 |
| 65 verify | 37.9 | 38.0 | −0.1..+0.1% (±1.0) | 11 | not resolved | 1 / 0 / 0 of 24 |
| 65 verifying_key | 27.9 | 27.8 | −0.3..−0.0% (±2.0) | 11 | not resolved | 1 / 0 / 0 of 24 |
| 65 prepared verify | 10.8 | 10.9 | −0.3..+0.3% (±1.4) | 11 | not resolved | 1 / 0 / 0 of 24 |
| 87 keygen | 181.1 | 97.5 | −46.8..−46.2% (±0.5) | 10 | **real** | 2 / 2 / 2 of 24 |
| 87 pk_from_sk | 162.9 | 78.9 | −52.2..−51.6% (±1.3) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 signing_key | 150.6 | 60.2 | −60.0..−58.2% (±1.5) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 sign (deterministic) | 445.6 | 359.1 | −20.2..−19.4% (±1.1) | 10 | **real** | 2 / 2 / 2 of 24 |
| 87 sign (hedged) | 404.5 | 319.4 | −21.1..−20.9% (±0.9) | 11 | **real** | 2 / 2 / 2 of 24 |
| 87 verify | 60.1 | 60.1 | −0.1..+0.0% (±0.6) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 87 verifying_key | 46.4 | 46.3 | −0.2..+0.1% (±3.7) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 87 prepared verify | 14.5 | 14.5 | −0.1..+0.3% (±1.9) | 11 | not resolved | 2 / 2 / 2 of 24 |

control (largest aws-lc-rs |change|, both binaries, all paddings): 0.5%

**x86_64, no RUSTFLAGS (`plain`), 12 passes, pre-filtered** (one set per process; note ³)

| cell | b3a6444 µs | new µs | change at pad0 / pad672 / pad2752 (± largest spread) | min paired n | verdict | dropped |
|---|---|---|---|---|---|---|
| 44 keygen | 94.2 | 89.1 | −5.5..−5.4% (±1.0) | 10 | **real** | 2 / 2 / 2 of 24 |
| 44 pk_from_sk | 72.2 | 53.8 | −25.5..−25.1% (±0.7) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 signing_key | 54.8 | 37.1 | −32.8..−32.3% (±0.9) | 11 | **real** | 1 / 1 / 1 of 24 |
| 44 sign (deterministic) | 494.6 | 489.6 | −1.0..−0.9% (±0.6) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 44 sign (hedged) | 469.5 | 464.5 | −1.1..−1.0% (±0.5) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 44 verify | 76.3 | 76.4 | +0.1..+0.2% (±0.5) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 44 verifying_key | 51.1 | 51.0 | −0.2..−0.1% (±0.8) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 44 prepared verify | 25.3 | 25.3 | −0.1..−0.0% (±0.5) | 10 | not resolved | 2 / 2 / 2 of 24 |
| 65 keygen | 190.8 | 182.7 | −4.3..−4.1% (±0.4) | 11 | **real** | 2 / 2 / 2 of 24 |
| 65 pk_from_sk | 126.7 | 98.8 | −25.2..−22.0% (±1.0) | 10 | **real** | 1 / 1 / 2 of 24 |
| 65 signing_key | 96.1 | 65.2 | −32.2..−27.1% (±2.5) | 10 | **real** | 1 / 1 / 2 of 24 |
| 65 sign (deterministic) | 793.2 | 787.4 | −0.8..−0.7% (±0.4) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 65 sign (hedged) | 768.6 | 762.8 | −0.9..−0.8% (±0.4) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 65 verify | 114.8 | 114.9 | −0.1..+0.0% (±0.4) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 65 verifying_key | 82.8 | 82.8 | −0.0% (±0.5) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 65 prepared verify | 32.9 | 32.8 | −0.1..−0.0% (±0.7) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 87 keygen | 263.0 | 242.4 | −7.8% (±0.9) | 11 | **real** | 2 / 2 / 2 of 24 |
| 87 pk_from_sk | 216.2 | 153.0 | −29.2..−25.3% (±0.6) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 signing_key | 167.5 | 104.7 | −42.1..−32.8% (±0.9) | 11 | **real** | 1 / 1 / 1 of 24 |
| 87 sign (deterministic) | 982.3 | 962.0 | −2.1..−1.9% (±0.5) | 11 | **real** | 2 / 2 / 2 of 24 |
| 87 sign (hedged) | 875.3 | 855.0 | −2.3..−2.1% (±0.5) | 11 | **real** | 2 / 2 / 2 of 24 |
| 87 verify | 187.9 | 187.9 | −0.0..+0.0% (±0.7) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 87 verifying_key | 144.5 | 144.5 | −0.0..+0.1% (±0.9) | 11 | not resolved | 2 / 2 / 2 of 24 |
| 87 prepared verify | 44.5 | 44.5 | −0.1..+0.0% (±0.3) | 11 | not resolved | 2 / 2 / 2 of 24 |

control (largest aws-lc-rs |change|, both binaries, all paddings): 1.6%

- 44 and 65 `plain` sign are not resolved because |change| (0.7 to 1.1%) is below the control (1.6%). Their paired passes all
  have one sign, and the spread is 0.4 to 0.6%.

## 3. Saving against ExpandA alone (`xbench/src/micro.rs`, `box.sh micro`)

`xmicro` times the scalar `expand_a` and the out-of-line `expand_a_hat_into` that the new tree calls, with 31 interleaved
rounds of about 20 ms each. It is pinned to one idle core and built from the new tree with the `internals` feature
(`linux/micro.log`). Each build ran twice, and the two runs agree within 1.3%. Both ran at load 24, while other jobs' BINSEC
containers ran, and the log has no sibling evidence. The macOS micro was not rerun.

Medians, µs, scalar → `expand_a_hat_into` (first run):

| build | 44 | 65 | 87 |
|---|---|---|---|
| `plain` | 39.1 → 21.7 (1.80×) | 73.5 → 39.6 (1.85×) | 137.4 → 69.6 (1.97×) |
| `nc` | 34.5 → 18.2 (1.90×) | 64.9 → 36.4 (1.79×) | 121.7 → 69.6 (1.75×) |
| `avx2` | 34.6 → 10.8 (3.20×) | 65.1 → 21.6 (3.01×) | 121.1 → 38.6 (3.14×) |

How much each cell saves (A − B at padding 0, µs), against the micro's scalar − `expand_a_hat_into`:

| build | keygen | pk_from_sk | signing_key | sign (det.) | micro |
|---|---|---|---|---|---|
| macOS | 11.8 / 19.8 / 40.1 | 11.8 / 20.6 / 19.0² | 11.5 / 20.4 / 38.7 | 11.6 / 21.0 / 41.3 | not rerun |
| `nc` | 16.2 / 30.1 / 58.2 | 16.3 / 27.4 / 59.5 | 15.6 / 26.4 / 97.1⁴ | 18.4 / 29.5 / 58.2 | 16.3 / 28.6 / 52.2 |
| `avx2` | 24.5 / 45.6 / 83.6 | 19.3 / 41.7 / 84.0 | 23.5 / 41.6 / 90.4 | 25.0 / 46.6 / 86.5 | 23.8 / 43.4 / 82.5 |
| `plain` | **5.1 / 8.1 / 20.6** | 18.4 / 27.9 / 63.2 | 17.7 / 30.9 / 62.8 | **5.0 / 5.8 / 20.3** | 17.4 / 33.9 / 67.7 |

- With `nc` and `avx2`, each cell saves what ExpandA alone saves, within about 5 µs, with three exceptions:
  - note ⁴;
  - with `nc`, the 87 cells save 6.0 to 7.3 µs more than the micro;
  - `avx2` 87 `signing_key` saves 7.9 µs more.
  - The d6e352d run's `nc` 87 micro was disturbed. Here both runs agree that `nc` 87 `expand_a_hat_into` takes 69.6 to 69.7
    µs, the same as `plain`.
  - The cause of the 6.0 to 7.3 µs (code placement in the micro or in the cells) was not traced.
- In `plain`, keygen and sign save 17 to 30% of what ExpandA alone saves, as in the d6e352d run, and `pk_from_sk` and
  `signing_key` save about all of it. The cause was not traced there either.
- The macOS figures match the d6e352d run's macOS micro (11.7 / 21.3 / 40.5 µs) within 2 µs, apart from `pk_from_sk_87`
  (note ²). That micro ran on the old tree, but the sampler is the same code.

## Not redone here

These parts of the d6e352d run were not repeated: the x86_64 padding sweep, the macOS whole-period sweep, the `plain` set
check (one set per process against all three), and the allocas excerpt. Notes ², ³ and ⁴ rest on that run.

## Files

- `src.patch`, `{base,new}-src.{md5,sha256}`, `{base,new}-api_cleared.sha256`: the change and the two trees' checksums.
  `submits.txt`: HEAD and `git status --short` at every submit and macOS run.
- **Scripts** (copied from `../2026-12-03-expanda-x4/`, adapted):
  - `xab.sh` (`build`, `micro`, `run`, `pass`, `cores`);
  - `box.sh` (box jobs; this run used `setup`, `build`, `run2`, `micro`, `stack`, and `checkbase`, which is new);
  - `xab_table.py`, `condense.py`;
  - `stack_table.py`, which now takes an optional README path, because the checkout's `tools/stack/README.md` will describe
    the new tree;
  - `xbench/`.

  `xab.sh build` copies `bench/Cargo.lock` to `xbench/Cargo.lock`. That copy is not committed (`scripts/check-lockfiles.py`).
- **Timing data:**
  - `linux/`: per-pass TSVs (`out-f-padN-BINARY-PASS.tsv`), `run2-pad{0,672,2752}.log` (cores per pass, load, `INV` lines),
    `micro.log`, `md5.txt` (binaries and rustc);
  - `macos/`: per-pass TSVs (`out-mac-BINARY-PASS.tsv`), `mac-run.log`, `md5.txt`, `rustc.txt`.
- **Generated tables:** `condensed.md`, `summary-macos.md`, `summary-linux.md` (pre-filtered), `summary-linux-unfiltered.md`.
- **Stack:** `stack/{base,new}/` (reports of `tools/stack/run.sh`: `default/` and `lto/` per target, the painted
  `dynamic*.txt`, `dynamic-debug.txt`, the run log), and `stack/stack-table.md`. It was generated against
  `git show b3a6444:tools/stack/README.md`.
