# Constant-time probes of the zeroize-only code (40a875f plus the driver change in `to-HEAD.patch`)

Since 1d104f4, the `zeroize` build of KeyGen and `pk_from_sk` computes through `compute_t_into`, `vec_power2round_into`
(src/keygen.rs) and `expand_s_into` (src/sampling.rs), and `sample_in_ball` wipes its sponge and sign bits. At 7b5485d
(`../sweep-7b5485d/`) none of these had a constant-time verdict: no probe called them, and `sample_in_ball` was reached only
by the whole-Sign censuses, which need 125 to 160 GB and were not run. This directory adds probes of each of them, run in the
two `ZEROIZE=1` x86_64 cells of the sweep, plus whole-function probes of `pk_from_sk` and KeyGen. Everything ran on the
Linux build box on 2026-12-03 in three jobs: `job.sh` (output in `job1/`), then `job2.sh` (the cells in `cells/`, the
whole-function reruns in `whole/`, stdout in `job2.log`), then `job3.sh` (a rerun of five probes that ran out of memory in
job2, in `cells/*-rerun.*`, stdout in `job3.log`). All three ran on a snapshot of 40a875f plus the uncommitted driver
files: `checkct/driver/build.rs`, `checkct/driver/src/main.rs`, `checkct/driver/src/zeroize_probes.rs` and
`checkct/driver/src/keygen/zeroize_probes.rs`. `to-HEAD.patch` turns that tree's `checkct/driver` back into 40a875f's.
`driver-inputs-this-tree.sha256` lists the driver and macro files of the snapshot. `src/` is 40a875f's, unchanged.

## 1. The probes

They are compiled only when the driver has the `zeroize` feature, which `run-select.sh` adds with `ZEROIZE=1`. They are
`#[checkct]` probes declared like the others, through the same `probe!` macro shape.

- **Reaching the private functions.** `compute_t_into` and `vec_power2round_into` are private to `keygen`. In a zeroize
  build, `checkct/driver/build.rs` copies src/keygen.rs to `OUT_DIR` with its `//!` lines turned into `//` comments
  (`include!` takes no inner attributes; every line keeps its number). `main.rs` then makes that copy the body of the
  driver's only `keygen` module and declares `keygen::zeroize_probes` as its child. So the probes call the functions that
  `keygen_internal` and `pk_check` call, not copies. In both zeroize ELFs, `keygen_internal`/`api::keygen_44` and
  `pk_from_sk::<K, L>` call the same out-of-line `compute_t_into::<K, L>` that the probes call
  (`job1/keygen-calls.txt`). The same holds for `vec_power2round_into::<K>`, except in the `default` cell, where it is
  inlined into `keygen_internal::<4, 4>` and `pk_from_sk::<4, 4>`. Without the feature, `main.rs` includes
  src/keygen.rs with `#[path]` as before, and `build.rs` writes nothing.
- **Secret inputs.** These are marked as in `extra.rs`. A-hat is public; s1, s2, t, rho' and xi are secret. For
  `pk_from_sk`, rho and tr are public constants (as in `prepared.rs`), and K, s1, s2 and t0 are secret, with s1 and s2
  packed from secret values in [0, 2 eta]. That is exactly the set `sk_is_well_formed` accepts, so its early return is
  not a secret branch; arbitrary bytes would stop BINSEC there. `keygen::pk_from_sk` is called directly, not
  `api::pk_from_sk_44`, whose `if` on the result is another branch on a public-outcome bit.
- **`sample_in_ball`: rho = c-tilde is treated as secret.** In Sign, c-tilde is a function of the secret y, and it is
  public only once the attempt is accepted and the signature released. A rejected attempt's c-tilde is never published,
  so the probe makes all of it secret, at the c-tilde length of each parameter set. The probe is therefore expected to be
  insecure at the rejection loop's accept test.

| module | probes | what | expected |
|---|---|---|---|
| `keygen::zeroize_probes` | `compute_t_into_{1x1,44,65,87}` | t = NTT^-1(A-hat o NTT(s1)) + s2 into t, with the wipes of NTT(s1) and A-hat o NTT(s1) | secure |
| | `vec_power2round_into_{44,65,87}` | Power2Round of a secret t into t1, t0 | secure |
| | `whole_pk_from_sk_{44,65,87}` | whole `keygen::pk_from_sk`, zeroize build | secure, or a public-outcome branch at `t0_same && tr_same` |
| `zeroize_probes` | `expand_s_into_{44,65,87}` | ExpandS as zeroize KeyGen calls it, rho' secret | insecure at `rej_bounded_poly`'s rejection tests, as `rej_bounded_poly_*` |
| | `sample_in_ball_{44,65,87}` | SampleInBall, rho = c-tilde secret | insecure at the accept test |
| | `shake_wipe` | `Shake::wipe` on a sponge that absorbed a secret seed and was squeezed | secure |
| | `zeroize_u8_8`, `zeroize_u8_66` | `Zeroize` on `[u8; 8]` (the sign bits of `sample_in_ball`) and `[u8; 66]` (the seed of `expand_s_into`) | secure |
| | `whole_keygen_44` | whole `api::keygen_44`, xi secret | insecure at ExpandA's accept test: rho is derived from xi inside KeyGen |

The `whole_*` probes are meant to run alone. Leave them out of a parallel cell run with `EXCLUDE='census_sign|whole_'`.

## 2. The default-build drivers are unchanged; the zeroize drivers are not

`job.sh` made the HEAD tree from this one with `to-HEAD.patch` and checked it against `../sweep-7b5485d/inputs-7b5485d.sha256`
(35 files, OK). It then built the driver of all 12 cells of the 1d8b5c5 sweep from both trees, as the 7b5485d job did, and
compared each pair with `cmp-cells.py` (`compare-cells.txt`; hashes in `rebuilt-driver-sha256.txt`).

- **HEAD is the recorded 7b5485d tree.** For all 12 cells, the HEAD driver has the SHA-256 that
  `../sweep-7b5485d/rebuilt-driver-sha256.txt` records for the 7b5485d driver. That directory ties those drivers to the ELFs
  of the 1d8b5c5 sweep.
- **Default-build cells: every function identical.** On x86_64 `default`, `nearcore`, `nearcore-novec`, `nearcore-exact`,
  `nearcore-exact-novec`, `avx2` and `nearcore-avx2`, and on thumbv7em, riscv32imac and AArch64 `NONEON=1`, this tree's driver
  has the same functions as HEAD's, identical after masking. The files are not byte-identical (the driver's `main.rs`
  changed, so debug info differs). `checkct/compare-code.sh` on both trees (default release profile, three targets) gives the
  same (`compare-code.txt`): `COMPARE OK`, 234, 239 and 234 functions. No default-build verdict needs a rerun. This is a
  comparison of masked instruction streams, not a constant-time verdict.
- **Zeroize cells: existing probes changed.** On x86_64 `default` `ZEROIZE=1`, 92 of the 247 functions of the HEAD driver
  differ and 4 are gone (`api::keygen_44` and three rounding functions, now inlined). On `nearcore-exact-novec` `ZEROIZE=1`,
  46 of 182 differ. In both, the probes and what they instantiate are added. The differing functions include probe entry
  points that existed before (`probes::ntt`, `extra::compute_t_*`, `signing::response_*`, `split::*` and others). The new
  callers change how the compiler inlines shared helpers (`secret_vec`, `public_matrix`, the NTT bodies). So the
  `../sweep-7b5485d/` zeroize verdicts are for the HEAD drivers. `job2.sh` therefore reran both zeroize cells in full on this
  tree (section 3).

## 3. Verdicts

All on x86_64. The ELF in each row is this tree's zeroize driver for that cell: `560859cd...` for `default` (nightly-2026-10-06,
LLVM 23.1.3) and `6c0c2f82...` for `nearcore-exact-novec` (rustc 1.95.0, LLVM 22.1.2, nearcore's flags, vectorizers off,
`overflow-checks = true`). Every run of `job.sh`, `job2.sh` and `job3.sh` analyzed one of these two ELFs, and the separately
built drivers of section 2 have the same hashes. The verdict rows come from `cells/*.verdicts.tsv` (job2, with the job3
rerun for five probes) and `whole/*.verdicts.tsv` (job2). The `job1/` runs of the same 20 probes per cell on the same ELFs
agree in verdict, and in counts except for the timeout-bound `default` `whole_keygen_44` (16,812 against 16,764 instructions).

| probes | `default` `ZEROIZE=1` | `nearcore-exact-novec` `ZEROIZE=1` |
|---|---|---|
| `compute_t_into_{1x1,44,65,87}` | secure (63,888 to 1,232,563 instructions, every check passes) | secure (87,418 to 1,452,032) |
| `vec_power2round_into_{44,65,87}` | secure | secure |
| `shake_wipe`, `zeroize_u8_8`, `zeroize_u8_66` | secure | secure |
| `expand_s_into_{44,87}` | insecure: `sampling.rs:512` only (`coeff_from_half_byte`, eta = 2) | the same |
| `expand_s_into_65` | insecure: `sampling.rs:515` only (eta = 4) | the same |
| `sample_in_ball_{44,65,87}` | insecure: `sampling.rs:36` only (the accept test `while j > i`) | the same (two `jae` at that line) |
| `whole_pk_from_sk_{44,65,87}` | **unknown**: cut at `movmskps` (`keygen.rs:264`, `vec_diff(&t0_new, &dec.t0) == 0` in `pk_check`, vectorized), which BINSEC cannot lift; 0 pending paths, every check before it passes (1.29M to 3.77M instructions) | **secure** (1.24M, 2.09M, 3.46M instructions) |
| `whole_keygen_44` | insecure: `sampling.rs:15` only (`z < q` of `coeff_from_three_bytes`, in `expand_a::<4, 4>`) | the same |

- **Full cells.** `job2.sh` reran both cells in full (`ONLY=.`, `EXCLUDE='census_sign|whole_'`, 3600 s and 4 jobs in 32 GB for
  `default`; 600 s and 8 jobs in 8 GB for `nearcore-exact-novec`). `default`: 130 probes, 119 secure, 11 insecure, no
  `unknown` or `error`. `nearcore-exact-novec`: 129 probes, 116 secure, 8 insecure and 5 `error`. The five were BINSEC
  killed at the container's 8 GB cap shared by 8 instances (`cells/oom-kills-job2.txt`: five `binsec` memory-cgroup kills
  at 22:07 and 22:08, while that cell started its largest probes; a sixth `binsec` kill at 22:38 matches no `error` of this
  job, and another job's BINSEC containers were running on the box). `job3.sh` reran those five with the same profile and
  timeout, one instance per probe with 8 GB each: `hint_step_65` and `hint_step_87` secure, and `control_early_exit_44`,
  `expand_s_into_44` and `expand_s_into_87` insecure as expected, on the same ELF, with no OOM kill
  (`cells/*-rerun.*`). With those rows (`cells/x86_64-nearcore-exact-novec-zeroize.with-rerun.verdicts.tsv`), the cell is
  129 probes: 118 secure, 11 insecure.
- **The insecure probes are the expected ones.** Old: the rejection samplers `rej_bounded_poly_eta2/4` and the positive
  controls `control_early_exit_44`, `control_prepared_branch_44` and `control_prepared_index_44`. New: `expand_s_into_*` and
  `sample_in_ball_*`. No probe has a leak at any other line.
- **Against 7b5485d** (`cells/*.compare-7b5485d.txt`, `checkct/sweep-compare.py`). `default`: of 114 probes in both, 64 are
  identical in verdict and counts, 50 have the same verdict with different counts, and none changed verdict. The changed
  counts follow from the changed code of section 2. `nearcore-exact-novec` with the rerun rows: of 113 probes in both, 109
  are identical, 4 have the same verdict with different counts (`prepare_sk_65/87`, `signing_key_65/87`), and none changed
  verdict. Both cells add 16 probes.

**`sample_in_ball` and `expand_s_into`: where the analysis stops.** BINSEC does not end a path at a leak. The leak is
reported at the first accept test, and the exploration then sits at that branch with pending paths until the timeout
(5,356 to 9,218 instructions in 600 or 3600 s). With `TRACE=1` (`job1/*-samplers.summary.txt`, the `last:` lines), the last
instruction executed by every sampler probe is that branch: `sampling.rs:36` in `sample_in_ball`, and `sampling.rs:512` or
`:515` in `rej_bounded_poly`. The same holds for `whole_keygen_44` at `sampling.rs:15`. So in context, nothing after the
first rejection test is analyzed: not the swap `c[i] = c[jj]; c[jj] = ...` of `sample_in_ball`, whose indices are also
derived from rho and which BINSEC would presumably flag, and not the wipes. The `rej_bounded_poly_*` probes of the sweep
stop the same way.

**The wipes, then.** No sampler calls a wipe out of line: `Shake::wipe` and the `Zeroize` impls are inlined into
`sample_in_ball`, `rej_bounded_poly` and `expand_s_into` (`job1/calls.txt`). So `shake_wipe` and `zeroize_u8_*` analyze
the same source compiled into other functions, not the samplers' copies. To cover those copies, `wipe-code.sh` lists each
sampler's instructions from the end of its rejection loop to its `ret` (`job1/wipe-code.txt`, both ELFs). This is a reading
of object code, not a BINSEC verdict. In `sample_in_ball` the wipe is 26 `movq $0x0` to 0x10..0xd8(%rsp) (the 25 lanes and
the position) and 8 `movb $0x0` to 0x8..0xf(%rsp) (the sign bits), then the epilogue. `rej_bounded_poly` and
`expand_s_into` end the same way: straight-line zero stores at fixed stack offsets, with no branch and no address computed
from data. In the `nearcore-exact-novec` listing of `sample_in_ball`, the tail of an inlined `squeeze` (`keccak.rs:152`, `:206`)
is laid out after the loop's last `sampling.rs` instruction and comes first.

**`whole_pk_from_sk_*` and the KeyGen functions.** Under `nearcore-exact-novec`, whole `pk_from_sk` is secure for all three
parameter sets. That covers `sk_is_well_formed` (true by construction here), `sk_decode_into`, ExpandA on the public rho,
`compute_t_into`, `vec_power2round_into`, `pk_encode`, H(pk), the comparisons and the wipes of `pk_check` and
`wipe_decoded`, as compiled into `pk_from_sk`. The `default` build vectorizes the t0 comparison, and BINSEC stops there:
no verdict, but no leak in the 1.3M to 3.8M instructions before it. Whole KeyGen gets no further than ExpandA in either cell.
Its rho comes out of H(xi) inside `keygen_internal`, so BINSEC sees it as secret, although it is public in pk.

**Memory.** Every whole-function probe fits in 64 GB with room to spare. The cgroup `memory.peak` of each one-probe
container (`whole/*.peak.txt`, job2; it includes the in-container driver build, so BINSEC alone used no more) was 2,788 to
2,903 MiB for the four `default` probes, 2,814 MiB for `whole_keygen_44` under `nearcore-exact-novec`, and 6,877, 4,016
and 3,280 MiB for `whole_pk_from_sk_44/65/87` there. `job.sh`'s sampler found no cgroup directory (it looked in `system.slice` and
`docker/`; the box puts containers in `containers.slice`), so `job.sh`'s whole-function runs have verdicts but no peak.
`job2.sh` reran them all with the path fixed, and every verdict repeated.

## 4. What this does not cover

- **The samplers' wipes have no BINSEC verdict in context** (section 3). The analysis stops at the first public-outcome
  rejection test, and the in-context wipe code is covered only by the object-code reading in `job1/wipe-code.txt`. A probe
  could reach it only if the accept tests were declassified, which this harness has no hook for.
- **`sample_in_ball` with a secret rho is not constant time, by design.** The accept test leaks, and so presumably does
  the rho-indexed swap after it. For an accepted attempt, c-tilde is published with the signature. For a rejected one, it
  is not, so this is the leak about rejected attempts' c-tilde that every SampleInBall built this way has. These probes
  only show where BINSEC first sees it.
- **Whole KeyGen has no verdict past ExpandA**, and the `default` whole `pk_from_sk` none past the t0 comparison. The
  `compute_t_into` and `vec_power2round_into` verdicts are for the out-of-line functions that, in these ELFs, KeyGen and
  `pk_from_sk` call (section 1). Where they are inlined (`vec_power2round_into::<4>` in `default`), the probe covers the
  same source in another inlining context.
- **Two x86_64 profiles only**, as in the sweep's zeroize cells. No thumbv7em, riscv32imac or AArch64 zeroize build.
- **The census.** `sig_encode::<4, 4>`, `sign_prepared_internal::<4, 4>` and Sign's own wipes are still reached only by the
  whole-Sign censuses, which were not run.
- The default-build result of section 2 is a masked instruction comparison, not a verdict. It carries the sweep's
  default-build verdicts over to this tree.

## Files

- `job.sh`, `job2.sh`, `job3.sh`: the jobs, in the order they ran. `job2.sh` was first submitted with its whole-function
  chain in the main shell, where `whole()`'s `wait` also waited for the two cells. It was killed after 22 minutes and
  resubmitted as stored; the cells restarted from scratch. Their stdout, without compiler warnings, is in `job1/job.log`,
  `job2.log` and `job3.log` (home paths replaced by `~`).
- `to-HEAD.patch`, `driver-inputs-this-tree.sha256`: the tree, as in the introduction.
- `compare-cells.txt` (`cmp-cells.py`), `compare-code.txt`, `rebuilt-driver-sha256.txt`: section 2.
- `cells/`: the two full zeroize cells of job2 (`*.summary.txt`, `*.header.txt` with the toolchain, `*.unknowns.txt`,
  `*.verdicts.tsv`, `*.compare-7b5485d.txt`), the job3 rerun (`*-rerun.*`), the merged `*.with-rerun.*` files and the
  kernel OOM logs of job2 and job3 (host name removed).
- `whole/`: the eight whole-function runs of job2, with `*.peak.txt`.
- `job1/`: job.sh's runs of the new probes (`*-leaf`, the samplers with `TRACE=1` in `*-samplers`, the whole-function
  probes with `TRACE=1`), `calls.txt` (what the sampler and wipe code calls), `keygen-calls.txt` (what KeyGen and
  `pk_from_sk` call), `wipe-code.txt` (`wipe-code.sh` on both ELFs), `driver-sha256.txt` and `oom-kills.txt` (one kill,
  a `cbmc` process of another job).
- `driver-sha256-job2.txt`: the ELFs job2 analyzed.
