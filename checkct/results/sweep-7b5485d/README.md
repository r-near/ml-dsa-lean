# Constant-time evidence at 7b5485d

Not a full sweep. Since the full sweep at 1d8b5c5 (`../sweep-1d8b5c5/`), `src/` has changed beyond comments only under
`cfg(feature = "zeroize")`, in 1d104f4: KeyGen and `pk_from_sk` compute through `compute_t_into`, `vec_power2round_into` and
`expand_s_into`, `pack_signed` wipes its buffer, and `sample_in_ball` wipes its sponge and sign bits. The default build changed
only in comments and in which lines carry `cfg` attributes. This directory backs the sweep's verdicts for the 7b5485d tree in two
steps. Everything ran in one job (`job.sh`, stdout in `job.log`) on the Linux build box on 2026-12-03, on a snapshot of
7b5485d. The only untracked path in that snapshot was this directory. `inputs-7b5485d.sha256` and `inputs-1d8b5c5.sha256` list those inputs: `src/`, `Cargo.toml`,
`Cargo.lock`, `checkct/driver`, `checkct/checkct_macros`, the checkct manifests and config, `run-select.sh` and the AArch64
scripts. The job checked both copies against these lists before building.

## 1. Default builds: the object code is the one the sweep analyzed

Every cell of the 1d8b5c5 sweep was rebuilt twice, once from 7b5485d and once from 1d8b5c5. The 1d8b5c5 tree is 7b5485d with
`to-1d8b5c5.patch` applied, which reverses `src/`, `Cargo.toml` and `Cargo.lock`; none of the other inputs differ. Each driver
was built the way the sweep built it: `run-select.sh` with that cell's `PROFILE` (`ZEROIZE=1` for the zeroize cells), and
`aarch64.sh` with `NONEON=1`, in the same `ct-binsec` image. The build logs are in `builds.txt`, with the toolchain, the flags
and the `.comment` of every driver. They match the sweep's `*.header.txt`: nightly-2026-10-06 (LLVM 23.1.3), and rustc 1.95.0
(LLVM 22.1.2) for `nearcore-exact*`. `cmp-cells.py` then compared each cell (output in `compare-cells.txt`).

- **The chain to the analyzed ELFs is closed.** For all 12 cells (10 default-build cells and the 2 zeroize cells), the rebuilt
  1d8b5c5 driver has the SHA-256 that `../sweep-1d8b5c5/driver-sha256.txt` records for the ELF that sweep analyzed.
- **Default-build cells: the code is unchanged.** On x86_64 `default`, `nearcore`, `nearcore-novec`, `nearcore-exact`,
  `nearcore-exact-novec`, `avx2` and `nearcore-avx2`, thumbv7em, riscv32imac and AArch64 `NONEON=1`, the 7b5485d driver is
  identical to the 1d8b5c5 driver in every function. The function counts are 234, 167, 167, 173, 173, 233, 166, 239, 234 and
  234, with none on one side only. This is the address-masked instruction comparison of `checkct/compare_code.py`, so it is not
  a constant-time verdict. The files are not byte-identical. The bytes that differ lie outside what the comparison checks: data,
  debug info, symbol hashes, or the masked addresses and long immediates. The comparison does not say which. No default-build
  cell needed new BINSEC runs.
- **Zeroize cells: the code changed, as expected.** On x86_64 `default` `ZEROIZE=1`, 6 of 247 functions differ: `sk_encode`
  for the three parameter sets, `sig_encode` for ML-DSA-44, `api::keygen_44` and `sampling::sample_in_ball`. On
  `nearcore-exact-novec` `ZEROIZE=1`, 27 of 182 differ. 23 of them are probe entry points that the rerun below covers:
  `bit_pack_*`, `sk_decode_*`, `sk_encode_*`, `ntt_inverse`, `multiply_ntt` and `split_vec_power2round_{3,5,6,7,8_*}`. One is
  `encode::sk_encode::<4,4>`, which the `sk_encode_44` probe calls, and one is `encode::eta_block_bad`, which (from the source)
  `sk_is_well_formed` calls and its probes rerun. The other two are `sign::sign_prepared_internal::<4,4>` and the census entry
  point `census_sign_internal_44`. The full list is in `compare-cells.txt`.
- **Census cells.** In the census cells of the sweep, the analyzed ELF has the hash of its cell's driver. For all but one this is
  recorded in `driver-sha256.txt`. For `census-x86-ncev-prep` it is the `sha256: elf` line of its `summary.txt` (`d245862d...`,
  the `nearcore-exact-novec` driver). So the default-build result above covers them too.

## 2. The two `ZEROIZE=1` cells, rerun at 7b5485d

Both cells were rerun in full with the sweep's settings. x86_64 `default` `ZEROIZE=1` used `ONLY=. EXCLUDE=census_sign`,
`TIMEOUT=3600`, `JOBS=4` and a 32 GB cap. `nearcore-exact-novec` `ZEROIZE=1` used `TIMEOUT=600`, `JOBS=8` and an 8 GB cap. The
post-processing is the same as `checkct/sweep-post.sh`. The ELF each run analyzed has the hash of the driver built separately in
step 1 (`driver-sha256.txt`; `rebuilt-driver-sha256.txt` lists all the rebuilt drivers).

| cell | probes | secure | insecure | vs 1d8b5c5 (`*.compare-1d8b5c5.txt`) |
|---|---|---|---|---|
| `x86_64-default-zeroize` | 114 | 109 | 5 | 111 identical in verdict and counts; `sk_encode_44/65/87` secure with higher counts; 0 verdict changes |
| `x86_64-nearcore-exact-novec-zeroize` | 113 | 108 | 5 | 110 identical; `sk_encode_44/65/87` secure with higher counts; 0 verdict changes |

The insecure probes are the expected ones: the rejection samplers `rej_bounded_poly_eta2` and `rej_bounded_poly_eta4`, and the
positive controls `control_early_exit_44`, `control_prepared_branch_44` and `control_prepared_index_44`. No probe ended
`unknown` or `error`. The kernel log shows four OOM kills during the job (`oom-kills.txt`, host name removed). All four were
`cbmc` processes of another job, not BINSEC.

**What this does not cover.** The `sk_encode_*` probes are the only ones whose counts changed. Of the zeroize-only code of
1d104f4, they are also, from the source, the only probes that run any of it (the `pack_signed` wipe, inside `sk_encode`). That is the one piece of the new
code with a verdict, and only as compiled into `sk_encode`. Several functions that changed are reached only by the whole-Sign
and whole-prepared-Sign censuses, which the zeroize cells exclude as at 1d8b5c5. They therefore have no zeroize verdict:
`sampling::sample_in_ball` (and its wipe), `encode::sig_encode::<4,4>` (which, from the source, packs z with `pack_signed`),
`sign::sign_prepared_internal::<4,4>`, `census_sign_internal_44`, and `api::keygen_44` (which only sets up the census key).
There is no probe of `compute_t_into`, `vec_power2round_into` or `expand_s_into`: the `compute_t` and `vec_power2round` probes
run copies of the default-build functions (`checkct/driver/src/extra.rs`). There is none of whole KeyGen or `pk_from_sk`
either. A `ZEROIZE=1` census would reach `sample_in_ball`. It was not run: the censuses need 125 to 160 GB, and several were
killed even at 160 GB at 1d8b5c5.

## 3. The source record (`src-code.json`)

`src-code.json` is the record `scripts/check-ct-sweep-claim.py` reads (repository check `ct-sweep-claim`): one SHA-256 per file of
`src/` at 7b5485d75acb3d57306f5693e36245120748d9f9 after its `rust-comments-v1` normalization (comments dropped, whitespace
outside literals collapsed), and their combined digest. It was written after the job above, from git, with

    python3 -I scripts/check-ct-sweep-claim.py --record 7b5485d75acb3d57306f5693e36245120748d9f9 --out checkct/results/sweep-7b5485d/src-code.json

and `--verify-record` recomputes it. It describes the tree this job built: the raw SHA-256 of each of the 14 files of `src/` at
that commit equals the line for it in `inputs-7b5485d.sha256`, and the record has exactly those 14 files. The check then fails a
pull request whose `src/` differs from that tree in anything but comments and whitespace. It covers `src/` only: of the other
inputs in `inputs-7b5485d.sha256`, `Cargo.toml` and `Cargo.lock` differed at 0.2.2 only in the package version (which no code
reads), and the toolchain, the BINSEC image and `checkct/` are not checked by it.
