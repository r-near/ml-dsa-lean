# Constant-time evidence for the source of c53ee71 (the optimization barrier in every wipe)

c53ee71 changed `src/` only under `cfg(feature = "zeroize")` and `cfg(not(miri))`. Each wipe of src/wipe.rs (`wipe_bytes`,
`wipe_poly`, `wipe_vec`, `wipe_hint`) now calls `zeroize::optimization_barrier(x)` between its assignment of zeros and zeroize's
volatile writes, and `Shake::wipe` calls `zeroize::optimization_barrier(self)` in the same place. This fixes the finding of
`../zeroize-stack-b53758e/README.md`, section 3: in the rustc 1.95.0 builds of b53758e, LLVM 22.1.2's dead-store elimination
deleted the volatile writes that wipe `sample_in_ball`'s 8 sign bytes. That directory stays as the record of the finding. This one
re-establishes the constant-time evidence on c53ee71, as `../zeroize-stack-b53758e/` did for b53758e:

1. **Default builds.** For each of the ten default-build cells of the 1d8b5c5 sweep, the driver built from this tree is identical,
   function by function, to the driver built from 7b5485d (section 1).
2. **Zeroize builds.** The code that changed between the b53758e and c53ee71 zeroize drivers, and the sign-bit wipe of
   `sample_in_ball` in three zeroize ELFs (section 2). The two `ZEROIZE=1` x86_64 cells and the whole-function probes, rerun in
   full on this source (section 3).

`src-code.json` is the record of `src/` at c53ee71 for `scripts/check-ct-sweep-claim.py`
(`python3 -I scripts/check-ct-sweep-claim.py --record c53ee71d5a81ee5dc6be64da9317be7e47543cc0 --out checkct/results/zeroize-stack-c53ee71/src-code.json`).

Everything ran on the Linux build box on 2026-12-04 (UTC), on a snapshot of f61525d. That snapshot's `src/`, `Cargo.toml`,
`Cargo.lock`, checkct/driver, checkct/checkct_macros and checkct scripts are those of c53ee71, and its checkct/ is that of e56fce7.
`job.sh` (`job.log`, 07:10 to 09:17) checked `src/`, `Cargo.toml` and `Cargo.lock` against `src-c53ee71.sha256` (from
`git archive c53ee71`) before building. `post-reads.sh` (`post-reads.log`) read the ELFs afterwards. The driver did not change:
`driver-inputs-this-tree.sha256` lists its files and those of the macros.

## 1. Default builds: the code is the one the sweep analyzed

`job.sh` made the 7b5485d tree from this one with `to-7b5485d.patch` (src/, `Cargo.toml`, `Cargo.lock` and checkct/driver back to
7b5485d) and checked it against `../sweep-7b5485d/inputs-7b5485d.sha256` (35 files, OK; no other file under src/, checkct/driver
or checkct/checkct_macros). It built the driver of all 12 cells of the 1d8b5c5 sweep from both trees, as before, and compared each
pair with `cmp-cells.py`, which is `../zeroize-stack-b53758e/cmp-cells.py` with its description updated (`compare-cells.txt`;
hashes in `rebuilt-driver-sha256.txt`).

- **The chain to the analyzed ELFs is closed.** For all 12 cells, the driver built from the 7b5485d tree has the SHA-256 that
  `../sweep-7b5485d/rebuilt-driver-sha256.txt` records.
- **Default-build cells: every function identical.** On x86_64 `default`, `nearcore`, `nearcore-novec`, `nearcore-exact`,
  `nearcore-exact-novec`, `avx2` and `nearcore-avx2`, thumbv7em, riscv32imac and AArch64 `NONEON=1`, this tree's driver has the
  same functions as the 7b5485d driver (234, 167, 167, 173, 173, 233, 166, 239, 234 and 234), identical after masking, with none
  on one side only. `checkct/compare-code.sh` on copies of both trees (default release profile, three targets, built outside
  docker) gives `COMPARE OK` at 234, 239 and 234 functions (`compare-code.txt`). This is a comparison of masked instruction
  streams, not a constant-time verdict.
- **Zeroize cells against 7b5485d** (for the record): x86_64 `default` `ZEROIZE=1`, 247 functions in the 7b5485d driver and 305 in
  this tree's: 96 identical, 138 differ, 13 gone, 71 added. `nearcore-exact-novec` `ZEROIZE=1`, 182 and 238: 89 identical, 93
  differ, 56 added. Section 3 reruns both cells.

## 2. Zeroize builds: what the barrier changed

`job.sh` also made a b53758e tree from this one with `to-b53758e.patch` (src/wipe.rs and src/keccak.rs back to b53758e, checked
against `../zeroize-stack-b53758e/src-b53758e.sha256`). It built the `default`, `nearcore-exact` and `nearcore-exact-novec`
zeroize drivers from both trees and compared them with `cmp-zeroize.py` (`compare-zeroize.txt`). Its `nearcore-exact` drivers
are built only for this comparison; that profile has no zeroize cell.

- **The b53758e drivers are the ones of the finding.** Each has the hash recorded in `../zeroize-stack-b53758e`: `f4343286...`
  (`default`, the cell's ELF), `6844054e...` (`nearcore-exact`, `sib-cause.log` section 2) and `600940e1...`
  (`nearcore-exact-novec`, the cell's ELF).
- **Functions that changed** (masked comparison, listed by symbol in `compare-zeroize.txt`):

  | build | functions b53758e / c53ee71 | identical | differ | only in b53758e | only in c53ee71 |
  |---|---|---|---|---|---|
  | `default` (nightly-2026-10-06, LLVM 23.1.3) | 303 / 305 | 116 | 173 | 14 | 16 |
  | `nearcore-exact` (rustc 1.95.0, LLVM 22.1.2) | 235 / 236 | 159 | 76 | 0 | 1 (`ntt_vec_into::<4>`) |
  | `nearcore-exact-novec` (rustc 1.95.0) | 235 / 238 | 146 | 89 | 0 | 3 (`ntt_vec_into::<4>`, `matrix_vector_ntt_into::<6, 5>` and `<8, 7>`) |

  The functions that differ are the ones that contain a wipe, inlined or by call (`sample_in_ball`, `rej_bounded_poly`,
  `expand_s_into`, `expand_mask`, `sk_decode_into`, `prepare_sk_into`, `compute_t_into`, `pk_from_sk`, the NTT `_into` functions,
  `response_into`, `hint_step_into`, `sign_prepared_internal`, the `api::shims`), and the probes that inline them. Each barrier is
  an `asm!` that reads the buffer, so the assignment of zeros must now be in memory before it. That changes register allocation
  and inlining around every wipe. Under `default`, inlining moved both ways. Out of line now: `Shake::wipe`, `wipe_poly`,
  `wipe_vec::<2>` and `<4>` to `<8>`, `wipe_hint::<4>`, `wipe_bytes` for 32, 64, 128 and 1,536 bytes, and `rounding::decompose`,
  `high_bits` and `low_bits`. No longer out of line: the ten `Drop` impls of `PreparedSk`, two `prepare_sk_into`, `ntt_vec_into::<5>` and
  the probe helper `sample_in_ball_fn`. These are code changes, not verdicts; section 3 reruns both cells.
- **`sample_in_ball` wipes its sign bits in all three ELFs** (`sib-wipe.txt`, and `post-reads.log` section 1, every instruction
  from the rejection loop's exit to `ret`). `s` is at 0x8(%rsp) and the sponge at 0x10(%rsp) in all three.
  - `nearcore-exact` (`8cbdd6dd...`) and `nearcore-exact-novec` (`d2c7fabc...`), rustc 1.95.0: the assignment of zeros to the
    sponge (7 `vmovups %ymm0`), then the 26 `movq $0x0` of its volatile writes to 0x10 to 0xd8(%rsp) (25 lanes, then the
    position), then `movq $0x0,0x8(%rsp)` (the assignment `*x = [0u8; 8]`), `lea 0x8(%rsp),%rax` (the barrier's input) and the 8
    `movb $0x0` to 0x8 to 0xf(%rsp), then the epilogue and `ret`. At b53758e these ELFs ended after the 26 `movq`
    (`../zeroize-stack-b53758e/sib-recheck.log` for `nearcore-exact-novec`, `sib-cause.log` section 2 for `nearcore-exact`).
  - `default` (`c3071eb6...`), LLVM 23.1.3: `lea 0x10(%rsp),%rdi`, `call <Shake>::wipe`, then the same `movq $0x0,0x8(%rsp)`, `lea`
    and 8 `movb $0x0` to 0x8 to 0xf(%rsp), then the epilogue. The out-of-line `Shake::wipe` (`post-reads.log` section 2) is the
    assignment (13 `movups %xmm0` to 0x0 to 0xcf(%rdi)) and the 26 volatile `movq $0x0` to 0x0 to 0xc8(%rdi), then `ret`.

  So the fix reaches the binary in nearcore's configuration (`nearcore-exact`) and in both cell profiles. The regression test
  for this wipe is in `tests/zeroize.rs`.

## 3. Verdicts of the zeroize cells

All on x86_64. The ELF of every run is this tree's zeroize driver of its cell: `c3071eb6...` for `default` and `d2c7fabc...` for
`nearcore-exact-novec`, the same as the drivers built separately in sections 1 and 2 (`driver-sha256.txt`,
`rebuilt-driver-sha256.txt`).

- **Full cells** (`cells/`): `ONLY=.`, `EXCLUDE='census_sign|whole_'`, the timeouts of the b53758e job. `default`: 3600 s, 5 jobs
  in 30 GB. `nearcore-exact-novec`: 600 s, 6 jobs in 20 GB. The box was shared with other jobs, so these caps are lower than at
  b53758e (48 GB and 24 GB). No probe ended `error`.

  | cell | probes | secure | insecure | `unknown` / `error` | against `../zeroize-stack-b53758e/` (`cells/*.compare-b53758e.txt`) |
  |---|---|---|---|---|---|
  | `x86_64-default-zeroize` | 133 | 122 | 11 | 0 / 0 | 133 in both: 40 identical in verdict and counts, 93 same verdict with other counts, 0 verdict changes |
  | `x86_64-nearcore-exact-novec-zeroize` | 132 | 121 | 11 | 0 / 0 | 132 in both: 64 identical, 68 same verdict with other counts, 0 verdict changes |

  The 11 insecure probes of each cell are the expected ones, at the same source lines as at b53758e:
  - `rej_bounded_poly_eta2/4` and `expand_s_into_{44,65,87}`, at `sampling.rs:507/510` (`coeff_from_half_byte`);
  - `sample_in_ball_{44,65,87}`, at `sampling.rs:36` (the accept test);
  - the positive controls `control_early_exit_44`, `control_prepared_branch_44` and `control_prepared_index_44`.

  `cells/*.unknowns.txt` lists each leak. The changed counts follow from the changed code of section 2. For example,
  `signing_key_87` under `default` runs 3,177,572 instructions (3,184,428 at b53758e), and every check passes. All the wipe probes
  are secure in both cells: `shake_wipe`, `zeroize_u8_8`/`_66`, `wipe_poly`, `wipe_vec_8` and `wipe_hint_8`. So are the six
  wrapper probes `sk_is_well_formed_*` and `signing_key_*`, which call `api::shims::<name>` and then `zeroize_stack::<N>`
  (`calls.txt`).
- **Whole-function probes** (`whole/`): each alone in its own container, `TRACE=1`, 3600 s, 6 GB cap.

  | probe | `default` `ZEROIZE=1` | `nearcore-exact-novec` `ZEROIZE=1` |
  |---|---|---|
  | `whole_pk_from_sk_{44,65,87}` | **unknown**, as at b53758e: cut at `movmskps` (`keygen.rs:270`, `pk_check`), which BINSEC cannot lift (1.29M, 2.24M, 3.80M instructions) | **secure** (1.26M, 2.11M, 3.50M instructions) |
  | `whole_keygen_44` | insecure at `sampling.rs:15` only (`coeff_from_three_bytes` in ExpandA), as at b53758e | the same |

  Each `whole/*.compare-b53758e.txt` shows the same verdict with other counts. The cgroup `memory.peak` of each one-probe
  container (`whole/*.peak.txt`, including the driver build) was 1,713 to 3,117 MiB.

**Memory and OOM kills** (`oom-kills.txt`, `oom-containers.txt`). The kernel log of the job's window shows one kill, at 07:12:26:
a `binsec` at 16 GB in the memory cgroup of `zstack-5-b-old-nearcore-novec`, one of the section 1 build containers. Its build
step runs `cargo-checkct run --timeout 1` over every generated script before the one-probe run. The driver of that build has
the recorded 7b5485d hash, and no verdict of this directory comes from a build container. No probe of the cells or of the
whole-function runs ended `error`.

## 4. What this does not cover

- **Most `api` wrappers have no probe**, as at b53758e: only `sk_is_well_formed_*` and `signing_key_*`, plus `keygen_44` up to
  ExpandA.
- **The samplers' wipes have no BINSEC verdict in context.** They have the standalone wipe probes and the object-code reading of
  section 2. `sample_in_ball` with a secret c-tilde is insecure at its accept test, by design.
- **Whole KeyGen has no verdict past ExpandA**, and the `default` whole `pk_from_sk` none past the t0 comparison.
- **Two x86_64 cell profiles only.** `nearcore-exact` zeroize has a code comparison and the sign-bit reading, but no cell. There
  is no thumbv7em, riscv32imac or AArch64 zeroize build.
- **The census.** Sign's own wipes and the `sign_*` wrappers are reached only by the whole-Sign censuses, which were not run.
- Sections 1 and 2 are masked instruction comparisons and readings, not verdicts.

## Files

- `job.sh`, `job.log`: the job and its stdout (home paths replaced by `~`).
- `src-c53ee71.sha256`, `to-7b5485d.patch`, `to-b53758e.patch`, `driver-inputs-this-tree.sha256`: the trees.
- `cmp-cells.py`, `compare-cells.txt`, `compare-code.txt`, `rebuilt-driver-sha256.txt`: section 1.
- `cmp-zeroize.py`, `compare-zeroize.txt`, `sib-wipe.txt`, `post-reads.sh`, `post-reads.log`: section 2.
- `cells/`: the two zeroize cells (`*.summary.txt`, `*.header.txt` with the toolchain, `*.unknowns.txt`, `*.verdicts.tsv`,
  `*.compare-b53758e.txt`).
- `whole/`: the eight whole-function runs, with `*.peak.txt`.
- `calls.txt`, `wipe-code.txt`, `driver-sha256.txt`, `oom-kills.txt`, `oom-containers.txt`: section 3.
- `src-code.json`: the record for `scripts/check-ct-sweep-claim.py`.
