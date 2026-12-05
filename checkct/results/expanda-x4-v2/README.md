# BINSEC after the 4-way ExpandA and `small_reduce_barrier` (aa6d889, 8fe32a9)

Constant-time evidence for two changes on top of main's b3a6444, whose `src/` has the code of main's constant-time record
`../zeroize-verify-mont-481ad85/` (481ad85):

- **aa6d889** (a port of fa95c8f, the earlier branch's change on d6e352d): KeyGen (`keygen::keygen_internal`),
  `keygen::pk_from_sk` and `sign::prepare_sk_into` (used by `sign_*` and `signing_key_*`) call the new out-of-line
  `sampling::expand_a_hat_into` (`#[inline(never)]`, a wrapper of the 4-way sampler `expand_a_into_x4`, writing Â into a
  caller-owned matrix) instead of the scalar `sampling::expand_a`. Verify already used the 4-way sampler.
- **8fe32a9 / 6f126d8**: `field::small_reduce_barrier` (`small_reduce` with its mask behind the RISC-V-only `barrier_u32`,
  the identity elsewhere) in `rounding::mod_plus_minus`. Without it, riscv32imac lowered `small_reduce`'s select to a branch
  in `hint_step` / `response` after the 4-way change, and BINSEC lost six verdicts (the earlier branch's
  `checkct/results/expanda-x4/`, section 3).

The build inputs that differ from b3a6444 are `src/field.rs`, `src/keygen.rs`, `src/rounding.rs`, `src/sampling.rs` and
`src/sign.rs` (`to-main.patch`; the barrier alone is `no-barrier.patch`), plus, from 96dfd17 on, `src/api.rs` (doc comments
only, same line count) and `src/api_cleared.rs` (the stack-clearing table re-measured for this source; compiled only with
`ZEROIZE=1`): `to-main-table.patch`. The final source is HEAD f0d1edb (the commits after 96dfd17 change no build input).

**In short.** On every cell of main's record, this source gives **the same verdict as main for every probe, or a better
one**: no `secure` probe became `unknown`, `insecure` or `error`. The one qualification: riscv32imac's positive control
`control_prepared_branch_44` needs the 2 h alone run to report its leak (at 1 h it ends `unknown`; main's found it within the
hour). The only leak site that moved is `whole_keygen_44`'s, inside ExpandA on public ρ (section 3).
- **7 verdicts better at the sweep's 1 h, all on riscv32imac:** `prepare_sk_{44,65,87}`, `vec_power2round_87` and
  `split_vec_power2round_7` go from no verdict to `secure` (five new verdicts, all in checkct/README.md's "Known no-verdict
  probes"), and `split_vec_power2round_{5,6}`, `secure` on main only at 2 h alone, are now `secure` within the hour.
- **The barrier is what keeps riscv32imac's signing loop proved.** With it, `hint_step_*` and `response_*` are `secure`.
  Without it (the 4-way ExpandA alone, the parent's job `expanda-v2-rv`, `riscv-J/`), the same six probes are `unknown`, as on the
  earlier branch. On every other target the barrier compiles to nothing: every function, `.text`, `.rodata` and `.data`
  are identical with and without it (section 2).
- **Expected-insecure probes and sites are main's**: the three positive controls, `rej_bounded_poly_eta2/4` and, in the
  zeroize builds, `expand_s_into_*` and `sample_in_ball_*` (public-outcome rejection samplers), and riscv32imac's
  `ct_lt_mask`. `whole_keygen_44` (insecure on main) now stops in the 4-way sampler instead of the scalar one; it treats
  ρ as secret, and ρ is public (section 3).
- **Gaps** (section 6): the VEX cells (`nearcore-exact`, `avx2`, `nearcore-avx2`) and the AArch64 solver stalls stay
  `unknown` as on main. Every whole-Sign census that ran finds only the public `sample_in_ball` accept test or no verdict, as
  on main (section 4); the x86_64 `nearcore` prepared census was not run (out of memory at 160 GB on the earlier branch), and
  the riscv32imac internal census ran out of memory at 32 GB.

## 1. Method

All of it ran on the build box, on rx snapshots of this checkout (`submits.txt` has HEAD and `git status --short` at each
submit). The scripts are copies of the earlier branch's `checkct/results/expanda-x4/` ones (the method reference for this
change), adapted:

1. **`build-compare.sh`** (job `expanda-v2-C-cmp`) copies the tree (`src`, `checkct`, `Cargo.toml`, `Cargo.lock`) to box
   scratch three times: this tree (`new` at 91d8c31, `fin` at the final source), `main` (`to-main.patch` and
   `to-main-table.patch` reversed: b3a6444's `src/`) and `nob` (`no-barrier.patch` reversed: the 4-way ExpandA without the
   barrier).
   - It checks this tree against `inputs-new.sha256` (40 build inputs: `src/` except `src/api_cleared.rs`, whose hash it
     prints, the manifests and lock files, the driver, the macros, the checkct config, `run-select.sh`, the AArch64 scripts,
     `compare_code.py`, `rust-toolchain.toml`, the Dockerfile; `inputs-new-91d8c31.sha256` is the list before 96dfd17, which
     differs only in `src/api.rs`) and the `main` tree's `src/` against the 481ad85 record
     (`scripts/check-ct-sweep-claim.py --check`: `CT SWEEP CLAIM OK`). Both checks stop the job if they fail.
   - It builds the driver of every cell of the 1d8b5c5 sweep on each tree, as the sweep built them (`run-select.sh` with
     each `PROFILE`, `ZEROIZE=1` for the two zeroize cells, `aarch64.sh` with `NONEON=1`; one 60 s probe so that `OUT=` gets
     the drivers).
   - It compares the drivers per cell with **`cmp-cells.py`** (`checkct/compare_code.py` masking, plus a coarser mask that
     tells displacement-only differences apart): `main` against this tree (`compare/compare-cells.txt`, and
     `compare/compare-cells-final.txt` at the final source), this tree against `nob` (`compare/compare-cells-nob*.txt`), and
     `new` against `fin` (`compare/compare-cells-new-fin.txt`). Each `main` driver is also checked against the SHA-256 that
     `../zeroize-verify-mont-481ad85/rebuilt-driver-sha256.txt` records for 481ad85. **`sections.py`** compares the ELF
     sections (`compare/sections-final.txt`).
   - **`probe-reach.py`** decides which probes to rerun (`compare/probe-reach.txt`, `compare/probe-reach-final.txt`). It
     reads the call graph from the symbol annotations of `llvm-objdump -d` and marks a probe CHANGED if any function it
     reaches differs in masked code (or exists on one side only), SAME otherwise. A SAME probe analyzes the same masked
     instruction streams as on main, so it keeps main's verdict. Displacement-only differences count as CHANGED. Guards: a
     cell with fewer than 100 probe functions or 300 call-graph edges, or a probe with calls but no edges, stops it. Checks
     that it works: `main` → `new` marks every `prepare_sk_*` and `signing_key_*` probe CHANGED in every cell; `new` → `nob`
     marks 82 riscv32imac probes CHANGED (among them `hint_step_*` and `response_*`) and nothing in the other cells
     (`compare/probe-reach-nob*.txt`); on the earlier branch's drivers (d6e352d against fa95c8f) it marks CHANGED every probe that
     branch found changed in the LTO cells, plus others that reach a function differing only in displacements or in code
     that branch set aside as noise (`rust_begin_unwind`, the panic path, in `nearcore`): for example `response_44` in
     `nearcore`, and `hint_step_*` and `response_*` in `nearcore-exact-novec`. That is the conservative side
     (`compare/probe-reach-selftest-fa95c8f.txt`).
2. **`run-cell.sh CELL`** (jobs `expanda-v2-C-1` to `-7`) runs the probes of the cell's line in **`rerun-sets.txt`** with
   the 1d8b5c5 sweep's settings (docs/assurance-history.md, "Round 13 BINSEC sweep"); for the zeroize cells, those of
   `../zeroize-probes-40a875f/job2.sh`. Container `expanda-v2-C-CELL`.
   - A cell's set is its CHANGED probes, without the whole-Sign censuses (section 4), the whole-function probes (run alone,
     as job2.sh ran them), riscv32imac's 27 probes of the parent's job (below), and two CHANGED helper functions that are not probe
     entry points and have no row in main's tables (`probes::secret_poly`, `zeroize_probes::sample_in_ball_fn`; every probe
     that calls them is CHANGED too). The two avx2 cells run only the 26 NTT probes, as in the sweep.
   - It checks the tree against `inputs-new.sha256` first, and afterwards the analyzed ELF against the driver
     `build-compare.sh` built (section 3, last column).
   - It writes the summary, verdict table, unknowns and header, compares the verdicts with main's record
     (`checkct/sweep-compare.py`), and lists the kernel OOM kills of its run window (`journalctl -k -g 'Killed process'`,
     host name replaced with `<box>`).
   - `rerun-CELL:REGEX[:TIMEOUT[:MEM[:JOBS]]]` reruns a few probes alone with `TRACE=1`.
3. **The parent's riscv32imac job `expanda-v2-rv`** (`riscv-J/rv-barrier.log`, `riscv-J/rv-nobarrier.log`): `run-select.sh` with
   `TARGETS=riscv32imac`, `TIMEOUT=3600`, at 6f126d8 (src identical to the final source except `src/api_cleared.rs`, which
   the default build does not compile).
   - This tree: the 27 probes `hint_step(_1)?_{44,65,87}`, `response(_1x1)?_{44,65,87}`, `(split_)?vec_power2round_*`,
     `poly_power2round`, `power2round`; `JOBS=8`, 64 GB. The ELF is `b59cd5ef...`, byte-identical to the `new` driver
     built here (at 6f126d8 `src/api.rs` was still 91d8c31's, so `new` is that source exactly).
   - Without the barrier: the six `hint_step_{44,65,87}`, `response_{44,65,87}`; `JOBS=6`, 48 GB. The ELF is `175fbb2b...`,
     byte-identical to the `nob` driver built here at 91d8c31 (`compare/rebuilt-driver-sha256.txt`). The `nob` driver of the
     final source (`b462b987...`, `compare/rebuilt-driver-sha256-final.txt`) was not compared with it function by function;
     the two sources differ only in `src/api.rs` doc comments, as `new` and `fin` do.
   - `riscv-J/riscv*.log` are the parent's build logs for its object-code scan (each builds one riscv32imac driver and runs
     `field_mul_shoup`): `riscv-main.log`'s driver is main's `70f1560a...` and `riscv.log`'s is the 91d8c31 `nob` one
     (`175fbb2b...`); `riscv-new.log`'s (`a5c66526...`) matches no driver built here, and its tree is not recorded here.
4. **`post.sh`** writes each cell's table for this tree (`cells/CELL.carried.verdicts.tsv`): main's record's row for each
   SAME probe of `compare/probe-reach-final.txt`, the parent's 27 rows for riscv32imac, then this tree's row for each rerun probe
   (the cell's run, then its reruns; later rows replace earlier ones). It compares that table with main's record
   (`cells/CELL.carried.compare.txt`) and, with **`sites.py`**, where each non-secure probe stops (`cells/CELL.sites.txt`:
   `SAME`, `LINES` when only source line numbers moved, or `MOVED`; the non-x86 tables have no site column, so there it
   compares verdicts only).

**Main's record, per cell.** The default-feature cells' verdicts are the 1d8b5c5 sweep's (`../sweep-1d8b5c5/`), carried to
481ad85 by `../sweep-7b5485d/`, `../zeroize-stack-c53ee71/` and `../zeroize-verify-mont-481ad85/`; the zeroize cells and the
whole-function probes are `../zeroize-stack-c53ee71/` (122/11 of 133 and 121/11 of 132). Every `main` driver built here has
the SHA-256 that `../zeroize-verify-mont-481ad85/rebuilt-driver-sha256.txt` records (all 12, `compare/compare-cells*.txt`),
so comparing against `main` isolates this change.

**Which source the verdicts are for.** HEAD moved from 91d8c31 to f0d1edb while the cells ran (96dfd17: `src/api.rs` doc
comments, and the re-measured `src/api_cleared.rs`). So every cell was rebuilt at f0d1edb (`fin`):
- the ten default-build cells: `new` and `fin` are byte-identical in the five LTO cells, and identical in every function
  (and in `.text`, `.rodata` and `.data`) in the 16-CGU cells (`compare/compare-cells-new-fin.txt`,
  `compare/sections-final.txt`). So the cells that analyzed `new` drivers are about the final source's code;
- the two zeroize cells and the whole-function probes waited for the final stack-clearing table (`table.done`) and analyzed the `fin`
  drivers directly. No `new` zeroize driver was built.

## 2. Object code

**b3a6444 (`main`) against the final source** (`compare/compare-cells-final.txt`; the same pattern as on the earlier
branch):

| cell | functions (main / final) | identical | differ in code | differ in displacements only | only in main | only in final |
|---|---|---|---|---|---|---|
| x86_64 `default` | 234 / 227 | 96 | 115 | 0 | 23 | 16 |
| thumbv7em | 239 / 232 | 21 | 109 | 86 | 23 | 16 |
| riscv32imac | 234 / 230 | 11 | 168 | 35 | 20 | 16 |
| x86_64 `nearcore` | 167 / 178 | 134 | 21 | 11 | 1 | 12 |
| x86_64 `nearcore-novec` | 167 / 178 | 141 | 19 | 6 | 1 | 12 |
| x86_64 `nearcore-exact` | 173 / 184 | 111 | 19 | 42 | 1 | 12 |
| x86_64 `nearcore-exact-novec` | 173 / 184 | 114 | 20 | 38 | 1 | 12 |
| x86_64 `avx2` | 233 / 226 | 118 | 83 | 9 | 23 | 16 |
| x86_64 `nearcore-avx2` | 166 / 177 | 125 | 19 | 21 | 1 | 12 |
| AArch64 `NONEON=1` | 234 / 227 | 158 | 51 | 2 | 23 | 16 |
| x86_64 `default`, `ZEROIZE=1` | 305 / 323 | 162 | 109 | 11 | 23 | 41 |
| x86_64 `nearcore-exact-novec`, `ZEROIZE=1` | 238 / 245 | 186 | 25 | 17 | 10 | 17 |

In the LTO cells the code changes stay with `prepare_sk_into`, KeyGen and `pk_from_sk`, the censuses, and `expand_a` →
`expand_a_hat_into`; in the 16-CGU cells the new function changes how the crate is split into codegen units, so code
differs across the crate. `compare/probe-reach-final.txt` turns this into the probes to rerun:

| cell | probe functions | SAME (main's verdict kept) | CHANGED |
|---|---|---|---|
| x86_64 `default` | 116 | 33 | 83 |
| thumbv7em | 116 | 0 | 116 |
| riscv32imac | 117 | 0 | 117 |
| x86_64 `nearcore` | 115 | 63 | 52 |
| x86_64 `nearcore-novec` | 115 | 68 | 47 |
| x86_64 `nearcore-exact` | 115 | 61 | 54 |
| x86_64 `nearcore-exact-novec` | 115 | 61 | 54 |
| x86_64 `avx2` | 115 | 40 | 75 |
| x86_64 `nearcore-avx2` | 114 | 72 | 42 |
| AArch64 `NONEON=1` | 116 | 53 | 63 |
| x86_64 `default`, `ZEROIZE=1` | 140 | 33 | 107 |
| x86_64 `nearcore-exact-novec`, `ZEROIZE=1` | 139 | 93 | 46 |

The probe-function counts include the two censuses, the whole-function probes and the two helpers of section 1.

**The barrier (`fin` against `nob`, `compare/compare-cells-nob-final.txt`, `compare/sections-final.txt`).** The drivers are
not byte-identical in any cell, but:
- **x86_64 (all eight builds, both zeroize builds included), thumbv7em and AArch64:** every function is identical in code,
  and `.text`, `.rodata` and `.data` are identical; only debug info (`.debug_info`, `.debug_line`, `.debug_str`) and the
  symbol tables differ. As intended, `barrier_u32` is RISC-V-only and `small_reduce_barrier` is `small_reduce` elsewhere.
- **riscv32imac:** 140 of 230 functions differ and `.text` differs; `compare/probe-reach-nob-final.txt` marks 82 probes
  CHANGED. That is the barrier doing its job (section 3).

## 3. BINSEC verdicts per cell

BINSEC 0.11.3 and cargo-checkct 85271e5 (checkct/Dockerfile, image `ct-binsec`). Toolchains as `compare/builds*.txt`
records them: nightly-2026-10-06 (LLVM 23.1.3) for every profile except `nearcore-exact*`, 1.95.0 (LLVM 22.1.2,
`RUSTC_BOOTSTRAP=1`) for those. Main's verdict is section 1's record; "this tree" is `cells/CELL.carried.verdicts.tsv`
(main's row for SAME probes, the rerun row otherwise). Probe counts are without the whole-Sign censuses, as in main's
tables, except AArch64, whose table has them.

| cell | rerun (settings) | main: secure / expected insecure / unknown | this tree | verdict changes | sites (`sites.py`) | analyzed ELF |
|---|---|---|---|---|---|---|
| x86_64 `default` | 81 (3600 s, 4 jobs, 32 GB) | 109 / 5 / 0 of 114 | 109 / 5 / 0 | none (69 identical, 45 counts) | 3 SAME, 2 LINES | `ebcead58...` = `new` |
| thumbv7em | 114 (same) | 110 / 4 / 0 of 114 | 110 / 4 / 0 | none (69 identical, 45 counts) | verdicts only | `32d2ae9b...` = `new` |
| riscv32imac | 87 (same) + the parent's 27 (3600 s, 8 jobs, 64 GB) + 1 rerun (7200 s, alone) | 101 / 6 / 7 of 114 | **108 / 6 / 0** | **7: unknown → secure** (below) | verdicts only | `b59cd5ef...` = `new`; rerun `0819604c...` = `fin` |
| x86_64 `nearcore` | 50 (3600 s, 4 jobs, 32 GB) | 108 / 5 / 0 of 113 | 108 / 5 / 0 | none (93 identical, 20 counts) | 3 SAME, 2 LINES | `123fe315...` = built |
| x86_64 `nearcore-novec` | 45 (same) | 108 / 5 / 0 of 113 | 108 / 5 / 0 | none (93 identical, 20 counts) | 3 SAME, 2 LINES | `c09f9964...` = built |
| x86_64 `nearcore-exact` | 52 (600 s, 8 jobs, 8 GB) | 61 / 3 / 49 of 113 | 61 / 3 / 49 | none (95 identical, 18 counts) | 50 SAME, 2 MOVED (below) | `d084dfb2...` = built |
| x86_64 `nearcore-exact-novec` | 52 (same) | 108 / 5 / 0 of 113 | 108 / 5 / 0 | none (93 identical, 20 counts) | 5 SAME | `b123255f...` = built |
| x86_64 `avx2`, NTT probes | 23 (3600 s, 4 jobs, 32 GB) | 3 / 0 / 23 of 26 | 3 / 0 / 23 | none (16 identical, 10 counts) | 23 SAME (VEX cuts) | `8a25a349...` = `new` |
| x86_64 `nearcore-avx2`, NTT probes | 11 (same) | 3 / 0 / 23 of 26 | 3 / 0 / 23 | none (26 identical) | 23 SAME (VEX cuts) | `d2cef646...` = built |
| AArch64 `NONEON=1` | 61 (3600 s, 4 jobs, 32 GB) + the 2 censuses (3600 s, 2 jobs, 32 GB) | 100 / 3 / 13 of 116 (with the 2 censuses) | 100 / 3 / 13 | none (71 identical, 45 counts) | verdicts only | `c601a2d9...` = `new` (`OUT=` copy) |
| x86_64 `default`, `ZEROIZE=1` | 100 (3600 s, 4 jobs, 32 GB) | 122 / 11 / 0 of 133 | 122 / 11 / 0 | none (87 identical, 46 counts) | 8 SAME, 3 LINES | `2d7c16c1...` = `fin` |
| x86_64 `nearcore-exact-novec`, `ZEROIZE=1` | 39 (600 s, 8 jobs, 8 GB) + 4 OOM reruns (600 s, 2 jobs, 16 GB) | 121 / 11 / 0 of 132 | 121 / 11 / 0 | none (109 identical, 23 counts) | 6 SAME, 5 LINES | `04d58072...` = `fin` |

"= `new`" / "= `fin`" / "= built": the analyzed ELF is byte-identical to that driver of `build-compare.sh` (for the LTO
cells, `new` and `fin` are the same bytes). AArch64's `aarch64-inner.sh` prints no ELF hash, so its check is on the `OUT=`
copy. The counts columns compare counts too (instructions, checks); "counts" means the same verdict with different
counts, expected where the code changed. **Totals over the 12 cells: 1,227 probe rows, all with main's verdict or a better
one; 7 better at 1 h (5 of them new verdicts), 0 worse; riscv32imac's `control_prepared_branch_44` row is its 2 h rerun.**

**riscv32imac.**
- **`prepare_sk_{44,65,87}`: unknown → secure** (this tree's 1 h cell): 1,897,828 / 3,478,855 / 5,769,466 instructions, 0
  pending paths, every check passing. On main they end with 1 pending path stuck in `ntt_body_mut` (the "Known
  no-verdict probes" row of checkct/README.md). The earlier branch got the same result at fa95c8f.
- **`vec_power2round_87`, `split_vec_power2round_{5,6,7}`: unknown → secure** in the parent's 1 h run (`riscv-J/rv-barrier.log`;
  `vec_power2round_87`: 299,103 instructions, 0 pending paths). On main `_5` and `_6` needed 2 h alone, and
  `vec_power2round_87` and `split_vec_power2round_7` had no verdict at 1 h, 2 h or longer (the two "Known no-verdict
  probes" rows).
- **`hint_step_*`, `response_*`: secure, as on main**, in the parent's run with the barrier. Without it (`riscv-J/rv-nobarrier.log`,
  same settings): `hint_step_{44,65,87}` and `response_{44,65,87}` all `unknown`, as on the earlier branch, where they
  stalled on a `bltu` that `small_reduce`'s select had become. So the barrier is load-bearing for these six verdicts.
- **`control_prepared_branch_44`: insecure, as on main.** In the 1 h cell it ended `unknown` (1 pending path, 1,861,828
  instructions); alone at 7200 s with `TRACE=1` (`cells/rerun-riscv32imac-2121.*`) it reports its control-flow leak at
  `0x055aea` after 4,233 s (0 pending paths, 1,861,867 instructions). The earlier branch saw the same (4,386 s). The control
  still works; it just needs more than the hour on this code.
- `ct_lt_mask` is insecure as on main (expected on riscv32imac).

**x86_64 `nearcore-exact` (VEX, no verdict expected).** The 49 `unknown` probes are main's 49. 47 stop where they stop on main
(`sites.py` SAME): 46 cut paths at the same VEX instructions, and `prepare_sk_1x1_65`'s solver stall (main's row, SAME). `prepare_sk_44` and `signing_key_44` are MOVED in where they stop, not in
verdict: on main they are cut at `vinsertps` `ntt.rs:110` (82,052 instructions); here they end with 1 pending path at
84,536 instructions, 0 cuts, every check passing. That is the instruction count the earlier branch found at fa95c8f, where a
`TRACE=1` rerun at 600 s stopped at the same count in `ntt::ntt_body_mut` (a solver stall in the NTT, not in
`expand_a_hat_into` or the 4-way Keccak). Not rerun here.

**AArch64.** The 11 `unknown` probes are main's: `compute_t_44` (SAME, main's row), `prepare_sk_{44,65,87}`,
`signing_key_{44,65,87}`, `control_prepared_{branch,index}_44`, `split_prepare_sk_87_{7x1,col}` (rerun, unknown, 1 pending
path each, as main), and the two censuses (unknown, 1 pending path each, as main; section 4).

**The insecure probes are the expected ones, and so are their leak sites.**
- Every cell: the positive controls `control_early_exit_44`, `control_prepared_branch_44`, `control_prepared_index_44`
  (on thumbv7em `control_prepared_branch_44` is `secure`: the control is not valid there, as listed in checkct/README.md;
  on AArch64 the two prepared controls have no verdict, as listed), and `rej_bounded_poly_eta2/4` at
  `sampling.rs:517/520` (LINES: `:504/:507` at 1d8b5c5).
- The zeroize cells: `expand_s_into_*` (LINES) and `sample_in_ball_*` (SAME), as in main's record.
- riscv32imac: `ct_lt_mask`.
- On x86_64 no probe has a leak at any other site (`sites.py`). The thumbv7em, riscv32imac and AArch64 tables have no site
  column, so there only the verdicts are compared: the same probes are insecure as on main.

**Whole-function probes** (`ZEROIZE=1` builds; one container each, `JOBS=1`, 3600 s, 16 GB, `TRACE=1`, as job2.sh ran
them; `cells/whole-*`; no OOM kill in their windows that belongs to them, section 5):

| probe | `default` | `nearcore-exact-novec` | against main (`../zeroize-stack-c53ee71/whole/`) |
|---|---|---|---|
| `whole_pk_from_sk_44` | unknown: cut at `movmskps` in `pk_check::<4, 4>` (`keygen.rs:272`), 0 pending paths, 935,801 instructions | **secure**, 1,163,765 instructions | same verdicts; the cut is main's at `keygen.rs:270` (LINES) |
| `whole_pk_from_sk_65` | unknown: same cut, `pk_check::<6, 5>`, 1,609,252 | **secure**, 1,989,007 | same |
| `whole_pk_from_sk_87` | unknown: same cut, `pk_check::<8, 7>`, 2,549,634 | **secure**, 3,174,402 | same |
| `whole_keygen_44` | insecure: 8 memory-access leaks, all stores at `sampling.rs:104` in `push_candidate` (`cells/*.unknowns.txt` lists each), inlined into the 4-way sampler; the last instruction executed is in `expand_a_hat_into::<4, 4>`; 1 pending path at the timeout, 26,298 instructions | the same 8 leaks, 29,942 instructions | **site MOVED**: main's is the control-flow leak at `sampling.rs:15` (`coeff_from_three_bytes`) in the scalar `expand_a` |

`whole_keygen_44` treats ξ as secret, and KeyGen derives ρ from ξ, so the ExpandA samplers branch on, or index by, values
the probe calls secret but that are public in ML-DSA (ρ is in the public key). The 4-way sampler accepts a candidate
without a branch, by storing it at index `j` and advancing `j` only if `z < q`, so the leak shows up as a store address
instead of a branch. As on main, the analysis does not get past ExpandA in the hour; the rest of KeyGen is covered by its
pieces (`compute_t_*`, `vec_power2round_*`, `expand_s_into_*`, `sample_in_ball_*`), and `pk_from_sk` as a whole is secure
under `nearcore-exact-novec`.

## 4. Whole-Sign censuses

`census_sign_internal_44` and `census_sign_prepared_44` are CHANGED in every cell (they inline `prepare_sk_into`), so
main's census results do not carry over. A census proves nothing; it is there to catch an obvious leak beyond the public
`sample_in_ball` accept test.

| census | main (1d8b5c5; `../sweep-1d8b5c5/`, docs/assurance-history.md "Whole-Sign censuses at 1d8b5c5") | this source (`cells/census-*`, `cells/rerun-*`) |
|---|---|---|
| x86_64 `default`, internal | insecure: only `sample_in_ball`'s accept test (`sampling.rs:36`), 1 pending path, 2,874,206 instructions, 125 GB | **insecure, the same single leak** (`sampling.rs:36`, 0x229fc8, after 17 s), 1 pending path at the timeout, 2,155,819 instructions, 152,536 of 152,537 control-flow checks, 125 GB, no OOM kill |
| x86_64 `default`, prepared | insecure: the same single leak, 1 pending path, 1,557,566 instructions, 160 GB | **insecure, the same single leak** (0x229fc8, after 12 s), 1 pending path, 1,199,906 instructions, 81,928 of 81,929 checks, 125 GB. The one OOM kill in its window (00:23:17) is the riscv32imac census's 32 GB container below, not this one |
| x86_64 `nearcore`, internal | insecure: `sampling.rs:36` only, 2,845,144 instructions, 125 GB | **insecure, the same single leak** (`sampling.rs:36`, 0x20d21b, after 18 s), 1 pending path at the timeout, 2,123,669 instructions, 145,372 of 145,373 checks, 125 GB, no OOM kill |
| x86_64 `nearcore`, prepared | insecure: `sampling.rs:36` only, 1,535,058 instructions, 125 GB | **not run.** On the earlier branch (the same ExpandA change, fa95c8f) it was killed at 125 GB and again alone at 160 GB (`anon-rss` 167.4 GB); the house rule is not to raise the cap again |
| x86_64 `nearcore-exact`, both | unknown: cut at `vinsertps` (`ntt.rs:110`) after 726,927 / 82,072 instructions | unknown: the internal census is now cut at `vextractf128` in `keccak4::round25` (`keccak4.rs:35`) after 8,856 instructions, the prepared one at the same `vinsertps` after 85,688; 0 pending paths, 3600 s, 12 GB. Under these flags (`+fma`, so AVX) the 4-way Keccak compiles to 256-bit VEX code, and the census's setup (`api::keygen_44` on a public seed) runs it first, so the internal census presumably no longer reaches Sign |
| AArch64 `NONEON=1`, both | unknown, 1 pending path (1,288,155 / 269,965 instructions) | unknown, 1 pending path (1,177,386 / 280,824 instructions); 3600 s, 2 jobs, 32 GB, no OOM kill (`cells/rerun-aarch64-noneon-2312.*`, in the AArch64 table of section 3) |
| riscv32imac, internal | not run at 1d8b5c5 (`unknown`, 4 pending paths, at 1 h and 2 h on earlier trees, no memory problem) | **no verdict, `error`**: killed by the kernel at its 32 GB cap after 10 min (`anon-rss` 33.5 GB, 00:23:17; `cells/rerun-riscv32imac-0013.*`). Not rerun with a larger cap: the 125 GB x86_64 censuses held the box, and the parent asked for no reruns of finished jobs. A rerun alone at 125 GB would cost about an hour |
| thumbv7em, both; riscv32imac, prepared; x86_64 `nearcore-exact-novec`, prepared | no verdict: killed at 160 GB | **not run**: "Known no-verdict probes", don't raise the cap again; a split would be needed |
| x86_64 `nearcore-novec`, both; `nearcore-exact-novec`, internal | not run at 1d8b5c5 | **not run**: no result on main to compare with; about an hour each at 125 GB, one at a time |

So, where a census ran on both sides with a result, the only leak found is the public `sample_in_ball` accept test, as on main,
and no census found anything new. As on main, a census stops at the timeout or the cap, not at the end of Sign.

## 5. OOM ledger

Every `error` was checked against the kernel log of its run window (`cells/*.oom-kills.txt`).
- **The four `error` probes of the `nearcore-exact-novec` `ZEROIZE=1` cell** (`hint_step_65`, `hint_step_87`,
  `rej_bounded_poly_eta4`, `expand_s_into_44`) are the four memory-cgroup kills of `binsec` at 21:12:29 (two), 21:12:49 and
  21:14:09 UTC, with anon-rss 1.27 to 1.49 GB each: 8 instances under the cell's shared 8 GB cap. The same happened at
  40a875f and on the earlier branch.
- The same four kills fall in the windows of `nearcore`, AArch64, `default` `ZEROIZE=1` and the `default`
  `whole_pk_from_sk_65` (three) and `_87` (one) probes, which ran at the same time. None of them has an `error`; the kills belong to the
  8 GB container.
- The four were rerun alone (`cells/rerun-x86_64-nearcore-exact-novec-zeroize-2140.*`: 600 s, 2 jobs, 16 GB, `TRACE=1`): no
  kill; `hint_step_65/87` secure, `rej_bounded_poly_eta4` and `expand_s_into_44` insecure, as expected.
- No other kill in any window.

- **The riscv32imac internal census** (`rerun-riscv32imac-0013`): one kill at 00:23:17 at its 32 GB cap (`anon-rss` 33.5 GB),
  its `error` (section 4). The same kill falls in the window of the x86_64 `default` prepared census, which ended with a verdict.
- No kill in the windows of the other censuses (x86_64 `default` internal, x86_64 `nearcore` internal, AArch64).

## 6. What this does not cover

- **No verdict, as on main** (all in checkct/README.md's "Known no-verdict probes" or main's tables): x86_64
  `nearcore-exact` (49 probes; VEX cuts, plus the `prepare_sk_44` / `signing_key_44` stall above), the NTT probes of `avx2`
  and `nearcore-avx2` (23 each, VEX cuts), AArch64 (13 probes with the two censuses, solver stalls), the default-build `whole_pk_from_sk_*` (cut at
  `movmskps` in `pk_check`).
- **riscv32imac `control_prepared_branch_44`** needs 2 h alone to report its leak (above).
- **Censuses** (section 4): the x86_64 `nearcore` prepared census was not run (out of memory at 160 GB on the earlier
  branch); the riscv32imac internal census ended `error` at 32 GB and was not rerun larger; the six censuses that had no
  verdict on main at 160 GB or were not run there were not run.
- **Not covered by any probe, here or on main:** KeyGen for ML-DSA-65/87 and the non-zeroize KeyGen and `pk_from_sk` as
  wholes (their pieces are covered), and Sign as a whole beyond the censuses.
- **The driver, not the shipped crate.** BINSEC analyzes the checkct driver, which `#[path]`-includes `src/` and is built
  with the profiles above; a downstream build with other flags is a different binary (checkct/README.md, "What this does and
  does not show").

## 7. Files

- Scripts: `build-compare.sh`, `cmp-cells.py`, `probe-reach.py`, `sections.py`, `run-cell.sh`, `post.sh`, `sites.py`,
  `fn-diff.py`; the parent's `skip-branches.py`. Inputs: `inputs-new.sha256`, `inputs-new-91d8c31.sha256`, `to-main.patch`,
  `to-main-table.patch`, `no-barrier.patch`, `rerun-sets.txt`.
- `compare/`: the driver comparisons (`compare-cells*.txt`), the probe reach (`probe-reach*.txt`), the build headers
  (`builds*.txt`), the driver hashes (`rebuilt-driver-sha256*.txt`), `sections-final.txt`, `build-oom-kills.txt`. Files
  without `-final` are from the 91d8c31 build (`new`), with `-final` from the final source (`fin`).
- `cells/`: for each cell, rerun, census or whole-function probe `C`: `C.summary.txt` (BINSEC's Summary block, with the ELF
  and script SHA-256), `C.header.txt`, `C.verdicts.tsv`, `C.unknowns.txt` (x86_64), `C.compare.txt` (against main's
  record, rerun probes only), `C.oom-kills.txt`; for each cell also `C.same.txt` (the SAME probes), `C.same.verdicts.tsv`
  (main's rows for them), `C.carried.verdicts.tsv` and `C.carried.compare.txt` (the whole cell, section 3), `C.sites.txt`.
  `riscv-J-barrier.verdicts.tsv` and `riscv-J-nobarrier.verdicts.tsv` are the parent's runs as tables.
- `riscv-J/`: the parent's logs (section 1).
- `submits.txt`: HEAD, `git status --short` and the source hashes at each submit.
- `src-code.json`: the `scripts/check-ct-sweep-claim.py` record of `src/` at f0d1edb (the source every cell above built; `--verify-record` OK).
