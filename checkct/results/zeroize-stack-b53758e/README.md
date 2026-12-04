# Constant-time evidence for the source of b53758e (zeroize wipes and stack-clearing `api` wrappers)

b53758e changed `src/` under `cfg(feature = "zeroize")` in two ways. Every wipe is now an extracted assignment of zeros followed
by a non-extracted `zeroize::Zeroize::zeroize` call (src/wipe.rs, `Shake::wipe` in src/keccak.rs, and the wipes of KeyGen,
`pk_from_sk`, the prepared key and each Sign attempt). And with the feature, each of the 24 secret-handling `api` functions is an
`#[inline(always)]` wrapper (src/api_cleared.rs) that calls src/api.rs's function through an `#[inline(never)]` shim and then
`zeroize::zeroize_stack::<N>()`. The default build changed only in comments and in which lines carry `cfg` attributes. This
directory re-establishes the constant-time evidence for that source in two parts:

1. **Default builds.** For each of the ten default-build cells of the 1d8b5c5 sweep, the driver built from this tree is
   identical, function by function, to the driver built from 7b5485d (section 2). That is an address-masked comparison, not
   a verdict; it carries the sweep's default-build verdicts over to this source.
2. **Zeroize builds.** The two `ZEROIZE=1` x86_64 cells (`default`, `nearcore-exact-novec`) and the whole-function probes of
   `../zeroize-probes-40a875f/` were rerun in full on this source (section 3).

`src-code.json` is the record of `src/` at b53758e for `scripts/check-ct-sweep-claim.py`
(`python3 -I scripts/check-ct-sweep-claim.py --record b53758e677c4768fe731194182a3640819cd08a8 --out checkct/results/zeroize-stack-b53758e/src-code.json`).

Everything ran on the Linux build box on 2026-12-04 (UTC), on a snapshot of 08130f8 (whose `src/`, `Cargo.toml` and `Cargo.lock`
are b53758e's) plus the uncommitted driver change of section 1: `smoke.sh` first (`smoke.log`), then `job.sh` (`job.log`, 02:39 to
04:48). Both checked `src/`, `Cargo.toml` and `Cargo.lock` against `src-b53758e.sha256` (from `git archive b53758e`) before building.
`driver-inputs-this-tree.sha256` lists the driver and macro files of the snapshot.

## 1. The driver change

The driver `#[path]`-includes the crate's modules, and the new source does not compile in a zeroize driver without one more
module: src/encode.rs, keygen.rs, ntt.rs, sampling.rs and sign.rs call `crate::wipe::*`. `checkct/driver/src/main.rs` now
declares, under `cfg(feature = "zeroize")`, the modules as src/lib.rs does with the feature: `wipe` = src/wipe.rs, `api_raw` =
src/api.rs and `api` = src/api_cleared.rs. Without the feature, `api` is src/api.rs as before. No probe of
`../zeroize-probes-40a875f/` needed a change: `compute_t_into`, `vec_power2round_into`, `expand_s_into`, `sample_in_ball`,
`Shake::wipe` and `keygen::pk_from_sk` kept their signatures.

- **The `api` wrappers are probed through the existing probes.** With `api` = src/api_cleared.rs, every probe that enters through
  `api::` runs the shipped wrapper: `extra::sk_is_well_formed_{44,65,87}` and `prepared::signing_key_{44,65,87}` (in both cells),
  and `zeroize_probes::whole_keygen_44`. In both ELFs each of these calls `api::shims::<name>` and then
  `zeroize_stack::<N>` with the N of src/api_cleared.rs: 28,672, 32,768 and 36,864 for `sk_is_well_formed_*`, 204,800, 323,584 and
  520,192 for `signing_key_*`, 98,304 for `keygen_44` (`calls.txt`). So for those six probes the BINSEC verdict covers the shim,
  the black-boxed result and the whole stack clearing (the stack probes of an N-byte frame and the memset of compiler-builtins).
  The other wrappers (`keygen_65/87`, `sign_*`, `sign_internal_*`, `sign_prepared_*`, `sign_internal_prepared_*`,
  `pk_from_sk_*`) have no probe; `census_sign_*` enters through `api::sign_internal_44` and `api::sign_prepared_44` but is
  excluded from the cells, as before.
- **Three probes of src/wipe.rs** (`zeroize_probes.rs`): `wipe_poly`, `wipe_vec_8` and `wipe_hint_8`, on secret buffers.
  `wipe_bytes` has none of its own. In the smoke run (the first version of the probes, `smoke.log`) the ELFs of both profiles
  had functions for `wipe_bytes_8` and `wipe_bytes_66` but none for `zeroize_u8_8` and `zeroize_u8_66`, whose entrypoint
  descriptors remained (`post-reads.log`, section 1): the compiler had merged each pair, which compiles to the same code, and the
  two old probes dropped out of the selection (9 of 10 selected). The `wipe_bytes_*` probes were removed so that the old ones
  stay; the comment in `zeroize_probes.rs` says why.

## 2. Default builds: the code is the one the sweep analyzed

`job.sh` made the 7b5485d tree from this one with `to-7b5485d.patch` (src/, `Cargo.toml`, `Cargo.lock` and checkct/driver back to
7b5485d) and checked it against `../sweep-7b5485d/inputs-7b5485d.sha256` (35 files, OK; no other file under src/, checkct/driver
or checkct/checkct_macros). It then built the driver of all 12 cells of the 1d8b5c5 sweep from both trees, as the 7b5485d job did
(`run-select.sh` with each cell's `PROFILE`, `aarch64.sh` with `NONEON=1`, in the same `ct-binsec` image, nightly-2026-10-06 and
rustc 1.95.0 for `nearcore-exact*`), and compared each pair with `cmp-cells.py` (`compare-cells.txt`; hashes in
`rebuilt-driver-sha256.txt`).

- **The chain to the analyzed ELFs is closed.** For all 12 cells, the driver built from the 7b5485d tree has the SHA-256 that
  `../sweep-7b5485d/rebuilt-driver-sha256.txt` records for the 7b5485d driver, which that directory ties to the ELFs of the 1d8b5c5
  sweep.
- **Default-build cells: every function identical.** On x86_64 `default`, `nearcore`, `nearcore-novec`, `nearcore-exact`,
  `nearcore-exact-novec`, `avx2` and `nearcore-avx2`, thumbv7em, riscv32imac and AArch64 `NONEON=1`, this tree's driver has the
  same functions as the 7b5485d driver (234, 167, 167, 173, 173, 233, 166, 239, 234 and 234), identical after masking, none on one
  side only. No function differs. The files are not byte-identical (the driver sources and src/ changed, so debug info differs).
  `checkct/compare-code.sh` on copies of both trees (default release profile, three targets, built outside docker) gives the same
  (`compare-code.txt`): `COMPARE OK`, 234, 239 and 234 functions. This is a comparison of masked instruction streams, not a
  constant-time verdict.
- **Zeroize cells: the code changed, as expected** (listed in `compare-cells.txt` for the record). x86_64 `default` `ZEROIZE=1`:
  87 of the 247 functions of the 7b5485d driver differ, 4 are gone (`api::keygen_44`, now `api::shims::keygen_44`, and three
  rounding functions, inlined), 60 are added. `nearcore-exact-novec` `ZEROIZE=1`: 59 of 182 differ, 53 added. Section 3 reruns
  both cells.

## 3. Verdicts of the zeroize cells

All on x86_64. The ELF of every run is this tree's zeroize driver of its cell: `f4343286...` for `default` (nightly-2026-10-06,
LLVM 23.1.3) and `600940e1...` for `nearcore-exact-novec` (rustc 1.95.0, LLVM 22.1.2, nearcore's flags, vectorizers off,
`overflow-checks = true`), the same hashes as the drivers built separately in section 2 (`driver-sha256.txt`,
`rebuilt-driver-sha256.txt`).

- **Full cells** (`cells/`): `ONLY=.`, `EXCLUDE='census_sign|whole_'`. `default`: 3600 s, 6 jobs in 48 GB. `nearcore-exact-novec`:
  600 s, 8 jobs in 24 GB (40a875f gave it 8 GB and lost five probes to the cap).

  | cell | probes | secure | insecure | `unknown` / `error` | against `../zeroize-probes-40a875f/` (`cells/*.compare-40a875f.txt`) |
  |---|---|---|---|---|---|
  | `x86_64-default-zeroize` | 133 | 122 | 11 | 0 / 0 | 130 in both: 56 identical in verdict and counts, 74 same verdict with other counts, 0 verdict changes; 3 new |
  | `x86_64-nearcore-exact-novec-zeroize` | 132 | 121 | 11 | 0 / 0 | 129 in both (40a875f's `with-rerun` rows): 99 identical, 30 same verdict with other counts, 0 verdict changes; 3 new |

  The 3 new probes are `wipe_poly`, `wipe_vec_8` and `wipe_hint_8`, secure in both cells. The 11 insecure probes of each cell are
  the expected ones, as at 40a875f: the rejection samplers `rej_bounded_poly_eta2/4`, the positive controls
  `control_early_exit_44`, `control_prepared_branch_44` and `control_prepared_index_44`, `expand_s_into_{44,65,87}` and
  `sample_in_ball_{44,65,87}` (`cells/*.unknowns.txt` lists each leak). The changed counts follow from the changed code of
  section 2. `sk_is_well_formed_*` and `signing_key_*` now include the wrapper and its `zeroize_stack` (for example
  `signing_key_87` under `default`: 3,184,428 instructions, against 3,102,572 at 40a875f, every check passing).
- **Whole-function probes** (`whole/`): each alone in its own container, `TRACE=1`, 3600 s, 12 GB cap.

  | probe | `default` `ZEROIZE=1` | `nearcore-exact-novec` `ZEROIZE=1` |
  |---|---|---|
  | `whole_pk_from_sk_{44,65,87}` | **unknown**, as at 40a875f: cut at `movmskps` (`keygen.rs:270`, the vectorized `vec_diff(&t0_new, &dec.t0) == 0` of `pk_check`), which BINSEC cannot lift; 0 pending paths and every check before it passes (1.29M, 2.23M, 3.78M instructions) | **secure** (1.25M, 2.09M, 3.47M instructions) |
  | `whole_keygen_44` | insecure at `sampling.rs:15` only (`z < q` of `coeff_from_three_bytes` in `expand_a::<4, 4>`), as at 40a875f | the same |

  Each `whole/*.compare-40a875f.txt` shows the same verdict with other counts. `whole_pk_from_sk_*` calls `keygen::pk_from_sk`,
  not the `api` wrapper (as at 40a875f). `whole_keygen_44` runs the wrapper, but its rho comes out of H(xi), so BINSEC sees it as
  secret and stops at ExpandA's first accept test, long before the wrapper's `zeroize_stack`. The cgroup `memory.peak` of each
  one-probe container (`whole/*.peak.txt`, including the driver build) was 1,754 to 3,118 MiB.

**Where KeyGen and `pk_from_sk` run the probed functions** (`calls.txt`). Under `nearcore-exact-novec`, `api::shims::keygen_44`
and the whole `pk_from_sk` probes call the same out-of-line `compute_t_into::<K, L>` and `vec_power2round_into::<K>` that the
`compute_t_into_*` and `vec_power2round_into_*` probes call. Under `default`, `keygen_internal::<4, 4>` and `pk_from_sk::<K, L>`
call the out-of-line `compute_t_into`, and `vec_power2round_into` is inlined into them (at 40a875f only into the `<4, 4>` ones),
so its probe covers the same source in another inlining context.

**The samplers' wipes in context** (`wipe-code.txt`, `../zeroize-probes-40a875f/wipe-code.sh` with this source's loop lines). As
at 40a875f, BINSEC stops `sample_in_ball` and `expand_s_into` at their first rejection test, so their wipes have no verdict in
context. Read from the object code instead: in the `default` ELF, the end of `sample_in_ball` is 26 `movq $0x0` to the sponge's
25 lanes and position and 8 `movb $0x0` to the sign bits `s` (0x8 to 0xf(%rsp)), then the epilogue, as at 40a875f;
`rej_bounded_poly` ends with the sponge's 26 stores in both ELFs. These are straight-line stores at fixed stack offsets, with no
branch and no address computed from data. The extracted assignment of zeros does not appear as separate code: the compiler
dropped it as a dead store before the volatile writes. `expand_s_into::<4, 4>` has 66 `movb $0x0` (the seed) in both ELFs
(`post-reads.log`, section 2; laid out before its last loop instruction, so outside the `wipe-code.txt` window); `<6, 5>` and
`<8, 7>` are inlined into their probes in both ELFs.

**Finding (zeroize coverage, not constant time): under rustc 1.95.0, `sample_in_ball` does not wipe its sign bits.** In the
`nearcore-exact-novec` ELF (the cause and the other builds follow below). In
that ELF (`600940e1...`, rustc 1.95.0), `sample_in_ball` ends with the sponge's 26 `movq $0x0` and nothing else. No store to `s`
(the 8 sign bytes at 0x8 to 0xf(%rsp)) follows the load of `s` into a register after the first squeeze, anywhere in the function,
through %rsp or any other register. `sib-recheck.log` rebuilds that driver (same ELF hash) and disassembles the function in full
(152 instructions): the only zero store to 0x8(%rsp) is the `movq $0x0` that initializes `s` before the first squeeze. The
function loads four frame addresses into registers, `lea 0x10(%rsp)` into %rdi and %r15 (the sponge state, %r15 =
%rsp+0x10) and `lea 0x8(%rsp)`/`lea 0x7(%rsp)` into %rsi (`s` and `j`). All four are only arguments of `keccak_f1600` or
`Shake::squeeze`, and no instruction of the function stores through them. The loop exits to 25dbc0, and from there the
function runs 26 `movq $0x0` to 0x10 to 0xd8(%rsp) (the 25 lanes and the position slot 0xd8, all through %rsp), then `add
$0xe8,%rsp`, the pops and `ret`. `post-reads.log` agrees: section 3 lists every direct stack access in both ELFs, with this
tail added at its end, and section 2 counts 1 `movb $0x0`, the `let mut j = [0u8; 1]` of the loop, against 8 more in the
`default` ELF. The 40a875f ELF of the same profile
had the 8 `movb $0x0` to `s` (`../zeroize-probes-40a875f/job1/wipe-code.txt`), built by the same toolchain and flags (the
7b5485d drivers rebuilt by both jobs have the recorded hashes).

**Cause: an LLVM 22 dead-store elimination that drops volatile stores, triggered by `wipe_bytes`.** Between 40a875f and b53758e,
`s.zeroize()` became `crate::wipe::wipe_bytes(&mut s)`, which first assigns `*x = [0u8; N]` (the extracted, proved part) and
then runs zeroize's volatile writes. For N = 8 the assignment is a single `store i64 0`, and the LLVM of rustc 1.95.0 (22.1.2)
then deletes the 8 `store volatile i8 0` that follow it. The evidence:
- `sib-cause.log` rebuilds the `nearcore-exact-novec` driver with a plain `cargo build` (same ELF, `600940e1...`, so the
  build is the one cargo-checkct runs), then with `-C save-temps` (same ELF) and disassembles each saved bitcode file with
  the `llvm-dis` of that toolchain. `wipe_bytes` is not a separate symbol in any optimized module (the two `wipe_bytes`
  definitions of the unoptimized module are the driver's own probe helpers, `zeroize_probes::wipe_bytes::<8>` and `<66>`).
  In the unoptimized IR, `sample_in_ball` calls `Shake::wipe` and zeroize's `IterMut::zeroize` (the inlined body of
  `crate::wipe::wipe_bytes`, after `memset(%25, 0, 8)` for the assignment) on `s`, an `alloca [8 x i8]` that `squeeze`
  writes through a pointer argument; no other copy of `s` exists. After the per-crate pipeline (`.rcgu.bc`) the function
  has 26 `store volatile i64` (the sponge) and no `store volatile i8`.
- The same build with `-C llvm-args=-print-changed -C llvm-args=-filter-print-funcs=<sample_in_ball>` follows the function
  pass by pass: once zeroize's loop is unrolled the function has 8 `store volatile i8 0` to `s` (dump 28, after SROAPass,
  through dump 35, after MemCpyOptPass), and the DSEPass dump (36) has none. (`sib-cause.log` prints a diff at dump 17 to
  18, where its count first falls; that is a loop pass that prints only the loop, not a deletion.) `sib-cause-dse.log`
  diffs dumps 35 and 36: DSEPass deletes exactly the `store i64 0, ptr %7` of the assignment and the 8
  `store volatile i8 0, ptr %7..%69` after it, all in the exit block before `lifetime.end(%7)` and `ret`; the 26 volatile
  stores to the sponge (`%8`) stay.
- `sib-cause-opt.sh`/`.log` reduces this to 12 small functions run through `opt -passes=dse` and `opt -passes='default<O3>'`.
  With LLVM 22.1.2 (rustc 1.95.0), DSE deletes the volatile byte stores whenever a plain `store i64` to the same 8 bytes
  precedes them, whatever the stored value (`store i64 1` too), whether or not the pointer escapes, with or without
  `lifetime.end`, and with zeroize's `optimization_barrier` placed after them. It keeps them with no preceding plain store
  (as at 40a875f), with a `memset` as the preceding store (the shape of every other wipe, all at least 32 bytes), and with an
  asm between the plain store and the volatile ones (`core::hint::black_box` or `zeroize::optimization_barrier`). With LLVM
  23.1.3 (nightly-2026-10-06, the checkct default) DSE keeps them in every variant. The pattern fits DSE merging a later
  partly overlapping constant store into an earlier one without checking that the later store is volatile. LLVM 22.1.2 is
  then at fault (a volatile store must not be removed). Our `wipe_bytes` is the trigger, because it puts a plain store of
  at most 8 bytes before the volatile writes. zeroize and the driver are not involved.

**Which builds wipe `s`.** `default` zeroize (nightly-2026-10-06, LLVM 23.1.3, ELF `f4343286...`): yes, the 8 `movb $0x0` after
the sponge's 26 stores. `nearcore-exact` zeroize, vectorizers on, the shipped nearcore configuration (rustc 1.95.0, ELF
`6844054e...`): no, the same tail as `nearcore-exact-novec`. `nearcore-exact-novec` zeroize (rustc 1.95.0, `600940e1...`): no
(`sib-cause.log`, section 2). `s` is the only byte buffer of at most 8 bytes the crate wipes. The others (32 to 1,536 bytes)
are assigned through `memset`, which the reproducer shows is not affected, and the fix trial below changes no other wipe.

**Proposed fix (not applied; `src/` is not changed here).** In `src/wipe.rs`, put zeroize's barrier between the assignment and
the volatile writes:

```rust
pub(crate) fn wipe_bytes<const N: usize>(x: &mut [u8; N]) {
    *x = [0u8; N];
    #[cfg(not(miri))]
    {
        zeroize::optimization_barrier(x);
        zeroize::Zeroize::zeroize(x);
    }
}
```

The barrier is an asm that reads `x`, so the assignment must be in memory before it and the volatile writes cannot be merged
into it (reproducer variant H). It is under `cfg(not(miri))`, outside the extraction, so the proved model does not change.
`sib-cause-fix.sh`/`.log` builds the `nearcore-exact` and `nearcore-exact-novec` zeroize drivers with and without the patch.
With it, `sample_in_ball` gains 9 zero stores in both (30 to 39): the assignment's `movq $0x0,0x8(%rsp)` and the 8 `movb $0x0`
to 0x8 to 0xf(%rsp) after the sponge's 26. The only other changes are one more zero store in `expand_s_into::<4, 4>` and in the
`expand_s_into_65`/`_87` probes (the 66-byte seed, whose 66 `movb` were already there). A missing store of a constant cannot
create a constant-time leak, so no verdict here changes. What it means for the wipe: in the rustc 1.95.0 builds, the sign bits
(derived from c-tilde, secret for a rejected attempt) are not wiped by `sample_in_ball`. Whether a later clearing (an `api`
wrapper's `zeroize_stack`) overwrites them was not checked.

**Memory and OOM kills.** The kernel log of the job's window (`oom-kills.txt`, host name removed) shows six `binsec` kills
between 03:20 and 03:22. All six were in the memory cgroup of another job's container (`post-reads.log`, section 4: the
`oom_memcg` of each kill, matched to docker's start event of that container), not in this job's. No probe of this job ended
`error` (a killed BINSEC instance reports `error`).

## 4. What this does not cover

- **Most `api` wrappers have no probe**: only those of `sk_is_well_formed_*` and `signing_key_*` (and `keygen_44`, up to
  ExpandA). The wrapper code is the same macro for all 24 (shim call, `black_box(&mut r)`, `zeroize_stack::<N>`), but a verdict
  covers the binary it ran on.
- **The samplers' wipes have no BINSEC verdict in context**, only the standalone `shake_wipe`, `zeroize_u8_*`, `wipe_poly`,
  `wipe_vec_8` and `wipe_hint_8` probes and the object-code reading above. `sample_in_ball` with a secret c-tilde is insecure at
  its accept test, by design (see `../zeroize-probes-40a875f/README.md`, section 4).
- **Whole KeyGen has no verdict past ExpandA**, and the `default` whole `pk_from_sk` none past the t0 comparison.
- **Two x86_64 profiles only**, as in the sweep's zeroize cells. No thumbv7em, riscv32imac or AArch64 zeroize build.
- **The census.** `sig_encode::<4, 4>`, `sign_prepared_internal::<4, 4>`, Sign's own wipes and the `sign_*` wrappers are reached
  only by the whole-Sign censuses, which were not run.
- Section 2 is a masked instruction comparison, not a verdict.

## Files

- `smoke.sh`, `smoke.log`: the visible builds of the zeroize driver under both toolchains, and nine probes on the first version of
  the driver change (with `wipe_bytes_8/66`).
- `job.sh`, `job.log`: the job and its stdout (home paths replaced by `~`).
- `src-b53758e.sha256`, `to-7b5485d.patch`, `driver-inputs-this-tree.sha256`: the trees.
- `cmp-cells.py` (adapted from `../zeroize-probes-40a875f/`), `compare-cells.txt`, `compare-code.txt`, `rebuilt-driver-sha256.txt`:
  section 2.
- `cells/`: the two zeroize cells (`*.summary.txt`, `*.header.txt` with the toolchain, `*.unknowns.txt`, `*.verdicts.tsv`,
  `*.compare-40a875f.txt`).
- `whole/`: the eight whole-function runs, with `*.peak.txt`.
- `calls.txt`, `wipe-code.txt`, `driver-sha256.txt`, `oom-kills.txt`: section 3.
- `post-reads.sh`, `post-reads.log`: readings run after both jobs on the ELFs they left on the box and on the kernel log (the
  merged smoke probes, the zero stores and stack accesses of the samplers, the container of each OOM kill).
- `sib-recheck.sh`, `sib-recheck.log`: the `nearcore-exact-novec` zeroize driver rebuilt (same hash as the job's) and its
  `sample_in_ball` disassembled in full, with the frame addresses it loads into registers and every zero store (section 3).
- `sib-cause.sh`, `sib-cause.log`, `sib-cause-dse.sh`, `sib-cause-dse.log`, `sib-cause-opt.sh`, `sib-cause-opt.log`,
  `sib-cause-fix.sh`, `sib-cause-fix.log`: the cause of the missing wipe of `s` (section 3). The scripts read and write only
  the box's scratch directory, and the IR files stay there.
- `src-code.json`: the record for `scripts/check-ct-sweep-claim.py`.
