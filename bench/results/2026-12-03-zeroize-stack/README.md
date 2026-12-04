# The proved `zeroize` build with stack clearing: timing against main, 2026-12-03

The branch changes what the `zeroize` feature compiles to. Each wipe is an extracted zero assignment followed by
`zeroize::Zeroize::zeroize`, and the KeyGen and `pk_from_sk` intermediates are reached through the `_into` variants. Each
of the 24 secret-handling `api` functions runs an `#[inline(never)]` shim and then clears N bytes of stack with
`zeroize::zeroize_stack::<N>()` (`src/api_cleared.rs`). The default build is unchanged: its Lean extraction is
byte-identical except `Source:` comments.

This directory times both trees, each with and without `zeroize`, using the harness of `bench/`. aws-lc-rs serves as the
control. The cost in stack is in `tools/stack/README.md` ("With the `zeroize` feature"), not here.

## Trees and machines

- **old:** main before the branch (413f29e, v0.2.2). main's `src/` is the same at d6e352d.
- **new:** the branch.
  - Linux: built at the branch head, whose `src/` is that of c53ee71. c53ee71 adds `zeroize::optimization_barrier` (an
    empty `asm!`) between each wipe's assignment and its volatile writes. That puts back the sign-bit wipe of
    `sample_in_ball`, which LLVM 22 had deleted, plus one store in `expand_s_into`
    (`checkct/results/zeroize-stack-b53758e/`).
  - macOS, and the earlier Linux run in `linux/`: b53758e, before the barrier. macOS was not rerun.
  - Every run predates the branch's merge of main's #18 (481ad85), which changes only verify's arithmetic. Verify is not
    wrapped, and both trees here have the verify of before #18.
- **x86_64 Linux:** AMD EPYC 9B14 (30 cores, 60 threads), shared with other jobs.
  - The final run (`linux-final/`) had a load average of 7 to 10. Each padding was pinned to one of three physical cores
    whose hyperthread siblings were idle (`zsab.sh cores 3`: CPUs 9, 13 and 24).
  - The b53758e run (`linux/`) had a load average of 11 to 16, on CPUs 18, 19 and 26.
  - rustc 1.99.1 (58cf8f9c3 2026-10-13), nearcore's release profile, overflow checks on, and nearcore's x86_64 `RUSTFLAGS`.
  - Variants: `nc`, and `nc-z` (the same build with `zeroize`).
- **aarch64 macOS:** Apple M5 Pro, shared with other jobs (load 2.5 to 3.6).
  - rustc 1.98.0, nearcore's profile, overflow checks on, no `RUSTFLAGS`.
  - Variants: `mac` and `mac-z`.

## Method

`zsab.sh build TREE` builds `bench` (bench/) and `zsbench` (this directory: `pk_from_sk` and `signing_key`, in the same
row format) in each variant for one tree. `zsab.sh run` then runs every binary once per pass, rotating the order each pass.

- **Linux:** 10 passes of 7 rounds, at three stack paddings at once (0, 672 and 2752 bytes of environment, ASLR off), one
  per core.
- **macOS:** 12 passes of 5 rounds.

`zs_table.py` (the statistic and verdict rules of `../2026-12-03-zeroize-fix/zab_table.py`, see its docstring) drops a
disturbed pass per cell (its rounds differ by more than 3%). It reports "slower" or "faster" only when the change exceeds
both the spread and the aws-lc-rs control, at least 3 paired passes agree in sign, and on Linux every padding agrees.
Otherwise it reports "~".

An earlier Linux run of the b53758e binaries, made while BINSEC containers and a Lean build loaded the box (load 47
to 54), had spreads of 40 to 80%, so it resolved nothing. It was discarded and rerun on the same binaries; only that rerun
is kept (`linux/`).

## Results

Generated tables: `summary-linux-final.md` (Linux, final source), `summary-linux.md` (Linux, b53758e) and
`summary-macos.md` (macOS, b53758e). Per-pass TSVs: `linux-final/`, `linux/` and `macos/`. The Linux columns below are the
final-source run.

### What the branch adds to the `zeroize` build (old-z vs new-z)

| | Linux x86_64, final source (control ≤ 3.5%) | macOS aarch64, b53758e (control 2.3%) |
|---|---|---|
| keygen 44 / 65 / 87 | +3.2% / −0.0% / +1.8%, ~ | +2.9% (slower) / +1.8% / +2.6% |
| pk_from_sk | +1.2% / −0.3% / +1.8%, ~ | +4.2% / +1.6% / +2.9% |
| signing_key | +4.0% / +4.0% / +6.3%, all slower | +7.5% (slower) / +4.1% / +5.7% |
| sign, deterministic | +2.0% / +1.7% / +3.9%, ~ | +2.7% / +1.4% / +2.4% (slower) |
| sign, hedged | +2.0% / +1.8% / +4.2%, ~ | +2.2% / +1.4% / +2.1% |
| verify (not wrapped) | −0.5% / +0.1% / −0.1%, ~ | +0.4% / +0.1% / −0.1% |

Linux figures are at padding 0. The other paddings agree within about 2%, and the verdicts are the same at all three.
Unmarked macOS cells are "~". The largest added cost is in `signing_key`, whose clear is the largest (up to 520 KB of
stack), at 4 to 8%. The other operations change by under about 4%, which on Linux is within the control. Verify, which is
not wrapped, does not change.

On Linux, against the b53758e run in `linux/`, the final source moves Sign from under 2% to 2 to 4% and `pk_from_sk` from
up to 2.7% to under 2%. The two runs were on different cores at different loads, so this comparison is not paired and
shows no effect of the barrier beyond the run-to-run spread.

### The default build (old vs new)

No cell resolves in either Linux run or on macOS (controls 2.0% Linux final, 0.2% macOS). The largest Linux change is
−1.1% (`keygen_65`).

### The whole `zeroize` feature on the branch (new vs new-z)

| | Linux x86_64, final source | macOS aarch64, b53758e |
|---|---|---|
| keygen 44 / 65 / 87 | +8.7% / +4.6% / +6.2% | +16.4% / +13.3% / +14.4% |
| pk_from_sk | +10.2% / +8.5% / +7.7% | +24.3% / +21.4% / +18.4% |
| signing_key | +14.9% / +13.6% / +11.9% | +30.9% / +31.2% / +25.0% |
| sign, deterministic | +12.9% / +12.5% / +13.7% | +32.5% / +31.9% / +29.5% |
| sign, hedged | +12.8% / +12.4% / +13.1% | +31.5% / +31.2% / +28.3% |
| verify | ~ | ~ |

Every cell except verify is "slower" on both machines. These numbers are the price of `zeroize` as a whole (the wipes,
the `_into` paths and the stack clear) against the default build. They are not the price of this branch alone; that is
the first table.

## Files

- `zsab.sh`: build, core choice and the interleaved run. Copy this directory into a checkout of the old tree to build it.
- `zsbench/`: `pk_from_sk` and `signing_key` on top of `bench/`'s `measure()`.
- `zs_table.py`: the tables.
- `linux-final/`, `linux/`, `macos/`: per-pass TSVs, run logs (with the load at each pass) and the rustc versions.
