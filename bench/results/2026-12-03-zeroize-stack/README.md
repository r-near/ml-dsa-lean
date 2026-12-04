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
- **new:** the branch at b53758e. The later commit c53ee71 adds `zeroize::optimization_barrier` (an empty `asm!`) before
  each wipe's volatile writes. That puts back the sign-bit wipe of `sample_in_ball`, which LLVM 22 had deleted, plus one
  store in `expand_s_into` (`checkct/results/zeroize-stack-b53758e/`). It was not timed.
- **x86_64 Linux:** AMD EPYC 9B14 (30 cores, 60 threads), shared with other jobs.
  - The run used here had a load average of 11 to 16.
  - Each padding was pinned to one of three physical cores whose hyperthread siblings were idle (`zsab.sh cores 3`: CPUs 18,
    19 and 26).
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

An earlier Linux run, made while BINSEC containers and a Lean build loaded the box (load 47 to 54), had spreads of 40 to
80%, so it resolved nothing. It was discarded and rerun on the same binaries; only the rerun is kept here.

## Results

Generated tables: `summary-linux.md` and `summary-macos.md`. Per-pass TSVs: `linux/` and `macos/`.

### What the branch adds to the `zeroize` build (old-z vs new-z)

| | Linux x86_64 (control ≤ 2.9%) | macOS aarch64 (control 2.3%) |
|---|---|---|
| keygen 44 / 65 / 87 | +2.4% / −0.7% / +0.7%, ~ | +2.9% (slower) / +1.8% / +2.6% |
| pk_from_sk | +2.7% (slower) / −1.0% / +1.8% (slower) | +4.2% / +1.6% / +2.9% |
| signing_key | +5.4% / +3.0% / +5.9%, all slower | +7.5% (slower) / +4.1% / +5.7% |
| sign, deterministic | +0.3% / +0.6% / +1.3%, ~ | +2.7% / +1.4% / +2.4% (slower) |
| sign, hedged | +0.4% / +0.7% / +1.7%, ~ | +2.2% / +1.4% / +2.1% |
| verify (not wrapped) | −0.5% / +0.1% / −0.1%, ~ | +0.4% / +0.1% / −0.1% |

Linux figures are at padding 0; every padding agrees within about 1%. Unmarked macOS cells are "~". The largest added
cost is in `signing_key`, whose clear is the largest (up to 520 KB of stack), at 3 to 8%.
`pk_from_sk` is up to about 4%. Sign changes by under 3%. Verify, which is not wrapped, does not change.

### The default build (old vs new)

No cell resolves on either machine (controls 1.9% and 0.2%). The largest Linux change is −1.2% (`keygen_65`).

### The whole `zeroize` feature on the branch (new vs new-z)

| | Linux x86_64 | macOS aarch64 |
|---|---|---|
| keygen 44 / 65 / 87 | +8.1% / +3.8% / +4.9% | +16.4% / +13.3% / +14.4% |
| pk_from_sk | +12.1% / +7.9% / +7.6% | +24.3% / +21.4% / +18.4% |
| signing_key | +16.2% / +12.4% / +11.4% | +30.9% / +31.2% / +25.0% |
| sign, deterministic | +10.9% / +10.9% / +10.8% | +32.5% / +31.9% / +29.5% |
| sign, hedged | +10.8% / +11.0% / +10.4% | +31.5% / +31.2% / +28.3% |
| verify | ~ | ~ |

Every cell except verify is "slower" on both machines. These numbers are the price of `zeroize` as a whole (the wipes,
the `_into` paths and the stack clear) against the default build. They are not the price of this branch alone; that is
the first table.

## Files

- `zsab.sh`: build, core choice and the interleaved run. Copy this directory into a checkout of the old tree to build it.
- `zsbench/`: `pk_from_sk` and `signing_key` on top of `bench/`'s `measure()`.
- `zs_table.py`: the tables.
- `linux/`, `macos/`: per-pass TSVs, run logs (with the load at each pass) and the rustc versions.
