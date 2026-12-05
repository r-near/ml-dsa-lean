# `-C target-feature=+fma` and ml-dsa-lean 0.3.0 on x86_64

The research report behind the build-flags guidance in README.md and docs/nearcore-integration.md and behind the
2026-12-05 fix to bench/xlib, trimmed to what those documents cite: the source-rewrite prototypes and the profiling attempt
are left out. It was measured on the tree before the fix (bbbaa10), whose harness ran every process in the dirty state
described in section 2a; `fb.sh` and `probe.sh` reproduce that tree's behavior only when run on it.

Research for the question raised in the BENCHMARKS.md pilot: one noisy run showed ML-DSA-65 sign going from about 794 µs
to about 459 µs when the crate was built with `-C target-feature=+fma` alone. Tree: v0.3.0 + BENCHMARKS.md (bbbaa10).
Machine: the build box (AMD EPYC 9B14, Zen 4, KVM guest, 30 cores × 2 threads, 3.40 GHz measured), rustc 1.99.1,
glibc 2.39, gcc 13.3. Everything here is research output; nothing in `src/` is changed.

## Summary

1. **Two effects are mixed together in the pilot's −42%.** Both are real, but only one of them comes from the flag.
   - **About two thirds of the pilot's gap is a CPU state, not code generation.** When the upper halves of the ymm
     registers are "dirty" (AVX code ran and returned without `vzeroupper`), every legacy-SSE (non-VEX) instruction that
     writes an xmm register takes a false dependency on that register's old value. The crate's default build is all
     legacy SSE2, so it runs about 1.4 times slower in that state: ML-DSA-65 sign takes 787 µs instead of 557 µs.
   - **The xbench harness puts every process in that state.** The `--only ours` processes too: building the cell
     list calls aws-lc-rs (`PqdsaKeyPair::from_raw_private_key`), whose ML-DSA AVX2 assembly returns without
     `vzeroupper`. Making that one call lazy keeps the state clean for the whole run, and the unmodified SSE2 build
     then signs in 558 µs. VEX code (`+avx`, so `+fma`) is immune, so the pilot's comparison was "SSE2 in the slow
     state" against "VEX code".
   - **With the state kept clean, `+fma` is −24% on ML-DSA-65 sign** (557.5 → 423.0 µs) and −19% on verify. It is
     exactly `+avx`: the crate's machine code is identical under the two, and it contains no FMA instruction.
     `+sse4.2` alone, still legacy SSE, gets −23%.
2. **Where the clean-state gain comes from:**
   - **SSE4.1:** `pmulld` replaces the 4-instruction SSE2 emulation of a 32-bit lane multiply in the NTT, and
     `pmaxud`/`pminud` replace the `pxor`+`pcmpgtd` emulation of unsigned compares. NTT −25 to −28%.
   - **SSE4.2:** `pcmpgtq` is what lets LLVM vectorize `multiply_ntt` (the pointwise Montgomery product) at all. On SSE2
     and SSE4.1 it stays scalar (`imulq`). `multiply_ntt` goes from 635 to 198 ns, and Sign's A·y from 114 to 45 µs.
   - **AVX (VEX):** three-operand forms remove about 6,200 register-to-register moves, and 256-bit FP-domain logic
     (`vxorps`/`vandnps`/`vorps` on ymm) runs the 4-way Keccak. That adds little for sign (−24% against −23% for
     SSE4.2) and a little more for verify and keygen.
   - **AVX2:** 256-bit integer code, −39% on sign.
   - **BMI1/BMI2 (in nearcore's flags):** `andn` and `rorx` shrink the scalar Keccak-f from 375 to 286 instructions,
     about 7% more on sign.
3. **Recommendation: (a), docs only, plus a harness fix.**
   - Document the flags by measured effect: `x86-64-v3` (or `+avx2`) −46% sign and −47% verify; nearcore's flags −31%
     and −20%; `+fma` is `+avx`.
   - Document the dirty-state effect on SSE2 builds.
   - Fix bench/xlib so that an `--only` process runs no other library's code. BENCHMARKS.md's baseline (SSE2) cells for
     ours and the other portable Rust crates were measured in the slow state.
   - (b) is not worth it: none of three source rewrites made LLVM vectorize `multiply_ntt` on SSE2 (the cause is not
     established). Explicit SSE2 intrinsics might, but they have no Lean model.
   - **Constant time:** the codegen changes are branch-free instruction selection. But no checkct cell covers an
     SSE4 build, and BINSEC cannot lift VEX, so `+fma`, `-v3` and `+avx2` builds have only the partial coverage
     `docs/assurance.md` §4.1 already states.

## 1. Is it real? Measurements

### Method

`fb.sh` is `bench/xlib/xb.sh` with these changes:

- more build variants;
- only `ours` and the `aws-lc-rs` control;
- the core assignment rotated every pass;
- optional extra arms (see below).

What it keeps from xb.sh:

- the interop gate in its own process, then every implementation in its own fresh process
  (`--skip-gate --exclusive --only IMPL`, order shuffled per pass);
- `env -i setarch -R taskset`, each variant on its own idle physical core (its sibling idle at the start), all
  variants at once;
- xbench's contention monitor.

`ftable.py` applies `xtable.py`'s pass filter and acceptance rule:

- **Pass filter:** a pass is dropped when its rounds differ by more than 3% (10% for sign-rng), when the sibling is
  more than 5% busy, or when there is steal time.
- **Resolved:** at least 3 kept passes and a spread of at most 3% (5% for sign-rng).
- **Ratio to the baseline variant:** the median of per-pass ratios, pairing the same pass number (the variants of a
  pass run at the same time on rotated cores). The baseline is `release` for release-profile rows and `ncbase` for the
  `nearcore`-profile rows.
- **When a ratio is shown:** only with at least 3 paired passes, a ratio spread within the same bound, and a change
  larger than both that spread and the control's deviation (|1 − c| + spread of aws-lc-rs keygen/verify, worse of
  the two). Otherwise the cell shows "n/r".

Both runs are 7 passes, and both pass `xtable.py check` (`XTABLE CHECK OK`).

Variants (cargo `release` profile unless noted):

| name | flags |
|---|---|
| release | none (SSE2) |
| sse41 / sse42 / avx / fma / avx2 / avx2fma | `-Ctarget-feature=+sse4.1` / `+sse4.2` / `+avx` / `+fma` / `+avx2` / `+avx2,+fma` |
| v2 / v3 | `-Ctarget-cpu=x86-64-v2` / `x86-64-v3` |
| relnc | nearcore's x86_64 flags (`+sse2,+ssse3,+sse4.1,+sse4.2,+popcnt,+fma,+bmi1,+bmi2,+lzcnt,+movbe,+pclmulqdq`, unwind tables), release profile |
| ncbase / nearcore / nearcore-avx2 | `nearcore` profile (fat LTO, 1 CGU, panic=abort, overflow checks) with no flags / nearcore's flags / nearcore's flags + `+avx,+avx2` (xb.sh's variants) |

`rustc --print cfg` confirms that `+fma` turns on `avx, sse4.2, sse4.1, ssse3, sse3` as well.

### Run r2: upper ymm state clean (the fair comparison), ML-DSA-65, µs (change vs baseline)

Every process ran with `LD_PRELOAD=xinuse_shim.so SHIM_VZU=1`: a `vzeroupper` at every `clock_gettime` call, which is
once per timing round. Section 2 explains why. The shim only clears state and adds one instruction per round.

| op | release | sse41 | sse42 | v2 | avx | **fma** | avx2 | avx2fma | v3 | relnc | ncbase | nearcore | nearcore-avx2 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| keygen | 127.7 | 123.8 (−3%) | 111.2 (−13%) | 122.7 (−4%) | 103.7 (−19%) | **103.8 (−19%)** | 81.6 (−36%) | 81.5 (−36%) | 78.0 (−39%) | 100.7 (−21%) | 147.5 | 117.8 (−20%) | 95.5 (−35%) |
| sign (det) | 557.5 | 518.4 (−7%) | 427.8 (−23%) | 479.8 (−14%) | 422.8 (−24%) | **423.0 (−24%)** | 338.6 (−39%) | 339.3 (−39%) | 302.3 (−46%) | 387.3 (−31%) | 556.2 | 384.5 (−31%) | 305.7 (−45%) |
| sign (hedged) | 539.7 | 501.8 (−7%) | 414.7 (−23%) | 465.0 (−14%) | 409.7 (−24%) | **410.0 (−24%)** | 328.0 (−39%) | 329.0 (−39%) | 293.0 (−46%) | 375.3 (−30%) | 538.8 | 372.8 (−31%) | 296.2 (−45%) |
| sign (fresh rnd) | 558.3 | 515.9 (−8%) | 423.3 (−24%) | 473.2 (−15%) | 418.3 (−25%) | **418.1 (−25%)** | 342.2 (−39%) | 342.3 (−39%) | 303.0 (−46%) | 382.0 (−32%) | 559.8 | 388.4 (−31%) | 308.4 (−45%) |
| verify | 71.5 | 59.9 (−16%) | 60.0 (−16%) | 64.3 (−10%) | 57.7 (−19%) | **57.8 (−19%)** | 38.7 (−46%) | 38.7 (−46%) | 38.0 (−47%) | 57.0 (−20%) | 71.7 | 57.7 (−20%) | 38.2 (−47%) |
| `signing_key` | 66.4 | 60.8 (−8%) | 60.8 (−8%) | 60.7 (−9%) | 57.5 (−13%) | **57.5 (−13%)** | 38.9 (−41%) | 38.9 (−41%) | 38.2 (−42%) | 57.5 (−13%) | 66.0 | 56.2 (−15%) | 37.5 (−43%) |
| `verifying_key` | 50.2 | 46.0 (−8%) | 45.9 (−9%) | 47.4 (−5%) | 43.9 (−12%) | **43.9 (−12%)** | 28.7 (−43%) | 28.8 (−43%) | 28.1 (−44%) | 43.7 (−13%) | 50.6 | 43.8 (−14%) | 27.8 (−45%) |
| sign, prepared (det) | 497.7 | 461.2 (−7%) | 366.0 (−26%) | 418.2 (−16%) | 364.5 (−27%) | **364.8 (−27%)** | 304.6 (−39%) | 304.8 (−39%) | 269.1 (−46%) | 327.7 (−34%) | 492.7 | 324.8 (−34%) | 268.4 (−46%) |
| verify, prepared | 21.5 | 14.1 (−35%) | 14.3 (−33%) | 17.0 (−21%) | 14.4 (−33%) | **14.4 (−33%)** | 11.0 (−49%) | 11.0 (−49%) | 10.5 (−51%) | 13.9 (−35%) | 21.3 | 14.3 (−33%) | 10.9 (−49%) |

How to read the control and the outliers:

- **Every cell is resolved and every change is shown.** No n/r in this table.
- **The control is not exactly flag-invariant.** aws-lc-rs keygen and verify come out 1.000 for v2, about 0.98 for the
  SSE4 rows, 0.96–0.97 for the AVX rows and 0.94–0.95 for AVX2 and nearcore's flags, each with a spread of at most 1.6%.
  aws-lc's own C code follows the target features:
  - across all `aws_lc_0_47_0_*` functions, `+sse4.1` raises its SSE4 instructions from 70 to 175, and `+avx` raises
    its VEX instructions from 113,425 to 115,915;
  - `target-cpu=x86-64-v2` changes neither, which matches v2's 1.000;
  - so the `cc` build maps `-Ctarget-feature` to `-m` flags for aws-lc too, contrary to bench/xlib/README.md's "CMake-built".

  The harness's Rust glue (`tag`, copies) may add to the drift. The acceptance rule counts the deviation as noise,
  which is conservative.
- **v2 is slower than sse42 because of one function.** `target-cpu=x86-64-v2` (−14%) is clearly behind
  `target-feature=+sse4.2` (−23%).
  - 102 of ours' 104 functions are identical between the two binaries once addresses are removed. The exceptions are
    `keccak_f1600` and one `rej_bounded_poly` instance whose symbol differs.
  - In `keccak_f1600`, the x86-64-v2 tuning turns all 29 rotates into `shldq` instead of `rolq`, and the permutation
    takes 666 ns against 356 ns on this Zen 4 (`micro/micro-v2target-1.txt`).
  - Sign and verify spend part of their time in the scalar Keccak (ExpandMask, H), which accounts for the gap.

ML-DSA-44 and 87, the same run (`r2/tables-44-87.md` has every op):

| op | release | sse42 | fma (= avx) | avx2 | v3 | relnc | nearcore (vs ncbase) | nearcore-avx2 (vs ncbase) |
|---|---|---|---|---|---|---|---|---|
| 44 keygen | 67.7 | 57.0 (−16%) | 55.4 (−18%) | 43.8 (−35%) | 42.1 (−38%) | 54.2 (−20%) | 51.6 (−20%) | 40.0 (−38%) |
| 44 sign (det) | 344.8 | 267.1 (−23%) | 270.9 (−21%) | 226.2 (−34%) | 201.9 (−41%) | 240.9 (−30%) | 244.3 (−29%) | 202.2 (−41%) |
| 44 verify | 48.6 | 39.9 (−18%) | 38.5 (−21%) | 25.8 (−47%) | 25.2 (−48%) | 38.0 (−22%) | 38.6 (−21%) | 25.6 (−47%) |
| 87 keygen | 176.4 | 144.7 (−18%) | 140.0 (−21%) | 98.3 (−44%) | 99.7 (−44%) | 137.9 (−22%) | 133.7 (−22%) | 98.2 (−43%) |
| 87 sign (det) | 692.0 | 510.6 (−26%) | 506.1 (−27%) | 404.0 (−42%) | 357.7 (−48%) | 464.0 (−33%) | 465.5 (−32%) | 363.1 (−47%) |
| 87 verify | 114.8 | 99.4 (−13%) | 94.9 (−17%) | 61.2 (−47%) | 60.5 (−47%) | 94.3 (−18%) | 94.7 (−17%) | 60.0 (−48%) |

### Run r1: as xb.sh measures (upper state dirty), ML-DSA-65, µs (change vs baseline)

This is the same binaries and harness without the shim, with a "primed" arm (bottom row: ours in a process that ran
the interop gate first). It is the state BENCHMARKS.md was measured in. ML-DSA-44 and 87 are in `r1/tables-44-87.md`.

| op | release | sse41 | sse42 | v2 | avx | **fma** | avx2 | avx2fma | v3 | relnc | ncbase | nearcore | nearcore-avx2 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| keygen | 166.7 | 158.5 (−5%) | 155.9 (−6%) | 167.7 (n/r) | 103.7 (−38%) | **103.6 (−38%)** | 81.4 (−51%) | 81.3 (−51%) | 78.1 (−53%) | 101.1 (−39%) | 186.4 | 117.5 (−37%) | 95.1 (−49%) |
| sign (det) | 787.4 | 713.4 (−9%) | 692.2 (−12%) | 743.0 (−6%) | 422.5 (−46%) | **422.6 (−46%)** | 349.0 (−56%) | 348.8 (−56%) | 308.7 (−61%) | 386.4 (−51%) | 784.2 | 386.0 (−51%) | 306.9 (−61%) |
| verify | 115.0 | 103.8 (−10%) | 104.2 (−9%) | 108.2 (−6%) | 57.7 (−50%) | **57.7 (−50%)** | 38.8 (−66%) | 38.8 (−66%) | 38.0 (−67%) | 57.0 (−51%) | 114.9 | 57.6 (−50%) | 38.2 (−67%) |
| `signing_key` | 110.5 | 102.7 (−7%) | 102.8 (−7%) | 103.2 (−7%) | 56.7 (−49%) | **56.6 (−49%)** | 38.1 (−66%) | 38.1 (−66%) | 37.8 (−66%) | 56.2 (−49%) | 110.7 | 56.0 (−49%) | 37.8 (−66%) |
| sign (det), primed: µs (× fresh) | 789.1 (1.00) | 714.3 (1.00) | 692.0 (1.00) | 743.2 (1.00) | 422.4 (1.00) | 422.5 (1.00) | 348.9 (1.00) | 343.0 (0.98) | 306.1 (0.99) | 385.5 (1.00) | 784.5 (1.00) | 385.9 (1.00) | 307.4 (1.00) |

The two runs side by side:

- **The SSE builds move a lot between r1 and r2:** release sign is 787 → 557, sse42 692 → 428.
- **The VEX builds do not move:** fma sign is 422.6 → 423.0, avx2 349.0 → 338.6, nearcore 386.0 → 384.5.
- **So the pilot's "794 → 459" was mostly the state.** At v0.3.0 the comparison as the harness makes it is
  787 → 423 (−46%). With the state clean it is 557 → 423 (−24%). The process-state effect is real; the "fma" label on
  it is not.

## 2. Why? Codegen and the CPU state

### 2a. The slow state is dirty upper ymm state, and legacy SSE pays for it

`ssedep.c` is a stand-alone probe (`probe/ssedep.txt`). Its loop repeats `movdqa %xmm0,%xmm1; pmuludq %xmm2,%xmm1`.
Each pair overwrites xmm1, so architecturally the pairs are independent. Cycles per pair:

| state | legacy SSE pair | same with `pshufd` | VEX pair (`vmovdqa`/`vpmuludq` xmm) | dependent `pmuludq` chain |
|---|---|---|---|---|
| fresh process | 0.50 | 0.50 | 0.50 | 3.0 |
| after `vpaddd ymm3` (no `vzeroupper`) | **4.00** | **4.00** | 0.50 | 3.0 |
| after `vpaddd zmm1` (AVX-512, dirty) | **4.1** | **4.1** | 0.50 | 3.0 |
| after `vzeroupper` or `vzeroall` | 0.50 | 0.50 | 0.50 | 3.0 |
| after EVEX writes to ymm16/xmm17 only, after glibc `memcpy`/`memset` 4 KB | 0.50 | 0.50 | 0.50 | 3.0 |

What the probe shows:

- **In the dirty state every legacy-SSE write merges with the register's old upper bits.** Independent pairs become one
  dependency chain, 1 cycle for the merge plus 3 for `pmuludq`.
- **The dirty state persists.** A 20-second run after one dirty instruction stayed slow in all 17,006 slices, with XINUSE
  bit 2 set throughout, so interrupts and context switches preserve it. A 20-second run from a clean start never turned
  dirty by itself.
- **The register file goes unused.** This is why the SSE2 build's NTT, whose loops copy a value and then modify it
  (`movdqa x,y; pxor z,y` ...), loses its parallelism.
- **Probably not only Zen 4.** Intel documents a similar false dependency for SSE code after dirty upper state on Skylake
  and later. That was not measured here.

**What dirties the state in xbench.** The `xinuse_shim.c` LD_PRELOAD shim reads XINUSE (`xgetbv` with ECX=1) at every
`clock_gettime` call (`probe/xinuse-shim.txt`):

- **The bit turns on before the first timed cell.** In a `--skip-gate --exclusive --only ours` process, bit 2 (upper
  ymm0–15 in use) is clear at load (`0xa2`) and is set between clock read #9 and #10. That is after the header and
  before the first `measure` call, while the per-set data and the cell list are built. It is never cleared again.
- **Building the cell list is the only setup that runs C code.** `cells()` builds every library's cached objects even
  for `--only ours`. That includes `aws_lc_rs::signature::PqdsaKeyPair::from_raw_private_key`
  (`bench/xlib/src/libs.rs:520`), which runs aws-lc's ML-DSA `pk_from_sk` (ExpandA, NTT).
- **aws-lc's AVX2 routines skip `vzeroupper`.** A static scan of `xbench-release` finds 28 aws-lc routines that write
  ymm0–15 and return without `vzeroupper`, among them `aws_lc_0_47_0_mldsa_ntt_avx2_asm`, `..._mldsa_invntt_avx2_asm`
  and `..._mlkem_*_avx2_asm`. The same holds for liboqs's `pqcrystals_ml_dsa_*_avx2_ntt_avx`, PQClean's
  `PQCLEAN_MLDSA*_AVX2_ntt_avx` and mldsa-native's `mld_pointwise*_avx2`.
- **It is not libc or the dynamic loader.** A shim wrapping `memcpy`, `memmove`, `memset`, `memchr`, `memrchr`,
  `memcmp`, `bcmp`, `strlen`, `write`, `writev`, `malloc`, `realloc` and `free` saw none of them set the bit
  (`probe/dirty-shim.txt`), and `LD_BIND_NOW=1` changes nothing.
- **Confirmed by removing the call.** With a research patch that builds that one aws-lc-rs key pair on first use
  instead of during cell construction (a research patch, superseded by the 2026-12-05 harness fix), XINUSE stays `0xa2` for the whole run in three
  runs, and ours signs in 557.5–558.0 µs with no `vzeroupper` from the shim (`probe/lazy-awslc.txt`).

**Clearing the state recovers the speed.** Same binary, same process layout, `SHIM_VZU=1` (a `vzeroupper` at every
clock read), ML-DSA-65 ours:

| | keygen | sign (det) | verify |
|---|---|---|---|
| as xb.sh runs it (`probe/xinuse-shim.txt`, two runs) | 167.3–168.0 | 789.1–790.0 | 115.3–115.4 |
| `vzeroupper` per timing round (same file) | 128.3–128.5 | 557.3 | 71.6 |
| no shim action, aws-lc-rs key pair built lazily (`probe/lazy-awslc.txt`, three runs) | 127.9–128.0 | 557.5–558.0 | 71.6–71.9 |

**This also explains the earlier "process state" notes.** In `bench/results/2026-11-06.md`, a process was slower
"fresh" and faster "after mldsa-native AVX2 ran". That is consistent with this mechanism: gcc-compiled AVX2 C ends its
functions with `vzeroupper`, which would clean a state that some earlier code had dirtied. The note's failed priming
experiment (one 256-bit instruction plus `vzeroupper` at start) also fits, if the setup dirtied the state again
afterwards. Neither was re-checked in that binary. The primed arm here (the gate in the process, which ends with
aws-lc calls) is exactly as slow as fresh.

### 2b. Code generation, with the state clean

Instruction statistics of every `ml_dsa_lean` function in the timed binaries are in `codegen/fn-VARIANT.tsv`, from
`codegen.py` (objdump plus rustfilt). Whole crate:

| | release (SSE2) | sse41 | sse42 | avx = fma | avx2 | relnc |
|---|---|---|---|---|---|---|
| instructions | 110,601 | 99,810 | 100,636 | 99,313 | 129,712 | 99,067 |
| `pmulld` / `pmuludq` | 0 / 5,784 | 2,634 / 2,690 | 2,634 / 3,242 | 2,792 / 4,016 | 3,106 / 3,678 | 2,792 / 4,016 |
| `pshufd` + `punpckldq` | 8,027 + 2,990 | 3,155 + 217 | 3,155 + 217 | 3,088 + 303 | 3,634 + 1,255 | 3,088 + 303 |
| `pcmpgtd` (unsigned-compare emulation) / `pminud` | 704 / 0 | 30 / 134 | 24 / 134 | 48 / 134 | 12 / 1,030 | 48 / 134 |
| `pcmpgtq` | 0 | 0 | 104 | 208 | – | – |
| reg-to-reg vector moves | 6,283 | – | 6,148 | 121 | – | – |
| instructions with ymm operands | 0 | 0 | 0 | 14,204 (4,649 `vxorps`/`vandnps`/`vorps`/`vandps`) | yes | yes |
| FMA instructions | 0 | 0 | 0 | **0** | 0 | 0 |

**`+fma` is `+avx` for this crate.** The disassembly of every `ml_dsa_lean` function in `xbench-fma` and `xbench-avx`
is identical once addresses are removed, and neither contains an FMA instruction. The arithmetic is integer, so FMA has
nothing to do. `+fma` matters only because LLVM's `fma` implies `avx`.

**Where each step's gain lands.** The step-level micro benchmark (`bench/src/bin/micro.rs`, release profile, one core,
the same table in `micro/table.md`) puts the gains on these steps, in ns or µs per call:

| step (ML-DSA-65 sign unless noted) | release | sse41 | sse42 | avx | avx2 |
|---|---|---|---|---|---|
| `ntt` (one poly, ns) | 1095 | 783 (0.72) | 799 (0.73) | 786 (0.72) | 534 (0.49) |
| `ntt_inverse` (one poly, ns) | 1160 | 866 (0.75) | 864 (0.75) | 877 (0.76) | 579 (0.50) |
| `multiply_ntt` (one poly, ns) | 635 | 635 (1.00) | **198 (0.31)** | 196 (0.31) | 128 (0.20) |
| `keccak_f1600` (ns) | 356 | 357 | 356 | 356 | 357 |
| A·y matrix-vector (µs) | 114.2 | 109.5 | **45.3** | 54.0 | 23.9 |
| c·s1, NTT⁻¹ / c·s2, NTT⁻¹ (µs) | 46.9 / 55.7 | 39.0 / 46.7 | 27.8 / 33.0 | 35.5 / 42.7 | 17.5 / 21.5 |
| ExpandA, ExpandMask, HighBits, norms (µs) | 75.0, 66.2, 25.0, 39.6 | ~same | ~same | ~same | ~same |
| API sign (det), µs | 560 | 515 | 420 | 418 | 342 |

The micro process was in the clean state. Its API rows agree with r2 within 2%.

What each feature level buys:

- **SSE4.1: `pmulld` and unsigned min/max (NTT −25 to −28%).** `mul_shoup` (`src/field.rs`) needs two 32-bit
  low multiplies per lane (`z*x`, `hi*q`). SSE2 has no 4×32 low multiply, so each becomes 2 `pmuludq` + 2–3 `pshufd`
  + `punpckldq`. `small_reduce`'s `x >= q` is an unsigned compare, which SSE2 emulates with `pxor` (sign flip) +
  `pcmpgtd`, while SSE4.1 uses `pmaxud` + `pcmpeqd`. Butterfly excerpts are in `codegen/ntt-loop-{release,sse41,avx}.s`.
- **SSE4.2: `pcmpgtq` turns on the vectorization of `multiply_ntt`.** In `mul_mont`, LLVM folds
  `small_reduce(mont_reduce(..))` into a compare on the 64-bit value before truncation. With no `pcmpgtq`, the loop
  vectorizer's cost model keeps the loop scalar in the SSE2 and SSE4.1 builds (`imulq`, 0 `pmuludq` in
  `matrix_vector_ntt_into`). With it, the loop becomes `pmuludq`/`pmovzxdq`/`pcmpgtq`. The pointwise product is about
  20% of sign (A·y, c·s1, c·s2, c·t0) and is the largest single item in the clean-state gain.
- **AVX: little more for sign.** VEX brings non-destructive three-operand forms (6,283 → 121 register moves) and 128-bit
  integer ops with no upper-bit merge, so it is immune to section 2a. Through 256-bit `vxorps`/`vandnps`/`vorps` it also
  runs the 4-way Keccak's bitwise steps four lanes at a time. AVX1 has no 256-bit integer ops; the shifts and rotates stay
  128-bit. This gives verify −19% against −16% for SSE4.2, and keygen −19% against −13%.
- **AVX2: the large step.** 256-bit integer NTT, pointwise and 4-way Keccak: −39% sign, −46% verify.
- **Nearcore's extra features: about 7% more on sign.** BMI1/BMI2: `andnq` fuses Keccak χ's `not`+`and`, and `rorxq` is
  a non-destructive rotate, so the scalar Keccak-f goes from 375 to 286 instructions (`movq` 185 → 131). That is relnc
  −31% against fma −24%. Sign spends most of its Keccak time in the scalar sponge (ExpandMask, H), so it gains; verify,
  which uses the 4-way code, does not (−20% against −19%).

## 3. So what? Recommendation

### (a) Docs only, recommended

1. **README "Speed and build flags" and docs/nearcore-integration.md.** Replace the verify-only table with sign, verify
   and keygen for no flags, nearcore's flags, nearcore's + `+avx,+avx2`, and `-C target-cpu=x86-64-v3` (from r2). Then:
   - say that `+fma` is the same code as `+avx`;
   - say that what matters is VEX and, much more, AVX2;
   - keep the existing caveat that an AVX2 binary needs an AVX2 CPU and that the docs do not claim nearcore's feature
     floor implies AVX2.

   On this machine, against no flags with the state clean (ML-DSA-65):

   | flags | sign | verify | keygen |
   |---|---|---|---|
   | nearcore's | −31% | −20% | −20% |
   | `x86-64-v3` | −46% | −47% | −39% |

   **Nearcore already gets the VEX and BMI benefit.** Its flags include `+fma`, hence `+avx`. Only AVX2 is left for it
   to decide.

   **Do not suggest `-C target-cpu=x86-64-v2`.** Its tuning turns Keccak's rotates into `shldq`, which nearly doubles
   the scalar permutation on Zen 4 (−14% sign against −23% for `+sse4.2`). If a non-AVX level is documented at all,
   it should be `-C target-feature=+sse4.2`.
2. **A note on SSE2 builds.** A build with no target features is all legacy-SSE code. In a thread that has run AVX code
   which returns without `vzeroupper`, it runs about 1.4 times slower (ML-DSA-65 sign 557 → 787 µs, verify
   71.5 → 115 µs). The AVX2 assembly of aws-lc (including aws-lc-rs's ML-DSA and ML-KEM), liboqs and PQClean is such
   code. Any `+avx` build (so `+fma`, nearcore's flags, v3) is immune. This is a property of the process, not of the
   input data, so it is not a timing channel on secrets.
3. **BENCHMARKS.md and bench/xlib.**
   - The `release` (SSE2) rows were measured in the dirty state. That applies to ours, RustCrypto, fips204 and
     libcrux-portable, and probably to the SSE2-built portable C as well.
   - A fix that keeps the harness's rules: in `--exclusive` mode, build only the named implementation's cells, so an
     `--only ours` process runs no other library's code. Alternatively, record XINUSE in the TSV.
   - The VEX variants (`nearcore`, `nearcore-avx2`, `v3`) are unaffected; r1 and r2 agree for them within 3%.
   - Re-measuring the `release` rows is needed before quoting them.

   This is a measurement finding, so it is reported here and not fixed.

### (b) A source change for plain SSE2 builds: not pursued

Three rewrites of `mul_mont` and `small_reduce` (sign masks, u64 lanes) all left `multiply_ntt` scalar on SSE2, and
SSE2 intrinsics or clearing the state from the crate would need `unsafe` and a new Lean model. Nothing in `src/` changes.

### Constant time

- **The instruction choices are branch-free.** What changes between the flag sets is branch-free instruction
  selection: `pmulld`; `pmaxud`/`pminud` + `pcmpeqd` instead of `pxor`+`pcmpgtd`; `pcmpgtq` masks; `pblendw`; `pmovzxdq`;
  VEX three-operand forms; 256-bit FP-domain logic. Each is a data operation with the source's mask semantics.
- **No function gains a conditional branch.** Counting `j<cc>` and `cmov` in every `ml_dsa_lean` function:

  | build | conditional jumps | `cmov` |
  |---|---|---|
  | release | 2,992 | 370 |
  | sse41 | 2,972 | 351 |
  | sse42, v2 | 2,972 | 305 |
  | avx | 2,963 | 305 |
  | avx2 | 2,691 | 305 |

  - Where a function's count changes it only falls: 4 functions under SSE4 (the NTT bodies, verify_44 and
    verify_prepared_44), 10 under AVX, 37 under AVX2, which is loop restructuring from wider vectors.
  - This is a count per function, not a proof: it cannot show that a select on a secret value stayed a select. Only
    BINSEC can, and see the coverage below.
- **The dirty-state penalty is not secret-dependent.** It depends on what ran earlier in the thread, not on the data,
  so it is not a timing channel on secrets.
- **Coverage per recommended build:**

  | build | checkct coverage |
  |---|---|
  | `+fma`, `+avx`, nearcore's flags, `x86-64-v3`, `+avx2` | VEX code, which BINSEC 0.11.3 cannot lift. `nearcore-exact` (nearcore's flags, rustc 1.95.0) is the existing cell for nearcore's flags: 49 of 113 probes are `unknown` because of it (`docs/assurance.md` §4.1). The `avx2` and `nearcore-avx2` cells are NTT probes only. `nearcore-exact-novec` covers a different, non-vectorized binary. |
  | `+sse4.1`, `+sse4.2`, `x86-64-v2` | No cell. Probably liftable (non-VEX), untested. |
  | `-v3` and `+fma` alone | No cell of their own. Recommending them in docs would extend the gap `docs/assurance.md` already lists ("constant time ... for builds with AVX2 target features"). |

  Under the project's rule, a newly recommended configuration needs its own cell, which for VEX builds will be mostly
  `unknown` until BINSEC can lift AVX.
- **The nearcore flags are already covered as far as BINSEC allows.** If the docs only describe nearcore's existing
  flags and keep v3/AVX2 as a measured option with the CT caveat, no new cell is implied.

## Unresolved

- **The control's drift is only partly explained.** aws-lc's C follows `-Ctarget-feature` through `cc` (counted), but
  how much each part (its C, the Rust glue) contributes to the 2–6% was not separated.
- **Which aws-lc routine dirties the state** inside `from_raw_private_key` is not pinned down. Its ML-DSA NTT
  (`mldsa_ntt_avx2_asm`) is the likely one; no gdb on the box.
- **No hardware counters.** The KVM guest exposes no PMU (`perf stat`: "cycles not supported"), so the merge
  dependency is shown by timing (4.0 against 0.5 cycles per pair), not by counters. Only this CPU (Zen 4, EPYC 9B14) was
  measured.
- **Toolchain.** rustc 1.99.1 only; nearcore's pinned 1.95.0 was not measured. Earlier rounds found the AVX2 rows within
  1% between the two.
- **The 2026-11-06 notes were not re-run.** The reconciliation with the "process state" findings there is consistent
  but was not re-checked in that binary.
- **BENCHMARKS.md's `release` rows** need a re-run after the harness fix before they are quoted.

## Files

| file | what |
|---|---|
| `fb.sh` | the benchmark runner (xb.sh at bbbaa10 plus variants, core rotation, primed arm, `PRELOAD`) |
| `ftable.py` | cross-variant tables with xtable's acceptance rule |
| `r1/` | run 1 tables (as xb.sh at bbbaa10 measures, with the primed arm): `tables-65.md`, `tables-44-87.md` |
| `r2/` | run 2 TSVs (with the `vzeroupper` shim) and tables |
| `micro.sh`, `mtable.py`, `micro/` | step-level micro benchmark per flag set and its table |
| `codegen.py`, `codegen/` | per-function instruction statistics of the timed binaries; NTT loop excerpts |
| `ssedep.c`, `xinuse_shim.c`, `dirty_shim.c`, `probe.sh`, `probe/` | the dirty-state probe, the XINUSE shim, the libc-wrapper shim, and their raw output (`probe/lazy-awslc.txt`: the lazy-aws-lc confirmation) |

The r1 TSVs and the prototype patches are not in the repository.

Reproduce on the box, from the repository root of bbbaa10 with this directory copied in:

    bash bench/results/2026-12-05-build-flags/research/fb.sh build OUT
    bash bench/results/2026-12-05-build-flags/research/fb.sh run OUT 7
    gcc -O2 -shared -fPIC -o OUT/xinuse_shim.so bench/results/2026-12-05-build-flags/research/xinuse_shim.c -ldl
    NOPRIMED=1 PRELOAD=OUT/xinuse_shim.so bash bench/results/2026-12-05-build-flags/research/fb.sh run OUT2 7    # with the xbench-* binaries copied into OUT2
    python3 -I bench/results/2026-12-05-build-flags/research/ftable.py OUT 65
