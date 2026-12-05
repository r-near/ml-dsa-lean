# tools/stack/clear: the stack-clearing bound table of the `zeroize` feature

With the `zeroize` feature, each of the 24 `api` functions that handle secret data is an `#[inline(always)]` wrapper
(`src/api_cleared.rs`) around an `#[inline(never)]` shim. The shim calls the function of `src/api.rs`. The wrapper
then passes the result to `black_box` by mutable reference and calls `zeroize::zeroize_stack::<N>()` at the caller's stack
pointer. Its zeroed frame of N bytes overlays every frame the call left below that pointer.

N must cover the call's stack depth. The depth is not a property of the source. With the same toolchain and profile it
changes with codegen units, LTO and what else is linked. `sign_87` at opt-level 1, for example, uses 202 KB with one codegen
unit and 235 KB with eight or more (x86_64 Linux, rustc 1.99.1, `depths.tsv`). It is 206 KB in release and 273 KB at
opt-level z. So N is the deepest depth measured over a matrix of builds, plus a margin, and every check below tests the
table against builds.

The property, with what is excluded, is stated in `docs/assurance.md` section 5.

## The table

N_f = bound_f + MARGIN (16 KiB), with bound_f = max over the measured builds of depth_f, plus 192 bytes (the 128-byte x86_64
red zone and 64 bytes of clearing-frame header), rounded up to 4 KiB. The cleared call peaks at about N_f + 8 bytes below
the caller's frame. `bounds.md` lists, for each function, the deepest build, the shallowest, the bound and N. It is generated
from `depths.tsv` (1,968 measurements of 82 builds), and the table in `src/api_cleared.rs` is generated with it.

| file | what |
|---|---|
| `depths.tsv` | Every measured depth: method (`painted` or `walked`), target, build cell, toolchain, function, bytes |
| `bounds.md` | The derived table and the list of builds (generated) |
| `derive-bounds.py` | `--update LOG...` merges the rows of sweep, static or lone logs into `depths.tsv`; `--write` regenerates the table in `src/api_cleared.rs` and `bounds.md`; `--check` (PR CI) fails unless both are what `--write` would produce |
| `inventory.py` | PR CI. Every `pub fn` of `src/api.rs` is wrapped or re-exported as public-only, as classified there. Signatures match, every key type is re-exported, and the wrapper and shim bodies are exactly the expected text (no added computation) |
| `sweep.sh` | Painted depth and residue (`tests/zeroize_stack.rs`) for each build cell: dev, opt-level 1 and release over codegen units 1 to 256, incremental, opt-level 0 without debug assertions, thin and fat LTO, opt-level s and z, x86-64-v3, nearcore's release profile (1.95.0, overflow checks, fat LTO, its x86_64 flags, with and without AVX2), and the walk's nightly. Linux and macOS. `CELLS=` picks cells |
| `static-bound.sh` | Linux. Builds `tools/stack/stackbin` with `--features zeroize` in release, fat LTO, o1, dev and o0nd, for x86_64-unknown-linux-gnu and aarch64-unknown-none. It walks each binary from the shims and runs `check-bound.py`. It also prints the code of `stk_sk_is_well_formed_44` around the clearing call |
| `lone.sh` | Linux. 48 fat-LTO binaries that link one wrapper each (24 functions, 2 targets), walked and checked the same way |
| `check-bound.py` | The static check for one walked binary. Each `zeroize_stack::<N>` frame is at least N bytes, N ≥ walked depth + red zone + 64 + MARGIN, and the walk is sound (no function without a frame size, no indirect call, no recursion, no cycle) |
| `table.py` | Reads the table the way the crate computes it (shared by the three Python tools) |

The walker is `tools/stack/walker`. `WALKER_ROOTS` overrides its roots, and `--arch aarch64` reads AArch64 disassembly.

## The checks and where they run

| check | what fails it | where |
|---|---|---|
| `tests/zeroize_stack.rs` via `scripts/ci.sh` step `test-stack-clear` (cells dev, o1, o1-all, o0nd, release, release-fat) | any nonzero byte left in the region the uncleared call used, below its top 64 bytes, after the cleared call; or slack N − (depth + 128 + 64) below MARGIN, a build deeper than the envelope | PR CI, Linux x86_64 and macOS arm64 |
| step `nearcore-test-stack-clear` (cells nearcore, nearcore-avx2) | the same, in nearcore's release profile on 1.95.0 | PR CI, Linux |
| step `stack-clear-inventory` | inventory.py or derive-bounds.py --check | PR CI (repo-checks) |
| steps `stack-clear-static`, `stack-clear-lone`, `stack-clear-sweep` | check-bound.py in any walked binary; a residue or envelope failure in any sweep cell | weekly and manual, `.github/workflows/stack-clear.yml` (only with `--only` in `scripts/ci.sh`) |

The residue scan needs no list of secrets. It paints the window with zeros, calls the wrapper and reads the window back, so
every nonzero byte is something the call left behind. The region is the painted depth of the uncleared shim in the same build,
plus the red zone.

## Updating the table

When a check reports `FAIL-ENVELOPE` or `BOUND FAIL` for a build that should be covered, run that build's script and merge
its log. Regenerate the table and commit `depths.tsv`, `bounds.md` and `src/api_cleared.rs`. The table is in `src/`, so this
also changes the extraction input digest: rerun `scripts/extract.py`. `lean/Impl` stays byte-identical, because the default
build does not compile `src/api_cleared.rs`.

    bash tools/stack/clear/sweep.sh 2>&1 | tee sweep.log            # Linux or macOS
    bash tools/stack/clear/static-bound.sh 2>&1 | tee static.log    # Linux
    bash tools/stack/clear/lone.sh 2>&1 | tee lone.log              # Linux
    python3 -I tools/stack/clear/derive-bounds.py --update sweep.log static.log lone.log --write

Then rerun the checks with the new table. `--update` keeps, for each build and function, the deeper of the old and the new
depth, so the table only grows and slack stays at least MARGIN for every build in `depths.tsv`. After a change to `src/` that
moves stack use, start from an empty `depths.tsv` (its two header lines) and measure every build again, or the table keeps
the depths of code that no longer exists. The current table was measured that way on 2026-12-04, after the 4-way ExpandA in
KeyGen, `pk_from_sk` and Sign's key half: every build with the previous table (pass 1), the table derived from that, then
every build again with the new table (pass 2), merged the same way, which left the table unchanged. A painted depth can
move with the table alone (aarch64 macOS `sign_87` at opt-level z: 273,359 bytes in pass 1, 207,808 in pass 2, with the table
the only difference; not traced further); `depths.tsv` keeps the deeper. The logs are in `logs/` (`sweep-*-pass1.log`,
`sweep-*-pass2.log`, `static-linux-pass*.log`, `lone-linux-pass*.log`).
