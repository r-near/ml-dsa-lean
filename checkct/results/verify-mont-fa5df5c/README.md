# Constant-time evidence at fa5df5c (verify's one Montgomery reduction per coefficient)

Not a sweep. fa5df5c changes the code of two files of `src/`, both on verify's path only: `src/verify_arith.rs`
(`mac_row_pub` becomes `mac_row_mont_pub`, which drops the second Montgomery reduction, and `ntt_inverse_pub` becomes
`ntt_inverse_mont_pub`, whose final factor is 2²⁴ mod q instead of 256⁻¹) and `src/verify.rs` (the two calls). Verify handles
only public data and has no probes. KeyGen and Sign do not reach the changed code: `verify_arith` is used only by `verify.rs`,
and the changed lines of `verify.rs` are in `verify_core`, which only verify calls (`keygen::pk_check`, behind `pk_from_sk`, uses
`verify::prefix_eq`, which did not change). The checkct driver compiles both files (`#[path]` in
`checkct/driver/src/main.rs`), so this directory shows that the change leaves the object code of every cell unchanged. Every
other file of `src/` has, comments and whitespace aside, the code of the 7b5485d evidence (`../sweep-7b5485d/`). The record
`src-code.json` here differs from `../sweep-7b5485d/src-code.json` only in the commit, the combined digest and the digests of
those two files.

Everything ran in one job (`job.sh`, stdout in `job.log`) on the Linux build box on 2026-12-04, on a snapshot of fa5df5c plus
this directory.

## What the job did

1. Copied `src/`, `checkct/`, `Cargo.toml` and `Cargo.lock` to a new tree and an old one, and made the old one d6e352d's
   (`origin/main` before the change) with `to-main.patch`, which reverses the change to the two files. `diff -rq` of the two
   copies names only `src/verify.rs` and `src/verify_arith.rs` (the log prints the scratch directory as `$S`; the run
   printed its absolute path). `scripts/check-ct-sweep-claim.py --check` passed for the old `src/` against
   `../sweep-7b5485d/src-code.json` and for the new one against `src-code.json` here.
2. Built the driver of every cell of the 1d8b5c5 sweep on both trees, as `../sweep-7b5485d/job.sh` did: `run-select.sh` with
   each `PROFILE`, `ZEROIZE=1` for the two zeroize cells, `aarch64.sh` with `NONEON=1`, in the `ct-binsec` image, running
   one probe (`ct_select`) for 60 s so that `OUT=` gets the driver. The toolchain lines of every build are in `builds.txt`:
   nightly-2026-10-06 (LLVM 23.1.3), and rustc 1.95.0 (LLVM 22.1.2) for `nearcore-exact*`, as in the sweep.
3. Compared the drivers per cell with `cmp-cells.py` (a copy of `../sweep-7b5485d/cmp-cells.py` without the check against the
   1d8b5c5 hashes, which these drivers cannot have: the driver now holds the zeroize probes of `../zeroize-probes-40a875f/`).

## Result

**All 12 cells are byte-identical** (`compare-cells.txt`, `rebuilt-driver-sha256.txt`): x86_64 `default`, `nearcore`,
`nearcore-novec`, `nearcore-exact`, `nearcore-exact-novec`, `avx2` and `nearcore-avx2`, thumbv7em, riscv32imac, AArch64
`NONEON=1`, and the `ZEROIZE=1` builds of x86_64 `default` and `nearcore-exact-novec`. The function comparison was not
needed. So the change compiled out of every probe's ELF, and the verdicts that held for d6e352d's tree hold for fa5df5c's
unchanged: the 1d8b5c5 sweep for the default-build cells (carried to 7b5485d by `../sweep-7b5485d/`), the `ZEROIZE=1` reruns
of `../sweep-7b5485d/`, and the zeroize-only probes of `../zeroize-probes-40a875f/`.

Six of the drivers also have the SHA-256 that `../zeroize-probes-40a875f/rebuilt-driver-sha256.txt` records for the
40a875f tree with the probes (`nearcore`, `nearcore-novec`, `nearcore-exact`, `nearcore-exact-novec`, `nearcore-avx2` and
`nearcore-exact-novec` `ZEROIZE=1`; the last is the ELF that cell analyzed in that directory's job2). The other six
have hashes recorded nowhere else; this job did not compare them with earlier drivers (the chain to the sweep runs through
the `src/` records and the earlier directories, as above).

The kernel log shows no OOM kill during the job (`oom-kills.txt`).

**What this does not cover.** It is a comparison of compiled files, not a constant-time verdict, and it says nothing about
verify, which has no probes because its inputs are public. It covers the cells of the sweep, built the way the sweep built
them; other builds (other compilers, flags or targets) are not compared.
