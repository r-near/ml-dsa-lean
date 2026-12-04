# Constant-time evidence at 481ad85 (the merge of origin/main's verify change into the zeroize branch)

Not a sweep. 481ad85 merges origin/main at 0aa8a98 (#18, fa5df5c on its own branch: one Montgomery reduction per
coefficient in verify's matrix-vector row) into the branch at 616c86e. Against c53ee71, whose evidence is
`../zeroize-stack-c53ee71/`, the merge changes the code of two files of `src/`, both on verify's path only:
`src/verify_arith.rs` (`mac_row_pub` becomes `mac_row_mont_pub` and `ntt_inverse_pub` becomes `ntt_inverse_mont_pub`) and
`src/verify.rs` (the two calls). `../verify-mont-fa5df5c/README.md` describes the change and why KeyGen and Sign do not
reach it. Every other file of `src/` has, comments and whitespace aside, the code of the c53ee71 evidence. The record
`src-code.json` here differs from `../zeroize-stack-c53ee71/src-code.json` only in the commit, the combined digest and the
digests of those two files.

Everything ran in one job (`job.sh`, a copy of `../verify-mont-fa5df5c/job.sh` with the two trees changed; stdout in
`job.log`) on the Linux build box on 2026-12-04, on a snapshot of 481ad85 plus this directory. `sections.txt` and `chain.txt`
were made by hand afterwards, from the drivers the job left on the box and from the files here.

## What the job did

1. Copied `src/`, `checkct/`, `Cargo.toml` and `Cargo.lock` to a new tree and an old one, and made the old one c53ee71's
   with `to-c53ee71.patch`, which reverses the change to the two files. `diff -rq` of the two copies names only
   `src/verify.rs` and `src/verify_arith.rs` (the log prints the scratch directory as `$S`). `scripts/check-ct-sweep-claim.py
   --check` passed for the old `src/` against `../zeroize-stack-c53ee71/src-code.json` and for the new one against
   `src-code.json` here. Between c53ee71 and 481ad85, `checkct/` differs only in `checkct/README.md` and `checkct/results/`,
   and `Cargo.toml` and `Cargo.lock` do not differ.
2. Built the driver of every cell of the 1d8b5c5 sweep on both trees, as `../verify-mont-fa5df5c/job.sh` did. The toolchain
   lines of every build are in `builds.txt`: nightly-2026-10-06 (rustc 1.101.0-nightly ea137335b, LLVM 23.1.3), and rustc
   1.95.0 (LLVM 22.1.2) for `nearcore-exact*`.
3. Compared the drivers per cell with `cmp-cells.py` (a copy of `../verify-mont-fa5df5c/cmp-cells.py` with the labels
   changed).

## Result

**11 of the 12 cells are byte-identical** (`compare-cells.txt`, `rebuilt-driver-sha256.txt`): x86_64 `default`, `nearcore`,
`nearcore-novec`, `nearcore-exact`, `nearcore-exact-novec`, `avx2` and `nearcore-avx2`, thumbv7em, riscv32imac, AArch64
`NONEON=1`, and the `ZEROIZE=1` build of x86_64 `nearcore-exact-novec`.

**The twelfth, the `ZEROIZE=1` build of x86_64 `default`, has the same code and data.** `compare-cells.txt`: all 305
functions are identical after masking. `sections.txt` (`sections.py`, then `nm`): the two ELFs have the same size, and
every section but `.strtab` has the same address, size and bytes, `.text`, `.rodata` and `.data` included. In `.strtab`, the
only difference is the hash suffix of five local read-only symbols (`anon.<hash>.<n>.llvm.<suffix>`, the names LLVM gives
module-local constants it promotes across codegen units). Their addresses are the same. No instruction or loaded byte
differs, so this job did not rerun that cell's probes.

`chain.txt` matches each driver's SHA-256 with the files of `../zeroize-stack-c53ee71/`. Every driver built from the old
tree has a hash that directory records:

- The two `ZEROIZE=1` drivers are the ELFs its BINSEC reruns analyzed (`driver-sha256.txt` there).
- The ten default-build drivers are its rebuilt drivers (`rebuilt-driver-sha256.txt` there), which it compared function by
  function with the rebuilt 7b5485d drivers.

So the c53ee71 tree rebuilds to the files that evidence is about. The new `nearcore-exact-novec` `ZEROIZE=1` driver is itself
the ELF that cell's rerun analyzed.

Therefore the verdicts that held for c53ee71's tree hold for 481ad85's unchanged:

- the `ZEROIZE=1` reruns of `../zeroize-stack-c53ee71/` (122/11 of 133 and 121/11 of 132 probes secure / expected
  insecure, no `unknown` or `error`);
- the default-build cells of the 1d8b5c5 sweep, carried to 7b5485d by `../sweep-7b5485d/` and to c53ee71 by
  `../zeroize-stack-c53ee71/`.

The kernel log shows no OOM kill during the job (`oom-kills.txt`).

**What this does not cover.** It is a comparison of compiled files, not a constant-time verdict, and it says nothing about
verify, which has no probes because its inputs are public. It covers the cells of the sweep, built the way the sweep built
them; other builds (other compilers, flags or targets) are not compared.
