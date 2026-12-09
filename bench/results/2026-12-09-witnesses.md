# Kernel witnesses for ML-DSA-44, 65 and 87 on main, 2026-12-09

The witnesses of `bench/results/2026-12-08-witnesses-65-87.md` (verify, verify_internal accept and reject, and pk_from_sk on
ML-DSA-65 and 87; verify_internal_44 and pk_from_sk_44), ported from the stale base 404a0ca onto main at e3eb2be (93606d7 plus
the Spec-Change trailer gate and the weekly xspec job) with the vacuity seam of 432899c merged, and re-run there. Branch
`assurance/port-wit`; the 44 and 65 runs used the tree of 6610be3 and the 87 run that of 91bb3be (the same code plus the ported 2026-12-08 results
file); the later commits change comments and the results files only.

**Short answer.** Each parameter set passes `scripts/witness-check.sh` cold in a runner-shaped container, under 6 h and 16 GB:

| set | `witness-check.sh` argument | wall time (container) | GitHub estimate | anon max | largest RSS | names | `oom_kill` |
|---|---|---|---|---|---|---|---|
| ML-DSA-44 | `Proofs.TopWitness44` | 7301 s (2 h 02 min) | about 2 h 40 min | 10.02 GB (9.33 GiB) | 12.69 GiB | 156 | 0 |
| ML-DSA-65 | `Proofs.TopWitness65` | 7041 s (1 h 57 min) | about 2 h 35 min | 10.70 GB (9.97 GiB) | 13.16 GiB | 173 | 0 |
| ML-DSA-87 | `Proofs.TopWitness87` | 9922 s (2 h 45 min) | about 3 h 35 min | 11.97 GB (11.15 GiB) | 14.21 GiB | 223 | 0 |

The wall time is the whole container run: elan install, `lake exe cache get` and `scripts/witness-check.sh` to its last line.
The GitHub estimate is 1.27 times the container time (the ratio measured for the `lean` job) plus about 5 min of setup. The
anonymous memory is the container cgroup's `anon` in `memory.stat`, sampled every 2 s; the largest RSS is GNU time's maximum
resident set of the `witness-check.sh` phase (its largest process), which includes memory-mapped, reclaimable `.olean` imports.
`memory.peak` reads 16.00 GiB in every run because the page cache fills the cap; the kernel reclaims it (`oom_kill 0`).

## 1. What changed in the port

* **Stage modules.** Main's #18 (fused Montgomery reduction in verify's matrix-vector row) and #21 (4-way ExpandA in keygen,
  sign and pk_from_sk) changed `lean/Impl` and the proofs of `Proofs/Verify.lean` and `Proofs/PkFromSk.lean`, not the
  statements of `verify_NN_exact`, `verify_internal_NN_exact` and `pk_from_sk_NN_exact`, which are all the witnesses use of
  the Rust side. The generated modules depend on `lean/Spec`, the ACVP vectors and those statements only, so
  `scripts/gen-witness-stages.py` needed no change: its output on main is byte-identical to the source's 25 modules
  (`WITNESS STAGE CHECK OK: 25 stage modules match the generator`). No witness statement changed.
* **Main's ML-DSA-44 chain** (`Proofs.TopWitnessCorrect` and its stage modules) still builds after #18/#21 (the 44 run below
  builds it cold), so it needed no fix.
* **`scripts/witness-check.sh`**: the source's per-set mode, three-way merged onto main's version (which builds ImplZ and
  ProofsZ too): one root module per set (default `Proofs.TopWitness44`), the stray-module check, the per-block selection of
  `lean/witness-theorems.txt`, and `--all-built` for the no-decls scan only when every `TopWitness*` module was built. Before
  the scan it now builds `Proofs/Vacuity/Outcomes.lean` and `MixedBounds.lean` with `scripts/vacuity-witness-files.sh`
  (merged from 432899c), so the default mode's environment scan has every module it does not excuse.
* **`.github/workflows/lean.yml`**: `witness-check` is a matrix with one job per set, as on the source branch.
* Not ported: `scripts/vacuity-audit.witnessed` (the vacuity port owns it).

Scope, unchanged from the source: one input per parameter set (an ACVP sigGen vector for 65 and 87, the KeyGen key and the
signature of `correct_44_nonvacuous` for 44); KeyGen and Sign are witnessed for ML-DSA-44 only; `Exhausted` cannot get a witness
(the budget is 9362 to 16384 signing attempts, each decided by hash outputs and costing about one signing attempt in the kernel;
section 7 of the 2026-12-08 file); the Rust-side results come from part (b) of the `*_exact` theorems (the spec-to-Rust
direction), not from an independent run of the Rust.

## 2. Checks before the long runs

Job `port-wit` on the build box (its own tree, not a container):

```
parse scan: 139 files, 7704 commands, 11 excused commands, 0 findings
PARSESCAN OK
NO-DECLS GATE OK
```

(`scripts/check-no-decls.sh --text-only` after `lake build Impl Spec Proofs ImplZ ProofsZ`, before the merge of 432899c; the scan
covers the unbuilt TopWitness files.) After the merge, the tail of `witness-check.sh` on the default build:

```
VACUITY WITNESS FILES OK: 2 files: Proofs/Vacuity/Outcomes.lean Proofs/Vacuity/MixedBounds.lean
parse scan: 142 files, 7827 commands, 11 excused commands, 0 findings
no-decls env scan: 110 modules, 17749 constants, 0 violations
NO-DECLS GATE OK
```

The stray-module check passed, and the block selection picks 156, 173 and 223 names for `Proofs.TopWitness44`, `65` and `87`
(the source's counts). An elaboration check with `gen-witness-stages.py dev` (every kernel evaluation replaced by `sorry`, in
the box's tree only, then regenerated and `--check`ed) built `Proofs.TopWitness44`, `65` and `87` with no error.

## 3. The container runs

Image `ci-sim:24.04` (Ubuntu 24.04), `docker run --memory 16g --memory-swap 16g --cpus 4 --cpuset-cpus <4 cores>`, one set per
container, `LEAN_NUM_THREADS=1`, a fresh `HOME` (elan installed by `elan-init.sh` with no default toolchain) and a copy of the
tree with no `lean/.lake`, so the only downloads are the toolchain and `lake exe cache get`. The driver ran
`lake exe cache get` (2 to 4 min) and then `scripts/witness-check.sh <module>`, each under `/usr/bin/time -v`, with the cgroup
sampler alongside. 44 and 65 ran at the same time, 87 after them; the box (60 cores) was shared with other jobs. Box load
(`uptime`) at the start and end of each job: 44 24.18 / 4.98, 65 24.18 / 6.52, 87 4.49 / 1.07 (one other 16 GB container on the box during the 87 run).

### ML-DSA-44 (job `port-wit44`)

```
WITNESS STAGE CHECK OK: 25 stage modules match the generator
WITNESS MID CHECK OK: Proofs/TopWitnessMid.lean matches SpecTests/WitnessMidGen.lean
WITNESS LIST: 4 imports, 156 names selected from lean/witness-theorems.txt
checked: 156  reported: 156  axioms used: ['Classical.choice', 'Quot.sound', 'propext']
AXIOM GATE OK
VACUITY WITNESS FILES OK: 2 files: Proofs/Vacuity/Outcomes.lean Proofs/Vacuity/MixedBounds.lean
parse scan: 142 files, 7827 commands, 11 excused commands, 0 findings
PARSESCAN OK
no-decls env scan: 123 modules, 18174 constants, 0 violations
NODECLS ENV OK
NO-DECLS GATE OK
WITNESS CHECK OK: Proofs.TopWitness44
PHASE witness: rc 0, wall 1:58:03, max RSS 12.69 GiB
TOTAL wall: 7301 s (rc 0)
max sampled anon: 9.33 GiB (10017906688 bytes)
oom_kill 0
```

Stage modules (Lake's `Built` lines, s): `KA` 680, `KS` 148, `Misc` 461, `Nf1` 644, `Nf2` 701, `Ni` 983, `Nc1` 471, `Nc2` 471,
`Nc3` 489, `Sign` 206, `TopWitnessGen` 2.6, `TopWitnessCorrect` 2.5, `TopWitness44` 2.5. The no-decls scan left the 65 and 87
modules and `Proofs.Vacuity.PreparedKeys` (17 modules) to the parse scan.

### ML-DSA-65 (job `port-wit65`)

```
WITNESS STAGE CHECK OK: 25 stage modules match the generator
WITNESS MID CHECK OK: Proofs/TopWitnessMid.lean matches SpecTests/WitnessMidGen.lean
WITNESS LIST: 2 imports, 173 names selected from lean/witness-theorems.txt
checked: 173  reported: 173  axioms used: ['Classical.choice', 'Quot.sound', 'propext']
AXIOM GATE OK
VACUITY WITNESS FILES OK: 2 files: Proofs/Vacuity/Outcomes.lean Proofs/Vacuity/MixedBounds.lean
parse scan: 142 files, 7827 commands, 11 excused commands, 0 findings
PARSESCAN OK
no-decls env scan: 112 modules, 18167 constants, 0 violations
NODECLS ENV OK
NO-DECLS GATE OK
WITNESS CHECK OK: Proofs.TopWitness65
PHASE witness: rc 0, wall 1:53:43, max RSS 13.16 GiB
TOTAL wall: 7041 s (rc 0)
max sampled anon: 9.97 GiB (10701987840 bytes)
oom_kill 0
```

Stage modules (s): `Data` 57, `KA` 1310, `Misc` 807, `Nf` 1335, `Ni` 1509, `TopWitness65` 4.8.

### ML-DSA-87 (job `port-wit87`)

```
WITNESS STAGE CHECK OK: 25 stage modules match the generator
WITNESS MID CHECK OK: Proofs/TopWitnessMid.lean matches SpecTests/WitnessMidGen.lean
WITNESS LIST: 2 imports, 223 names selected from lean/witness-theorems.txt
checked: 223  reported: 223  axioms used: ['Classical.choice', 'Quot.sound', 'propext']
AXIOM GATE OK
VACUITY WITNESS FILES OK: 2 files: Proofs/Vacuity/Outcomes.lean Proofs/Vacuity/MixedBounds.lean
parse scan: 142 files, 7827 commands, 11 excused commands, 0 findings
PARSESCAN OK
no-decls env scan: 112 modules, 18580 constants, 0 violations
NODECLS ENV OK
NO-DECLS GATE OK
WITNESS CHECK OK: Proofs.TopWitness87
PHASE witness: rc 0, wall 2:43:01, max RSS 14.21 GiB
TOTAL wall: 9922 s (rc 0)
max sampled anon: 11.15 GiB (11971362816 bytes)
oom_kill 0
```

Stage modules (s): `Data` 78, `KA` 2496, `Misc` 1201, `Nf` 1796, `Ni` 2444, `TopWitness87` 6.2.

## 4. Against the 2026-12-08 runs

The 2026-12-08 runs (stale base, each ending at the no-decls step on the unbuilt Vacuity modules) took 7164 s / 10.02 GB (44),
6793 s / 10.54 GB (65) and 9323 s / 11.61 GB (87). On main, with the scan passing: 7301 s / 10.02 GB (44), 7041 s / 10.70 GB (65) and 9922 s / 11.97 GB (87). The
anonymous-memory peaks are within 0.2 GB of the earlier ones for 44 and 65 and 0.4 GB higher for 87. Per stage module the
times match the earlier ones to within 4 % (44 `KS` 148 s against 154 s, 65 `KA` 1310 s against 1335 s, 87 `KA` 2496 s against 2491 s, 87 `Nf` 1796 s against
1797 s), except 87 `Ni`, 2444 s against 1995 s; the cause was not investigated (the box was shared in both runs). The 87 run is 600 s longer than on
2026-12-08 and the longest of the three: about 3 h 35 min scaled to GitHub, inside the job's 300 min timeout and GitHub's 6 h
limit, so no set needed more stages.

## 5. Readers of `lean/witness-theorems.txt`

The list is now in blocks, each starting with its `import` lines. `scripts/statement-pin.sh --witness` collects every `import`
line and every name, so it reads the block format unchanged (its pins are not committed). `scripts/check-readme-counts.py
--assurance` counts the names and now fails, since `docs/assurance.md` (section 1 table) still says 146: the list has 536 names
(146 + 8 + 2 + 165 + 215). That doc change is left to the docs port.
