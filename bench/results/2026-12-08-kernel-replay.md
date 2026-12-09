# Independent kernel replay of the Lean environment, 2026-12-08

> **History, measured on a stale base.** This file was measured on commit `404a0ca` (2026-12-03), before main gained the zeroize
> build (`ImplZ`/`ProofsZ`, `lean/headline-theorems-zeroize.txt`), the fused Montgomery verify and the 4-way ExpandA. Its numbers
> are kept as the record of that round, not as the current state. On the current base, `scripts/kernel-replay-ci.sh` covers both
> builds; the re-runs are in `bench/results/2026-12-09-kernel-replay.md`. Not ported: the box script of the spike
> (`scripts/kernel-replay.sh`, with the full export, the shipped v4.35.0 nanoda, lean4lean `--fresh` and the leanchecker stages; it is
> on branch `assurance/replay-vacuity`, commit `78a8d21`), and the `leanchecker --fresh` step of `--olean` mode: main's weekly
> `scripts/kernel-recheck.sh` already replays the build with Lean's own kernel, so `--olean` now runs lean4lean only.

Question: does the environment that `scripts/lean-check.sh` builds pass a second, independent Lean kernel, and what would a routine check cost?
`docs/assurance.md` section 3, item 4, trusts "the Lean kernel" with no independent check.

Short answer: yes. The proofs' closure, which is what `scripts/check-axioms.sh` checks, was re-checked by **nanoda** (Rust) and **con-ron
`--verified`** (Rust) from a `lean4export` NDJSON export. The modules `lean-check.sh` builds were re-checked by **lean4lean** (a kernel written
in Lean) from the `.olean` files, with more than its default fuel. None of them rejected a declaration. nanoda also checked the whole transitive environment (Lean core, Std, Batteries,
Mathlib subset, Aeneas, ours: 437,882 declarations). A tampered export is rejected by both NDJSON checkers. Script: `scripts/kernel-replay.sh`.

## 1. What was checked

The checkout was commit `404a0ca5b1cb9e02b0c7ab7b9ea82fdde6415856` (branch `fix/autopsy-findings`), with no tracked change under `lean/`. `scripts/lean-check.sh` builds the default targets `Impl Spec Proofs` of `lean/lakefile.toml`. The scope here is the same: every module of
`lean/Impl`, `lean/Spec` and `lean/Proofs` with a built `.olean` after that build, which is 79 modules (76 plus the three roots `Impl`, `Spec` and
`Proofs`, which only import). These modules are not built and are out of scope, as they are for `lean-check.sh`: `Impl.FunsExternal_Template` (imported by
nothing) and the 21 `Proofs.TopWitness*` modules (built only by `scripts/witness-check.sh`; `lean/witness-theorems.txt` is not covered). A module
`KernelReplay` that imports those 79 modules is the root of the export and of the `--fresh` replays. It is built in a scratch copy of `lean/`, so the
checkout is not touched.

Constants in the environment of `KernelReplay`, by root module name, as read from each module's `.olean` (`count` stage):

| part | modules | constants |
|---|---|---|
| ours: `Impl` / `Spec` / `Proofs` | 4 / 10 / 65 | 2,002 / 305 / 11,602: 13,909 in all, 13,878 distinct names (12,301 theorems, 1,530 definitions, 26 inductive types with 26 constructors and 26 recursors) |
| Aeneas (`Aeneas`, `AeneasMeta`) | 225 + 17 | 15,853 + 950 |
| Mathlib | 2,692 | 248,585 |
| Lean core (`Init`, `Std`, `Lean`, `Lake`) | 599 + 477 + 1,182 + 1 | 65,325 + 50,647 + 88,119 + 7 |
| other dependencies (Batteries, Aesop, ProofWidgets, Qq, Plausible, LeanSearchClient, ImportGraph) | 270 | 14,314 |

25 names are in the data of two or more of our modules (31 repeated entries). They are generated lemmas that each module creates on demand,
such as `Spec.NTT.eq_1` and `Spec.KeyGen_internal._sparseCasesOn_3.else_eq`, and also `Aeneas.Std.Array.make.congr_simp`.

Two exports were made with `lean4export` (tag `v4.31.0`):

* **full**: every non-internal constant of the environment and everything they reference. 437,882 declarations, in 2.65 GB (sha256
  `263f1ec6…cb875e`). By the root of the module that declares the name: ours 9,961, Aeneas 14,524, Mathlib 232,473, Lean core 168,983, other
  11,941. Counted by name, 9,963 are in our modules' data; the 2 extra are generated names that an Aeneas module declares too, and the split
  counts them under the first module that has them. The 3,915 constants of ours that are missing are all internal auxiliary names (a name component that starts
  with `_`, such as `_proof_1` or `_simp_1`) that no exported declaration references. lean4export leaves those out by design. The
  per-module `.olean` replays below cover them. The full export declares 23 axioms, because Lean core and the Aeneas library declare them (`sorryAx`,
  `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, `Aeneas.Std.get_target`, `Aeneas.Std.core.fmt.Formatter`, Aeneas test axioms, ...).
* **restricted**: the 988 names `check-axioms.sh` checks (the 491 extracted defs of `Impl/Funs.lean` plus `headline-theorems.txt`,
  `keccak4-theorems.txt` and `fast-verify-theorems.txt`, deduplicated) and their transitive dependencies. 25,677 declarations, 267 MB (sha256
  `1752caf6…967729`): ours 9,159, Aeneas 975, Mathlib 8,270, Lean core 7,146, other 127. All 988 roots are present. The only axioms in it are `propext`, `Classical.choice` and `Quot.sound`.

## 2. Tools and versions

| tool | version / commit | role |
|---|---|---|
| Lean | v4.31.0, commit `68218e876d2a38b1985b8590fff244a83c321783` | builds the environment; `leanchecker` |
| lean4export | `8554815c2dc6b7abe99ec1f08849c9759ba77947` (tag `v4.31.0`), export format 3.1.0 | NDJSON export |
| nanoda_lib / nanoda_bin | 0.4.33, `7aa17cf6d5aca6a298db935f5a317076db2d1e25`, built from source (cargo 1.99.1, `--locked`) | independent checker (Rust) |
| nanoda_bin, as shipped | 0.4.19, binary of the Lean v4.35.0 toolchain, sha256 `cbf13950…02ba5` | second nanoda build |
| con-ron | binary of the Lean v4.35.0 toolchain (Lean githash `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), sha256 `60f4ca9f…d8eec`, mimalloc. The toolchain's `LICENSES` file: "con-leche and con-ron are by Lean FRO" | checker (Rust, `--verified` mode) |
| lean4lean | `ef849dfbd94ab5a6f3ad2793a57b8a1cbe19d923` (last commit on toolchain v4.31.0), built from source | independent kernel written in Lean, replays `.olean` |

The v4.35.0 toolchain is only the source of the shipped binaries. Their sha256 sums are pinned in the script, and nothing is built with it. A
fresh install of `leanprover/lean4:v4.35.0` into a separate `ELAN_HOME` gave the same three sums (`verify-shipped`: "all pinned binaries match a
fresh install"). The source commits of con-ron and of the shipped nanoda are not recorded in the binaries, so those two are identified by hash
only. The `LICENSES` file names the authors: lean4lean by Mario Carneiro, nanoda by Chris Bailey, con-ron and con-leche by the Lean FRO. So con-ron
is a separate implementation from Lean's C++ kernel, but it comes from the same organization.
nanoda accepts export formats [3.1.0, 3.2.0), and lean4export at `v4.31.0` writes 3.1.0 (the same format version as v4.35's built-in
`leanexport`), so no format conversion was needed. Google's Anneal pipeline uses the same checkers and also turns on `nat_extension` and
`string_extension`. It sets `unpermitted_axiom_hard_error: true`, where this round uses `false` (with three axioms, the restricted export
behaves the same either way). Anneal finds the binaries in the toolchain's `bin/`, which is probably why it needs v4.35; I didn't check that.

nanoda settings: `nat_extension: true`, `string_extension: true`, stack 512 MiB per worker. For the restricted run, `permitted_axioms` is exactly
`propext`, `Classical.choice`, `Quot.sound`, and any other axiom is skipped, so a declaration that used one would fail. The restricted export has no
other axiom anyway. The full run admits every exported axiom (`unsafe_permit_all_axioms`), because library declarations outside our closure use the
Aeneas and core axioms. The full run is a type check of everything; the axiom policy comes from the restricted run and from `check-axioms.sh`.

## 3. Results

Build box: 60 vCPUs, 235 GiB, shared with other jobs (load average 2 to 9 during the runs). Times are wall clock, and memory is peak RSS of the
largest process (`/usr/bin/time -v`). Checkers of one group ran at the same time. Logs: `~/rx/scratch/kernel-replay/out/` on the box.

| checker | input | scope | result | wall | peak RSS |
|---|---|---|---|---|---|
| nanoda 0.4.33, 4 threads | restricted export | 25,677 declarations (9,159 ours) | **pass** | 4:39 | 9.65 GiB |
| con-ron `--verified --jobs=2` | restricted export | 24,581 records (= the 25,677 declarations with each inductive block counted once) | **pass** | 4:18 | 10.25 GiB |
| nanoda 0.4.33, 16 threads | full export | 437,882 declarations (9,963 ours) | **pass** | 2:30 | 38.06 GiB |
| nanoda 0.4.19 (shipped), 16 threads | full export | 437,882 declarations | **pass** | 2:34 | 38.33 GiB |
| con-ron `--verified --jobs=8` | full export | — | declined (exit 2): non-standard axiom `Aeneas.Std.core.fmt.Formatter`, an Aeneas library axiom outside our closure | 0:23 | 3.57 GiB |
| lean4lean (v4.31, source), per module, 8 at a time | `.olean` of the 76 non-root modules, each on top of its imports | every constant in those modules' data, internal ones included: 13,842 declarations by lean4lean's count | **pass** | 18:14 | 9.83 GiB |
| lean4lean (v4.31, source) `--fresh KernelReplay` | `.olean`, whole environment from scratch | everything, dependencies included: 479,628 declarations | **pass** | 1:02:46 | 10.53 GiB |
| lean4lean `--import` (shipped v4.35.0) | restricted export | — | not usable: `at Nat.mod: (kernel) unknown constant 'Decidable.intro'` (the v4.35 lean4lean expects v4.35's prelude) | 0:07 | 0.41 GiB |
| leanchecker v4.31.0 (official kernel), per module, 8 at a time | `.olean` of the 76 non-root modules | ours | **pass** | 14:49 | 9.94 GiB |
| leanchecker v4.31.0 `--fresh KernelReplay` | `.olean`, whole environment from scratch | everything, dependencies included | **pass** | 25:26 | 11.34 GiB |
| nanoda 0.4.33, 1 thread | restricted export | 25,677 declarations | **pass** | 16:20 | 2.66 GiB |
| con-ron `--verified --jobs=1` | restricted export | 24,581 records | **pass** | 8:09 | 5.50 GiB |

Success lines from the job logs:

```
nanoda-restricted:  Checked 25677 declarations with no errors
conron-restricted:  con-ron: accepted 24581 declarations (--verified)
nanoda-full:        Checked 437882 declarations with no errors
nanoda0419-full:    Checked 437882 declarations with no errors
lean4lean-ours:     lean4lean: 76 module runs, checked 13842 declarations in total
                    (the script's sum of the 76 "checked N declarations" lines lean4lean prints; each run exited 0)
lean4lean-fresh:    checked 479628 declarations
nanoda-restricted-serial:  Checked 25677 declarations with no errors
conron-restricted-serial:  con-ron: accepted 24581 declarations (--verified)
leanchecker-ours:   leanchecker: 76 modules replayed without error
leanchecker-fresh:  leanchecker --fresh KernelReplay: replay finished without error
```

lean4lean's count: it counts one per `addDecl`, so an inductive type and its constructor and recursor are one declaration. The 13,909 entries
minus the 26 constructors and 26 recursors is 13,857. lean4lean reports 13,842, and the other 15 are not reconciled. They are probably among the 31
repeated entries, where the second module already imports the name, but I didn't check them one by one.

`leanchecker` prints nothing of its own on success (only its `-v` lines, `replaying <module>`). The two leanchecker lines above come from the
script, which prints them only when every leanchecker run exits 0. They are not leanchecker's own output.

nanoda printed the three restricted headline statements it checked (`Proofs.verify_65_correct`, `Proofs.keygen_65_correct`,
`Proofs.sign_internal_prepared_65_exact`) and the three axioms. For example, the end of the `verify_65_correct` statement:

```
  (hs :
    Eq (Spec.Verify Spec.ML_DSA_65 (Proofs.bytesA pk) (Proofs.bytes m) (Proofs.bytesA sig) (Proofs.bytes ctx) F)
      (Option.some b)) :
  Aeneas.Std.WP.spec (Impl.api.verify_65 pk m ctx sig) (fun (r : Bool) => Eq r b) :=
```

### Rejections

No checker rejected a declaration of the environment. Every non-pass above is classified as follows:

* **con-ron, full export: declined, not rejected.** con-ron `--verified` admits only the three standard axioms, and exit 2 is its "declined"
  code. The axiom is in the Aeneas library and is not in the closure of any checked name (the restricted export, which con-ron accepts, has no axiom
  other than the three).
* **lean4lean, default fuel: "deterministic timeout", not a rejection.** At its default fuel (`Lean4Lean/FuelConfig.lean`: whnf 100,000, lazyDelta
  1,000, recDepth 10,000, ...), lean4lean stops on `Proofs.ScalarVectorNTT_eq` (module `Proofs.NTTOps`) with `(kernel) deterministic timeout`, in both
  the per-module and the `--fresh` run. Fuel only bounds the work, so more fuel cannot make a failing check pass. The runs above use 100 times
  each default (10 times for recDepth). With that fuel, every declaration passed.
* **lean4lean `--import` of v4.35.0: version mismatch.** It does not read a v4.31 environment, so the source build of the v4.31 commit was used.

### Control

`Proofs.verify_65_correct`'s proof in a copy of the restricted export was replaced by the proof of another theorem
(`_private.Init.Prelude.0.noConfusion_of_Nat.aux`). Both NDJSON checkers reject it:

```
control-nanoda:  panicked at src/tc.rs:1006:71: assertion failed: self.def_eq(u, v)      (exit 101)
control-conron:  con-ron: rejected: type mismatch in theorem [at theorem Proofs.verify_65_correct, fold position 23508] (--verified)   (exit 1)
```

nanoda reports a rejection as a panic (exit 101), and its success line is the "Checked N declarations with no errors" above. There was no tamper
control for the `.olean`-based runs (lean4lean, leanchecker).

## 4. Cost of a routine job

The build is the existing one (16:32 on the box from the Mathlib cache, 10.6 GiB peak, and 24 to 34 minutes on the 4-core CI runner per
`lean-check.sh`). Added on top of a built `lean/`:

| step | wall (box) | peak RSS |
|---|---|---|
| build lean4export, export restricted | 0:06 + 0:14 | 3.9 GiB |
| build nanoda | 0:14 | 0.4 GiB |
| nanoda, restricted, 4 threads / 1 thread | 4:39 / 16:20 | 9.65 / 2.66 GiB |
| con-ron, restricted, 2 jobs / 1 job | 4:18 / 8:09 | 10.25 / 5.50 GiB |
| export full + nanoda full (16 threads) | 2:08 + 2:30 | 6.1 / 38 GiB |
| lean4lean per module (8 at a time) | 18:14 | 9.8 GiB per process |
| lean4lean `--fresh` | 1:02:46 | 10.5 GiB |
| leanchecker per module / `--fresh` | 14:49 / 25:26 | 9.9 / 11.3 GiB |

* **Restricted nanoda + con-ron (the recommended job):** with one worker each, run one after the other, about 25 minutes on the box after
  the build. Peak memory is 5.5 GiB (con-ron), and the export takes 3.9 GiB, so the checks fit even a 7 GB runner. The build before them is the existing `lean` job's, which needs the 16 GB runner anyway. With 4 nanoda threads and 2 con-ron
  jobs it takes about 9 minutes at about 10 GiB, which fits the 4-vCPU, 16 GB `ubuntu-latest` runner that GitHub gives public repositories (the
  existing `lean` job in `ci.yml` runs there). nanoda's memory grows with its thread count (2.66 GiB at 1 thread, 9.65 GiB at 4). On 4 vCPUs, expect
  each step to take longer than on the box; I didn't measure the runner. The build's ratio (16.5 minutes on the box, 24 to 34 minutes on the runner)
  suggests 30 to 60 minutes on top of the build, well inside 6 hours.
* **Full export with nanoda:** 38 GiB at 16 threads, 2:30. Given how the restricted run scales with threads, a 1-thread full run might fit 16 GB, but
  I didn't measure it. Keep it on the box.
* **lean4lean / leanchecker:** each process about 10 GiB. Run one at a time (not 8), they would fit a 16 GB runner, but they would take much longer there than
  on the box (lean4lean per module: 18 minutes with 8 processes on 60 vCPUs; `--fresh`: 63 minutes on one core). I didn't measure a runner. That suits a weekly job on the box, not PR CI.

## 5. Recommendation

Worth adding, as two steps:

1. **In CI (the `lean` job, or weekly on the free runner):** a restricted export with `lean4export`, then nanoda and con-ron `--verified` with only
   the three standard axioms permitted, then the tamper control. These are two Rust checkers by different authors (nanoda by Chris Bailey,
   con-ron by the Lean FRO), and they check exactly what `check-axioms.sh` checks, dependencies included. Pin nanoda by building it from source
   at a commit. Pin con-ron by sha256 against the v4.35.0 release (a fresh install matched the pins). Its source commit isn't known, so if
   identifying it by hash alone isn't acceptable, run nanoda alone in CI.
2. **Weekly on the build box:** the full nanoda run, lean4lean per module (it also covers the internal auxiliary constants that the export
   leaves out), and leanchecker `--fresh`, a cheap check of the `.olean` files.

Possible wording for `docs/assurance.md` section 3, item 4:

> 4. **The Lean kernel**, with `propext`, `Classical.choice` and `Quot.sound`. The declarations the axiom gate checks, with all their
> dependencies, are also accepted by two other checkers, nanoda 0.4.33 and con-ron (`--verified`), which read a `lean4export` export of the
> environment (25,677 declarations, with only those three axioms). lean4lean, a kernel written in Lean, accepts every declaration of the modules
> `scripts/lean-check.sh` builds, read from the `.olean` files (it needs more than its default fuel for `Proofs.ScalarVectorNTT_eq`). The
> `Proofs.TopWitness*` modules of the witness check were not re-checked. None of these checkers rejects a declaration
> (`bench/results/2026-12-08-kernel-replay.md`). A soundness bug in Lean's kernel alone would therefore not invalidate these results. What
> remains trusted is that not every one of these kernels has the same bug, that the exporter (`lean4export`, which runs inside Lean) exports
> the environment faithfully, and Lean's `.olean` loader, which lean4lean uses.

That narrows item 4 from "Lean's C++ kernel" to "a bug shared by Lean's kernel, nanoda, con-ron and lean4lean, or a fault in the exporter".
It doesn't remove the item. These kernels implement the same type theory, so a flaw in Lean's metatheory isn't caught. The statements still have
to be read: replay shows that the proofs check, not that the theorems say what we want.

## 6. Reproduce

The script runs the checkers in groups (`KR_ONLY`), and its header lists them. Starting every checker at once needs well over 100 GiB:

```
rx submit kernel-replay -- 'set -o pipefail; KR_ONLY="nanoda-restricted conron-restricted control" scripts/kernel-replay.sh'
rx submit kernel-replay -- 'set -o pipefail; KR_ONLY="nanoda-full nanoda0419-full conron-full" scripts/kernel-replay.sh'
rx submit kernel-replay -- 'set -o pipefail; KR_ONLY="lean4lean-ours lean4lean-fresh leanchecker-ours leanchecker-fresh" scripts/kernel-replay.sh'
rx submit kernel-replay -- 'set -o pipefail; KR_ONLY="nanoda-restricted-serial conron-restricted-serial verify-shipped" scripts/kernel-replay.sh'
```

The build, count and export stages are reused while the hash of the `lean/` sources is unchanged, and a different hash redoes them. Each
invocation ends with `KERNEL REPLAY OK` (exit 0) or `KERNEL REPLAY FAIL` (exit 1). The verdict needs every checker stage that ran to pass and
every control stage to be rejected. `conron-full` and `lean4lean435-restricted` are informational.

This round grew the script while it ran, so the results above come from five submissions of earlier versions of it: the four groups above,
plus a rerun of lean4lean with more fuel after its default fuel ran out (see "Rejections"). The first submission's control step stopped on a bug in
the script (numeric name components), and the second ran it. Those earlier versions had no verdict line: the
checkers' own output lines, quoted above, are the evidence. The final version ran once more (`verify-shipped control`): it rebuilt
nothing (no-op build), re-exported byte-identical files (the same two sha256 sums as the exports the checkers read), the control was
rejected by both checkers again, and the run printed `KERNEL REPLAY OK`.

## 7. CI measurements

The checks of section 5 now run from `scripts/kernel-replay-ci.sh`, on the `lean/` tree that `scripts/lean-check.sh` builds (no copy, no
change to `lean/lakefile.toml`):

* **Default mode**, a step of the `lean` job of `.github/workflows/ci.yml` after `scripts/lean-check.sh`, so `ci-ok` needs it: the
  restricted export, nanoda, con-ron `--verified`, and a cheap control, one checker at a time.
* **`--olean` mode**, the new weekly and manual job `kernel-replay-olean` of `.github/workflows/lean.yml`: lean4lean per module, one
  process at a time, then `leanchecker --fresh`.
* **Box only**, in `scripts/kernel-replay.sh` as before: the full export with nanoda (38 GiB), lean4lean `--fresh`, leanchecker per
  module, and the shipped v4.35.0 nanoda.

What changed from the spike's script:

* **Pins, all checked before any export or checker.** lean4export, nanoda_lib and lean4lean are fetched by exact commit (`git fetch
  --depth 1 origin <sha>`, then `git rev-parse HEAD` compared with the pin), and lean4export's and lean4lean's `lean-toolchain` must equal
  `lean/lean-toolchain`. con-ron comes from the Lean v4.35.0 release asset `lean-4.35.0-linux.tar.zst` (594,481,375 bytes), downloaded
  directly. The archive's sha256 is pinned (`7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`, the digest GitHub's
  release API lists for the asset, and the sha256 of the download). The extracted `bin/con-ron` is checked against the spike's pin
  (`60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec`). Every run fetches and builds into a fresh directory, so no
  binary is reused. nanoda is built with `cargo +1.95.0 build --release --locked`, and the script installs that toolchain with rustup,
  which `ubuntu-latest` ships.
* **The export reads `lean/` directly.** lean4export takes several modules, so the restricted export imports `Impl.Funs` and the
  `import` lines of the three theorem lists (47 modules) rather than a `KernelReplay` root. Its sha256 is
  `1752caf68ff1d9c9e50d556c0bcfbaf815ef737c474e6cfdc3c33a76ba967729`, the full sum the spike recorded for its export
  (`out/export-sha256-round1.txt` on the box), so the two exports are byte-identical. All 988 roots are
  present, and the only axioms are the three standard ones (the script fails otherwise). nanoda now runs with
  `unpermitted_axiom_hard_error: true`.
* **Pass and reject by message.** A pass needs exit 0 and the checker's success line with the export's own count: nanoda "Checked
  25677 declarations" (the export's declarations), con-ron "accepted 24581 declarations" (its records, an inductive block counted once). A
  rejection needs nanoda exit 101 with `assertion failed: self.def_eq(`, or con-ron exit 1 with `con-ron: rejected: type mismatch in
  theorem [at theorem <target>,`. A decline, timeout, crash or out-of-memory kill is not a rejection.
* **Cheap control.** The control is a separate export rooted at `Proofs.add_spec` (2,698 declarations). Both checkers accept its clean
  copy. In a copy where its proof is replaced by that of the export's first theorem with another statement
  (`_private.Init.Prelude.0.System.Platform.getNumBits._proof_1`), exactly one line differs, and both checkers reject that copy in
  under a second each. The spike's control (the whole restricted export with `Proofs.verify_65_correct` tampered) is `--full-control`.
  A first try used `Proofs.sub_spec`'s proof as the donor. Its statement is close to `add_spec`'s, so the checkers tried to unfold the
  field arithmetic instead of rejecting: nanoda overflowed its stack (exit 134) and con-ron ran out of fuel (`fuel exhausted:
  whnfCore`, exit 3). The script correctly counted neither as a rejection, so the control now uses a donor of a different shape.
* **`--olean` mode.** A root module `KernelReplay` (`import Impl`, `import Spec`, `import Proofs`) is compiled into the work directory with
  `lake env lean --root=<dir> -o`. The module list is read from its environment: 76 modules besides the three roots, with no module
  name a prefix of another, so no module is replayed twice. lean4lean keeps the spike's fuel (100 times each default, 10 times for
  recDepth).

### Container runs

A container shaped like the free runner: `docker run --memory 16g --memory-swap 16g --cpus 4`, Ubuntu 24.04, run in the foreground of
an rx job on the shared build box (60 vCPUs, 235 GiB; other jobs ran at the same time). It was cold: a fresh copy of the checkout
without `.lake`, and a fresh `HOME` with its own elan (v4.2.4, pinned as in `setup-lean`), Lake packages, rustup (no toolchain, as on
the runner) and cargo home. The driver is `scripts/kernel-replay-sim.sh`. Memory is the largest `anon` of the container's cgroup
(sampled every 5 s), and per step the maximum RSS from GNU time. The cgroup's `memory.current` reaches the 16 GiB cap from page cache
alone, so it isn't a measure of need.

| run (2026-12-08) | wall | memory | load (1 min, start → end) | result |
|---|---|---|---|---|
| cold build: `lake exe cache get`, then `LEAN_NUM_THREADS=2 lake build Impl Spec Proofs` | 1421 s (the build alone 20:41) | 11.10 GiB anon; largest process 10.57 GiB | 13.8 → 7.1 | `Build completed successfully` |
| self-test, `KR_SELFTEST_BAD_PIN=conron` | 9 s | 0.01 GiB anon | 7.1 → 6.8 | FAIL before any checker (quoted below) |
| default mode (the CI step) | 640 s | 9.47 GiB anon; `memory.peak` 16.00 GiB (page cache), `oom_kill 0` | 6.8 → 19.6 | `KERNEL REPLAY OK` |
| `--olean` (next container, same tree) | 4087 s | 8.01 GiB anon; `memory.peak` 10.83 GiB, `oom_kill 0` | 22.4 → 2.3 | `KERNEL REPLAY OK` |

Default mode, by step (GNU time):

| step | wall | max RSS |
|---|---|---|
| tools: con-ron download 2 s, lean4export build 9 s, `rustup toolchain install 1.95.0` 7 s, nanoda build 16 s, plus clones, unpacking and hashing | 43 s | 1.58 GiB |
| `lake build --no-build Impl Spec Proofs` (lean/ is built and up to date) | 8 s | 0.87 GiB |
| restricted export + control export | 17 s + 4 s | 3.81 GiB |
| nanoda, 4 threads | 293 s | 9.75 GiB |
| con-ron `--verified --jobs=2` | 266 s | 10.15 GiB |
| control: clean and tampered, both checkers | 4 runs, ≤ 1 s each | 0.11 GiB |

`--olean`, by step: lean4lean build 29 s (1.62 GiB), root module 4 s, module list 4 s, lean4lean 76 module runs one at a time 2496 s
(9.82 GiB), `leanchecker --fresh` 1552 s (11.31 GiB, which includes the memory-mapped `.olean` files; the container's anon peak was 8.01 GiB).

Lines from the logs:

```
self-test:  con-ron archive lean-4.35.0-linux.tar.zst: sha256 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d matches the pin
            KERNEL REPLAY FAIL: con-ron: sha256 60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec does not match the pin 60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8ee0
            SELFTEST OK: the flipped con-ron pin failed the run before any export or checker
default:    EXPORT restricted.ndjson: declarations=25677 records=24581 ... roots=988 roots_missing=0 axioms=['Classical.choice', 'Quot.sound', 'propext']
            PASS nanoda-restricted: Checked 25677 declarations with no errors
            PASS conron-restricted: con-ron: accepted 24581 declarations (--verified)
            PASS control-clean-nanoda: Checked 2698 declarations with no errors
            PASS control-clean-conron: con-ron: accepted 2356 declarations (--verified)
            REJECTED control-tampered-nanoda: thread 'thread_0' (7265) panicked at src/tc.rs:1006:71: assertion failed: self.def_eq(u, v) (exit 101)
            REJECTED control-tampered-conron: con-ron: rejected: type mismatch in theorem [at theorem Proofs.add_spec, fold position 2356] (--verified) t=0.515s (exit 1)
            KERNEL REPLAY OK
--olean:    PASS lean4lean-ours: lean4lean: 76 module runs, checked 13842 declarations in total
            PASS leanchecker-fresh: leanchecker --fresh KernelReplay exited 0 (leanchecker prints nothing of its own on success)
            KERNEL REPLAY OK
```

The other pins fail the same way, before any checker. These runs were on the box, not in a container. With `nanoda`, `lean4export` or
`lean4lean` flipped, the run ends with, for example, `KERNEL REPLAY FAIL: nanoda_lib: cannot fetch the pinned commit
7aa17cf6d5aca6a298db935f5a317076db2d1e20 from https://github.com/ammkrn/nanoda_lib` (GitHub: `not our ref`). A warm run on the box
with `--full-control` also ended `KERNEL REPLAY OK`. Its full control was rejected by both checkers, as in the spike: nanoda after
388 s at 7.32 GiB (exit 101, `self.def_eq`), and con-ron after 34 s (`rejected: type mismatch in theorem [at theorem
Proofs.verify_65_correct, fold position 23508]`).

### Decision

* **Default mode: in the `lean` job of `ci.yml`.** It adds 640 s in the container. Scaled by 1.27 (the first GitHub run of the `lean`
  job against the same container measurement), that is about 13.5 minutes, under the 20-minute limit, for a job of about 37 minutes
  today, inside its 170-minute timeout. Its peak, 9.5 GiB anon, is below the build's 11.1 GiB. If a run dies with exit code 137, set
  `KR_NANODA_THREADS=2` and `KR_CONRON_JOBS=1`. That costs time: at 1 thread and 1 job the spike took 16:20 and 8:09 on the box.
* **`--olean` mode: weekly and manual, job `kernel-replay-olean` in `lean.yml`.** With the cold build it took 5508 s (1 h 32 min) in the
  container, or about 2 h scaled by 1.27. That fits the 6 h limit (job timeout 300 minutes) and the 16 GB runner, one process at a time
  (each about 10 GB; two at once were not measured). It is too slow for every pull request.
* **Box only:** the full export with nanoda (38 GiB at 16 threads), lean4lean `--fresh` (63 minutes on one core), leanchecker per module,
  and the shipped v4.35.0 nanoda. The commands are in the header of `scripts/kernel-replay.sh`.

The container runs built with a plain `lake build`, while CI runs the step after the whole `scripts/lean-check.sh`. On the box, after
the gates that script runs on a built tree (the cfg inventory, the README counts, the three axiom gates, `check-no-decls.sh` and its
`--self-test`, which compiles a module into the build directory and then removes it, and `reachable-defs.sh`), the step's preflight
`lake build --no-build Impl Spec Proofs` still printed `All targets up-to-date (3337 jobs)`. So the gates leave nothing stale for
the step.

No GitHub run has been made yet. The 1.27 factor is an estimate.
