# Independent kernel replay on the current base, 2026-12-09

Base: commit `e3eb2be` (`origin/main` `93606d7` plus the Spec-Change trailer gate and the weekly xspec job), with the zeroize
build (`lean/ImplZ`, `lean/ProofsZ`, `lean/headline-theorems-zeroize.txt`), the fused Montgomery verify and the 4-way ExpandA.
The first round, on the stale base `404a0ca`, is `bench/results/2026-12-08-kernel-replay.md`; this file re-runs its CI checks
after the port and extension in `scripts/kernel-replay-ci.sh`.

## What changed from the 2026-12-08 round

* **Scope: both builds.** The default mode's roots are every name `scripts/check-axioms.sh` checks in `scripts/lean-check.sh`'s
  runs. The script reads those runs from `lean-check.sh` itself (the `scripts/check-axioms.sh ...` lines), so on this base it finds
  four: the default list with the extracted defs of `lean/Impl/Funs.lean` (909 names, 494 defs), `keccak4-theorems.txt` (6),
  `fast-verify-theorems.txt` (83) and `headline-theorems-zeroize.txt` with the extracted defs of `lean/ImplZ/Funs.lean` (1,093
  names, 554 defs). That's 1,983 distinct roots, against 988 in the first round. After `lean-check.sh` in the same tree, each
  run's names must equal the names in the axiom gate's own input file (`lean/.lake/axioms-check-<list>-<impl dir>.lean`), and
  on the box all four did. One export covers both builds; the `--no-build` check covers all five roots.
* **Control first.** The tampered control (`Proofs.add_spec`) runs before nanoda and con-ron and fails the run at once if it
  is not rejected by both checkers, or if its clean copy is not accepted.
* **`--olean` mode: lean4lean only, on kernel-recheck's targets.** The source's `leanchecker --fresh` step is dropped: main's
  weekly `scripts/kernel-recheck.sh` already replays the build with Lean's own kernel. The module list is now
  `scripts/kernel-recheck.sh --targets` (a new mode that runs the re-check's fail-closed checks up to its target list and
  prints it): the import closure of Impl Spec Proofs ImplZ ProofsZ from the `.olean` headers, plus any other built workspace
  module. lean4lean takes a module name as a prefix and replays every module below it, so a target that prefixes another
  target can't be replayed alone. Such a module must declare no constant of its own (`scripts/kernel-replay/OwnConstants.lean`),
  or the run fails. On this base those are the five roots and `ProofsZ.Eq`. Each module's result needs exit 0 and lean4lean's
  `checked N declarations` line.
* **Fault injection.** `KR_SELFTEST=<fault>` and `scripts/kernel-replay-selftest.sh`, which runs each fault and checks the FAIL
  line and the point where the run stopped. The lean4lean group reuses the fixtures of `scripts/kernel-recheck.sh --self-test`.

## Commands

```
rx submit port-kr -- 'set -o pipefail; uptime; mkdir -p ~/rx/scratch/port/kr && bash scripts/lean-check.sh && KR_WORK=$HOME/rx/scratch/port/kr/work scripts/kernel-replay-ci.sh; echo "replay exit $?"; uptime'
rx submit port-kr -- 'set -o pipefail; uptime; RUNNER_TEMP=$HOME/rx/scratch/port/kr scripts/kernel-replay-selftest.sh export; echo "selftest exit $?"; uptime'
rx submit port-kr-olean -- 'set -o pipefail; uptime; mkdir -p ~/rx/scratch/port/kr/olean && RUNNER_TEMP=$HOME/rx/scratch/port/kr/olean scripts/kernel-replay-selftest.sh olean; echo "selftest exit $?"; KR_WORK=$HOME/rx/scratch/port/kr/olean/work scripts/kernel-replay-ci.sh --olean; echo "olean exit $?"; uptime'
rx submit port-kr-c -- 'set -o pipefail; uptime; scripts/kernel-replay-sim.sh --keep setup build export; echo "sim exit $?"; uptime; df -h ~/rx/scratch'
rx submit port-kr-c -- 'set -o pipefail; uptime; scripts/kernel-replay-sim.sh --keep selftest olean; echo "sim exit $?"; uptime; df -h ~/rx/scratch'
rx submit port-kr -- 'set -o pipefail; uptime; bash scripts/lean-check.sh && KR_WORK=$HOME/rx/scratch/port/kr/work scripts/kernel-replay-ci.sh; echo "replay exit $?"; uptime; RUNNER_TEMP=$HOME/rx/scratch/port/kr scripts/kernel-replay-selftest.sh export; ...'
```

The last command is the final re-run at the head of the port, after the Rust version pin and two more injections (`pin-rust`,
`gate-mismatch`) were added. The container runs and the first box runs were made before that change, which adds one string
comparison and doesn't change what the default mode or `--olean` checks.

The `port-kr-olean` tree was built first with `lake build Impl Spec Proofs ImplZ ProofsZ` in the same job name. Build box: 60
vCPUs, 235 GiB, shared with other jobs.

## Results on the build box (no container)

| run | wall | peak | load (1 min, start → end) | result |
|---|---|---|---|---|
| `scripts/lean-check.sh`, then the default mode | steps 641 s summed; the whole job 15 min 6 s with the warm `lean-check.sh` | nanoda 9.71 GiB, con-ron 9.70 GiB (GNU time) | 19.99 → 22.08 | `LEAN CHECK OK: `, then `KERNEL REPLAY OK` |
| self-test, export group | 161 s, 6 runs | | 19.31 → 17.72 | `KERNEL REPLAY SELF-TEST OK` |
| self-test, olean group, then `--olean` in the same job | self-test 297 s, 11 runs; lean4lean 2022 s | 9.80 GiB (Proofs.Witnesses) | 19.60 at the start; 11.61 when `--olean` started; 9.82 at the end | `KERNEL REPLAY SELF-TEST OK`, then `KERNEL REPLAY OK` |
| final re-run at the head: `lean-check.sh`, the default mode, the export group | nanoda 269 s, con-ron 250 s; self-test 202 s, 8 runs | nanoda 9.54 GiB, con-ron 9.76 GiB | 5.37 → 3.37 (4.38 after the repo checks) | `LEAN CHECK OK: `, `KERNEL REPLAY OK`, `KERNEL REPLAY SELF-TEST OK` |

Default mode, by step: tool builds (con-ron download 15 s, lean4export 6 s, nanoda 16 s), `lake build --no-build` 2 s (`All
targets up-to-date (3358 jobs)` after the whole `lean-check.sh`, self-tests included), restricted export 15 s (3.89 GiB), control
export 3 s, control 4 runs of 1 s or less, nanoda at 4 threads 310 s (9.71 GiB), con-ron at 2 jobs 272 s (9.70 GiB).

```
axiom-gate run headline-theorems-Impl: 909 names (494 extracted defs); equal to the names in .lake/axioms-check-headline-theorems-Impl.lean
axiom-gate run keccak4-theorems-Impl: 6 names (0 extracted defs); equal to the names in .lake/axioms-check-keccak4-theorems-Impl.lean
axiom-gate run fast-verify-theorems-Impl: 83 names (0 extracted defs); equal to the names in .lake/axioms-check-fast-verify-theorems-Impl.lean
axiom-gate run headline-theorems-zeroize-ImplZ: 1093 names (554 extracted defs); equal to the names in .lake/axioms-check-headline-theorems-zeroize-ImplZ.lean
roots: 1983 distinct names from 4 axiom-gate runs; imports (50): Impl.Funs Proofs.FieldFast ... Proofs.FastVerify ImplZ.Funs ProofsZ
restricted export: 274041899 bytes, sha256 0e801fbead564f0335634b19db4b15aa58d8235f9f8087f673f6e81608de0921
EXPORT restricted.ndjson: declarations=28180 records=27084 kinds={'ind': 501, 'ctor': 593, 'rec': 503, 'def': 6375, 'thm': 20170, 'axiom': 3, 'opaque': 31, 'quot': 4} roots=1983 roots_missing=0 axioms=['Classical.choice', 'Quot.sound', 'propext']
EXPORT control.ndjson: declarations=2698 records=2356 ... roots=1 roots_missing=0 axioms=['Classical.choice', 'Quot.sound', 'propext']
tampered: Proofs.add_spec now carries the proof of _private.Init.Prelude.0.System.Platform.getNumBits._proof_1 (line 147296 of 147296; the only line that differs)
PASS control-clean-nanoda: Checked 2698 declarations with no errors
PASS control-clean-conron: con-ron: accepted 2356 declarations (--verified)
REJECTED control-tampered-nanoda: thread 'thread_0' (2865181) panicked at src/tc.rs:1006:71: assertion failed: self.def_eq(u, v) (exit 101)
REJECTED control-tampered-conron: con-ron: rejected: type mismatch in theorem [at theorem Proofs.add_spec, fold position 2356] (--verified) t=0.581s (exit 1)
PASS nanoda-restricted: Checked 28180 declarations with no errors
PASS conron-restricted: con-ron: accepted 27084 declarations (--verified)
kernel replay: 1983 roots, 28180 declarations (27084 records) accepted by nanoda and con-ron --verified with only propext, Classical.choice and Quot.sound; the tampered control was rejected by both
KERNEL REPLAY OK
```

The export grew from 25,677 to 28,180 declarations for twice the roots: the zeroize build shares the specification, Aeneas
and Mathlib dependencies with the default build.

`--olean`:

```
kernel re-check: 98 modules (import closure of Impl Spec Proofs ImplZ ProofsZ: 98; other built workspace modules: 0; KR_DEPS modules: 0), 1 at a time
prefix modules (only import, no constant of their own, so not replayed): Impl ImplZ Proofs ProofsZ ProofsZ.Eq Spec
lean4lean targets: 92 of 98 modules (the rest are the prefix modules above), 1 at a time
lean4lean: 92 processes, summed process time 2019 s, largest resident set 9.80 GiB (Proofs.Witnesses)
slowest modules (seconds, max RSS KB):
  Proofs.Witnesses 1019.18 s 10273700 KB
  Proofs.SampleS 151.21 s 5420996 KB
  Proofs.SampleA 52.17 s 9981736 KB
  Proofs.SkWellFormed 46.08 s 7677344 KB
  Proofs.Encode 34.55 s 2197356 KB
lean4lean wall time: 2022 s
lean4lean: 92 module runs, checked 16740 declarations in total (98 targets of scripts/kernel-recheck.sh; 6 prefix modules with no constant of their own)
KERNEL REPLAY OK
```

The first round's lean4lean scope was the 76 non-root modules of Impl, Spec and Proofs (13,842 declarations). Now it's the 92
non-prefix modules of the five roots' import closure (16,740), the zeroize build included. lean4lean counts one per `addDecl`
call, so an inductive type with its constructors and recursor is one declaration.

lean4lean at its default fuel still stops on the theorem the first round named, so the raised fuel is still needed (a
one-off run of the built lean4lean without the `--config` flags, on the `port-kr-olean` tree):

```
lean4lean found a problem in Proofs.NTTOps:
at Proofs.ScalarVectorNTT_eq: (kernel) deterministic timeout
Command exited with non-zero status 1
7.17 s 1995488 KB
```

### Fault injection

Each fault is injected into a real run. The self-test checks the run's last line and that it stopped before the checkers it
must not reach.

```
self-test pin-lean4export: KERNEL REPLAY FAIL: lean4export: cannot fetch the pinned commit 8554815c2dc6b7abe99ec1f08849c9759ba77940 from https://github.com/leanprover/lean4export
self-test pin-nanoda: KERNEL REPLAY FAIL: nanoda_lib: cannot fetch the pinned commit 7aa17cf6d5aca6a298db935f5a317076db2d1e20 from https://github.com/ammkrn/nanoda_lib
self-test pin-conron-archive: KERNEL REPLAY FAIL: con-ron archive lean-4.35.0-linux.tar.zst: sha256 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d does not match the pin 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f60
self-test pin-conron: KERNEL REPLAY FAIL: con-ron: sha256 60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec does not match the pin 60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8ee0
self-test pin-rust: KERNEL REPLAY FAIL: Rust: 'cargo 1.95.0 (f2d3ce0bd 2026-03-21)' is not the pinned version 1.95.1
self-test gate-mismatch: KERNEL REPLAY FAIL: the names of the run keccak4-theorems-Impl differ from those scripts/check-axioms.sh checked (.lake/axioms-check-keccak4-theorems-Impl.lean)
self-test missing-root: KERNEL REPLAY FAIL: the restricted export is incomplete or has another axiom
self-test control-untampered: KERNEL REPLAY FAIL: the control failed: a checker did not accept the clean control or did not reject the tampered one (see above)
self-test time: 202 s, 8 runs
KERNEL REPLAY SELF-TEST OK: export: every injected fault failed the run at the expected point (8 runs)

self-test pin-lean4lean: KERNEL REPLAY FAIL: lean4lean: cannot fetch the pinned commit ef849dfbd94ab5a6f3ad2793a57b8a1cbe19d920 from https://github.com/digama0/lean4lean
self-test clean fixture: lean4lean: 5 module runs, checked 5 declarations in total (10 targets of scripts/kernel-recheck.sh; 5 prefix modules with no constant of their own) / KERNEL REPLAY OK
self-test hole1: KERNEL REPLAY FAIL: lean4lean rejected or did not finish 1 module(s): Proofs.ZZHole1 (exit 1)
self-test hole2: KERNEL REPLAY FAIL: lean4lean rejected or did not finish 1 module(s): Proofs.ZZHole2 (exit 1)
self-test hole3: KERNEL REPLAY FAIL: lean4lean rejected or did not finish 1 module(s): Proofs.ZZHole3 (exit 1)
self-test hole6: KERNEL REPLAY FAIL: lean4lean rejected or did not finish 1 module(s): Proofs.ZZHole6 (exit 1)
self-test hole7: KERNEL REPLAY FAIL: lean4lean rejected or did not finish 1 module(s): Proofs.ZZHole7 (exit 1)
self-test holeZ: KERNEL REPLAY FAIL: lean4lean rejected or did not finish 1 module(s): ProofsZ.ZZHoleZ (exit 1)
self-test holeO: KERNEL REPLAY FAIL: lean4lean rejected or did not finish 1 module(s): SpecTests.ZZOutThm (exit 1)
self-test extra: KERNEL REPLAY FAIL: lean4lean rejected or did not finish 1 module(s): SpecTests.ZZExtra (exit 1)
self-test root: KERNEL REPLAY FAIL: module(s) that are a prefix of other modules declare constants, which lean4lean cannot replay alone: Proofs (1)
KERNEL REPLAY SELF-TEST OK: olean: every injected fault failed the run at the expected point (11 runs)
```

(The export group is the final re-run at the head, 8 runs; the first box run and the container ran the 6 faults before
`pin-rust` and `gate-mismatch` existed.) The missing-root run deletes the export's declaration of the first name of
`headline-theorems-zeroize.txt` that no other list names (`ProofsZ.mul_shoup_spec`), so the self-test also shows that the zeroize
list is in scope. It requires the line `missing root: <that name>` and `roots_missing=1`, and no control or checker step. The
gate-mismatch run leaves one name out of the keccak4 run's roots; the comparison with the axiom gate's input file must fail before
the export. The pin-rust run expects another Rust version than the one cargo reports, and must fail before nanoda is built. The control-untampered run requires both clean controls accepted, `NOT REJECTED control-tampered-nanoda: rc=0` and
`NOT REJECTED control-tampered-conron: rc=0`, and no step of the long checks. Each pin run requires that no export or checker step
ran. Each fixture attack requires lean4lean's own `lean4lean found a problem in <module>` and a nonzero status for exactly that
module. The fixtures are those of `scripts/kernel-recheck.sh --self-test` (an unchecked `False` by `debug.skipKernelTC`, by
`addDeclCore` without the check, by a macro, by `command_elab`, by a lakefile `-D`, in a ProofsZ module, in a SpecTests module a
Proofs module imports, and in a built module outside the import closure).

Not injected: an export with an axiom besides the three (the analysis fails on it, the same code path as a missing root), and
a rejection of the main export by nanoda or con-ron (the verdict uses the same `accept` check whose failure the
control-untampered run shows from the other side).

## Container measurement

A container shaped like the free runner: `docker run --memory 16g --memory-swap 16g --cpus 4`, image `ci-sim:24.04` (Ubuntu
24.04), in the foreground of an rx job on the shared build box. It was cold: a fresh copy of the checkout without `.lake`, and a
fresh `HOME` with its own elan (v4.2.4, as in `setup-lean`), Lake packages, rustup (no toolchain, as on the runner) and cargo
home. The driver is `scripts/kernel-replay-sim.sh`. Memory is the largest `anon` of the container's cgroup, sampled every 5 s.
`memory.current` reaches the 16 GiB cap from page cache alone, so it isn't a measure of need.

| phase | wall | max anon | load (1 min, start → end) | result |
|---|---|---|---|---|
| build: `lake exe cache get`, then `LEAN_NUM_THREADS=2 lake build Impl Spec Proofs ImplZ ProofsZ` | 1349 s (the build alone 19:53, largest process 10.40 GiB) | 12.95 GiB | 16.50 → 8.22 | `Build completed successfully (3359 jobs)` |
| default mode (the `lean` job's step) | 632 s | 9.24 GiB | 8.22 → 10.83 | `KERNEL REPLAY OK` |
| self-tests, both groups (before `pin-rust` and `gate-mismatch`) | 533 s, 17 runs | 1.06 GiB | 10.41 → 9.70 | `KERNEL REPLAY SELF-TEST OK: export olean` |
| `--olean` (lean4lean) | 2731 s (lean4lean 2699 s) | 8.01 GiB; largest process 9.77 GiB (Proofs.Witnesses, 988 s) | 9.70 → 11.80 | `KERNEL REPLAY OK` |

The first container (build and default mode) ended with `memory.peak=16.00 GiB` (page cache) and `memory.events: ... oom 0
oom_kill 0`. Disk after the build: `.elan` 2.8 GB, `.rustup` 585 MB, `.cargo` 42 MB, `lean/.lake` 8.0 GB.

The second container (self-tests and `--olean`, on the same tree) ended with `memory.peak=10.09 GiB` and `memory.events: ... oom 0
oom_kill 0`. `--olean` in the container:

```
lean4lean: 92 processes, summed process time 2696 s, largest resident set 9.77 GiB (Proofs.Witnesses)
lean4lean wall time: 2699 s
lean4lean: 92 module runs, checked 16740 declarations in total (98 targets of scripts/kernel-recheck.sh; 6 prefix modules with no constant of their own)
KERNEL REPLAY OK
PHASE olean rc=0 wall=2731s max_anon=8.01 GiB max_memory.current=10.07 GiB load_end=11.80 9.43 7.10
```

Default mode in the container, by step (GNU time):

| step | wall | max RSS |
|---|---|---|
| tools: con-ron download 1 s, lean4export build 8 s, `rustup toolchain install 1.95.0` 8 s, nanoda build 16 s | 33 s, plus clones and unpacking | 1.49 GiB |
| `lake build --no-build Impl Spec Proofs ImplZ ProofsZ` | 11 s | 0.84 GiB |
| restricted export + control export | 17 s + 3 s | 3.81 GiB |
| control: clean and tampered, both checkers | 4 runs, ≤ 1 s each | 0.11 GiB |
| nanoda, 4 threads | 287 s | 9.67 GiB |
| con-ron `--verified --jobs=2` | 259 s | 10.29 GiB |

```
PASS nanoda-restricted: Checked 28180 declarations with no errors
PASS conron-restricted: con-ron: accepted 27084 declarations (--verified)
kernel replay: 1983 roots, 28180 declarations (27084 records) accepted by nanoda and con-ron --verified with only propext, Classical.choice and Quot.sound; the tampered control was rejected by both
KERNEL REPLAY OK
PHASE export rc=0 wall=632s max_anon=9.24 GiB max_memory.current=15.38 GiB load_end=10.83 10.54 10.95
memory.peak=16.00 GiB memory.events: low 0 high 0 max 2497 oom 0 oom_kill 0 oom_group_kill 0 sock_throttled 0
```

## Decision

* **Default mode stays in the `lean` job of `ci.yml`.** 632 s in the container; scaled by 1.27 (the first GitHub run of the
  `lean` job against the same kind of container measurement) that's about 13.4 minutes, under the 20-minute limit. Its peak, 9.24
  GiB anonymous, is below the build's 12.95 GiB. The 1.27 factor is an estimate, and no GitHub run has been made yet.
* **`--olean` and the self-tests: the new weekly job `kernel-replay-olean` of `lean.yml`.** The lean4lean group of the self-test
  runs before the build, then the build, the lean4lean replay, and the export group of the self-test (which needs the build).
  In the container: build 1349 s, self-tests 533 s, lean4lean 2731 s, about 77 minutes; scaled by 1.27 and with setup, about
  1 h 40 min on GitHub, inside the job's 240-minute timeout. Each process stays under 10 GiB, one at a time.
* **Not run on the final tree:** the `repo-checks` steps `cfg-expanded` and `cfg-expanded-selftest` fail on the build box
  because the box's managed Cargo target directory puts the `cfg-expanded` binary somewhere other than
  `scripts/cfg-expanded/target/release/`. This port changes none of their inputs. The other 16 steps of that matrix passed
  with `scripts/ci.sh --strict --only <step>`.
