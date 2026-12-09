# Statement lock, Spec-Change trailer, xspec in CI (2026-12-08)

> **Measured on a stale base, and partly not ported.** Every number in this file was measured on the tree named below, a
> branch later merged into `assurance/replay-vacuity` (head 78a8d21, base 404a0ca of 2026-12-03), before main gained the fused
> Montgomery verify (#18), the zeroize build (#20) and the 4-way ExpandA (#21). It is ported from 78a8d21 unchanged below this
> note, as history. The statement lock
> (`lean/statements.lock`, `scripts/statement-lock.sh`) and the xspec sync step it describes were **not** ported to main:
> main's statement pins (`lean/statement-pins.txt`, `scripts/statement-pin.sh`) and its own `xspec-sync` step cover them. The
> Spec-Change trailer gate was ported with its target changed to the statement pins, and the weekly xspec job was ported and
> re-measured on main (689 s, 8.3 GiB): `bench/results/2026-12-09-port.md`, section 1.

Tree: commit `4a4cc51` plus this branch (`feat/lock-theorem-spec-gates`). Linux build box (60 vCPU, 235 GB, shared with
other jobs); containers from the `ci-sim:24.04` image (Ubuntu 24.04) with `--memory 16g --memory-swap 16g --cpus 4`, the
shape of the free `ubuntu-latest` runner.

## 1. Statement lock (`scripts/statement-lock.sh`, `lean/statements.lock`)

What it locks, for the 497 distinct names of `lean/headline-theorems.txt`, `lean/fast-verify-theorems.txt` and
`lean/keccak4-theorems.txt` (read with `VacuityAudit.readList` over `VacuityAudit.defaultLists`, the fixed three lists; `VacuityAudit.listFiles` can be redirected by `VACUITY_LISTS` for the vacuity self-test, so the lock does not use it):

* per statement, the SHA-256 of a structural serialization of the type `Expr` (a DAG of every constant, universe level,
  literal, binder info, `let` and projection; binder names and `mdata` left out, nodes shared canonically, so the digest is
  alpha-invariant) and the type pretty-printed in full on one line (`pp.fullNames`, binder types, `pp.proofs`,
  `pp.deepTerms`, `pp.maxSteps` 10^9, width 10^8; implicit arguments, instances and coercion functions hidden, which the
  digest covers);
* the closure: 415 constants reachable from those types through types and definition bodies, named under `Proofs` or
  `Spec` or declared in a module under `Proofs` or `Spec` (340 definitions, 47 theorems with type only, 14 inductive types,
  14 constructors), each with its kind, a header (universe parameters, safety, inductive shape) and digests of type and
  value. It includes `Proofs.Params.Std`, `Proofs.bytesA`, `Proofs.bytes` and the `Proofs.Repr*` relations;
* 584 external names reached (Impl 233, Aeneas 53, Mathlib, Batteries and core), by name only;
* the SHA-256 of the bytes of `lean/Spec.lean` and the nine files of `lean/Spec/`.

The lock is 381,592 bytes. No pretty form contains `⋯` (elision), and no name contains `_hyg` or `_@` (hygiene). The
longest pretty line is 1,490 characters.

### Determinism

The golden was generated on the box host (default `LEAN_NUM_THREADS`). Two checks regenerated it byte for byte.

An independent cold build: a fresh snapshot of the branch, no `lean/.lake/build`, `LEAN_NUM_THREADS=2 lake build` as in
the `lean` job of ci.yml (19 min 48 s, load 12 to 15), then the gate:

```
STATEMENT LOCK SELF-TEST (fixtures) OK: a, b, c and d each fail the gate on exactly the changed entry
STATEMENT LOCK SELF-TEST (spec) OK: the unedited copy matches the golden hashes, and the edit of lean/Spec/Conversion.lean fails on exactly that file
STATEMENT LOCK OK: 497 statements, 415 closure constants, 584 external names and 10 specification files match statements.lock
statement lock: self-test 33 s, check 9 s
```

The generator in the runner-shaped container with `LEAN_NUM_THREADS=1`, on the tree that produced the golden (box load 7.8
at the start, 7.0 at the end):

```
STATEMENT LOCK OK: 497 statements, 415 closure constants, 584 external names and 10 specification files match statements.lock
statement lock: self-test 35 s, check 9 s
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:44.10
	Maximum resident set size (kbytes): 4015960
cgroup memory.peak 668368896
```

Run time on the host (load 5 to 12): 38 s (self-test 29 s, check 9 s). One `lake env lean` run of the assembled file is
about 6 s, mostly the import, so the five fixture runs of the self-test are cheap.

### Self-test (runs every time, inside the gate)

Five fixture variants are written into the generated file (`Proofs.LockFixture`, fixture list of six names), each rendered
and compared with the same code as the real lock; each variant must fail on exactly the entry it changes:

```
self-test (a) one hypothesis (h : 0 < x) added: compare against the base fixture lock
  expected: STATEMENT LOCK FAIL: 1 entry of .lake/statement-lock/fixture-a.lock differs from .lake/statement-lock/fixture-base.lock
  expected:   theorem Proofs.LockFixture.hyp: changed pp,type
  ok (a): the gate failed on exactly ["theorem Proofs.LockFixture.hyp: ['pp', 'type']"]
self-test (b) a literal changed far inside a long statement: compare against the base fixture lock
  expected: STATEMENT LOCK FAIL: 1 entry of .lake/statement-lock/fixture-b.lock differs from .lake/statement-lock/fixture-base.lock
  expected:   theorem Proofs.LockFixture.deep: changed pp,type
  the pretty forms (824 characters) first differ at character 811; a 600-character truncation would hide it: True
  ok (b): the gate failed on exactly ["theorem Proofs.LockFixture.deep: ['pp', 'type']"]
self-test (c) only an implicit argument / only an instance changed: compare against the base fixture lock
  expected: STATEMENT LOCK FAIL: 2 entries of .lake/statement-lock/fixture-c.lock differ from .lake/statement-lock/fixture-base.lock
  expected:   theorem Proofs.LockFixture.implicitArg: changed type
  expected:   theorem Proofs.LockFixture.instArg: changed type
  ok (c): the gate failed on exactly ["theorem Proofs.LockFixture.implicitArg: ['type']", "theorem Proofs.LockFixture.instArg: ['type']"]
self-test (d) the body of a Proofs definition used by a statement changed: compare against the base fixture lock
  expected: STATEMENT LOCK FAIL: 1 entry of .lake/statement-lock/fixture-d.lock differs from .lake/statement-lock/fixture-base.lock
  expected:   closure Proofs.LockFixture.bound: changed value
  ok (d): the gate failed on exactly ["closure Proofs.LockFixture.bound: ['value']"]
STATEMENT LOCK SELF-TEST (fixtures) OK: a, b, c and d each fail the gate on exactly the changed entry
self-test (e) one digit of lean/Spec/Conversion.lean changed in a temporary copy: [(('spec', 'lean/Spec/Conversion.lean'), 'changed sha256')]
STATEMENT LOCK SELF-TEST (spec) OK: the unedited copy matches the golden hashes, and the edit of lean/Spec/Conversion.lean fails on exactly that file
STATEMENT LOCK SELF-TEST OK (30 s)
```

In (c) the pretty forms are checked to be identical (`([] : List Nat).length = 0` against `List Int`, and `2 + 2 = 4`
through `instHAdd` against `@instHAdd Nat ⟨Nat.add⟩`), and an `anchor` theorem keeps the external names the same, so only
the digest can see the change. In (d) the statement record is checked to be unchanged. The first version of (c) also
changed the external name set (`Int`, `Add.mk`, `Nat.add` added) and the self-test rejected it as not isolating the digest;
the anchor fixed that.

### Realistic injection (once, on the box; not in the gate)

`Proofs.sample_in_ball_premise_satisfiable` (`lean/Proofs/SampleBallWitness.lean`, imported only by the root
`Proofs.lean`), in the box snapshot only: `(hextra : 1 = 1)` added after the name; its `by` proof needed no change (an
unused-variable lint). `lake build Proofs.SampleBallWitness Proofs`: 18.6 s. Then the gate against the committed golden:

```
STATEMENT LOCK FAIL: 1 entries of .lake/statement-lock/statements.lock.new differ from statements.lock
  theorem Proofs.sample_in_ball_premise_satisfiable: changed pp,type
-  pp: ∃ (ρ : Aeneas.Std.Slice Aeneas.Std.U8) (c : Spec.RPoly) (fuel : ℕ), Spec.SampleInBall Spec.ML_DSA_44 fuel (Proofs.bytes ρ) = Option.some c
+  pp: 1 = 1 → ∃ (ρ : Aeneas.Std.Slice Aeneas.Std.U8) (c : Spec.RPoly) (fuel : ℕ), Spec.SampleInBall Spec.ML_DSA_44 fuel (Proofs.bytes ρ) = Option.some c
```

(The wording is now "1 entry ... differs".) After restoring the file and rebuilding, the gate printed `STATEMENT LOCK OK`
again.

### Done-gate

`scripts/lean-check.sh` (full run, no module arguments) on the box snapshot of this branch, the statement lock between the
no-decls self-test and the reachable-declaration count:

```
NO-DECLS GATE OK
no-decls self-test OK: the Lean scan reported axiom, opaque, implemented_by, extern, sorry and native_decide in an injected Impl module and an axiom in a compiled root module, and refused an unbuilt module; the text scan named the injected module, the root module and a partial def in an unbuilt module
STATEMENT LOCK SELF-TEST (fixtures) OK: a, b, c and d each fail the gate on exactly the changed entry
STATEMENT LOCK SELF-TEST (spec) OK: the unedited copy matches the golden hashes, and the edit of lean/Spec/Conversion.lean fails on exactly that file
STATEMENT LOCK OK: 497 statements, 415 closure constants, 584 external names and 10 specification files match statements.lock
statement lock: self-test 30 s, check 9 s
REACHABLE OK
...
FEATURE-INDEPENDENCE OK
LEAN CHECK OK: 
```

Caveat, not caused by this branch: at `4a4cc51` a full `scripts/lean-check.sh` on a fresh tree fails before the statement
lock, in `scripts/check-no-decls.sh`, because the vacuity spike added `lean/Proofs/Vacuity/{MixedBounds,Outcomes,PreparedKeys}.lean`,
which no build root imports:

```
NODECLS FAIL (env): module Proofs.Vacuity.MixedBounds has no built .olean and is not an allowed unbuilt module (import it from its root or delete it)
NODECLS FAIL (env): module Proofs.Vacuity.Outcomes has no built .olean and is not an allowed unbuilt module (import it from its root or delete it)
NODECLS FAIL (env): module Proofs.Vacuity.PreparedKeys has no built .olean and is not an allowed unbuilt module (import it from its root or delete it)
NO-DECLS GATE FAIL
```

The run above built those three modules by hand first (`lake build Proofs.Vacuity.MixedBounds Proofs.Vacuity.Outcomes
Proofs.Vacuity.PreparedKeys`, 40 min 49 s, almost all of it PreparedKeys, on a busy box) and changed no file.

## 2. Spec-Change trailer (`scripts/check-spec-trailer.sh`)

The four new or changed steps also pass on Ubuntu 24.04 (`ci-sim`, bash 5.2.21, git 2.43.0), as the repo-checks job runs
them: `CI SUMMARY: 4 passed, 0 failed, 0 skipped` for `--strict --only xspec-sync,spec-trailer,spec-trailer-selftest,ci-selftest`.

```
ok (no-trailer): want FAIL, got: SPEC TRAILER FAIL: lean/statements.lock changed in <base>...no-trailer, but no commit of <base>..no-trailer has a trailer Spec-Change: initial, tightening, weakening, refactor
ok (bad-value): want FAIL, got: SPEC TRAILER FAIL: 1 Spec-Change trailer(s) with a value other than initial, tightening, weakening, refactor
ok (bad-case): want FAIL, got: SPEC TRAILER FAIL: 1 Spec-Change trailer(s) with a value other than initial, tightening, weakening, refactor
ok (in-body): want FAIL, got: SPEC TRAILER FAIL: lean/statements.lock changed in <base>...in-body, but no commit of <base>..in-body has a trailer Spec-Change: initial, tightening, weakening, refactor
ok (valid): want OK, got: SPEC TRAILER OK: lean/statements.lock changed in <base>...valid, with 1 valid Spec-Change trailer(s)
ok (valid-weakening): want OK, got: SPEC TRAILER OK: lean/statements.lock changed in <base>...valid-weakening, with 1 valid Spec-Change trailer(s)
ok (unchanged): want OK, got: SPEC TRAILER OK: lean/statements.lock unchanged in <base>...unchanged (0 Spec-Change trailer(s) in the range)
SPEC TRAILER SELF-TEST OK: lock changed without a trailer, a bad value, a wrong-case value and a trailer outside the last paragraph fail; valid trailers and an unchanged lock pass
```

On this branch's real range (the commit that adds `lean/statements.lock` carries `Spec-Change: initial`):

```
$ SPEC_EVENT=pull_request SPEC_BASE=4a4cc51 SPEC_HEAD=HEAD bash scripts/ci.sh --strict --only spec-trailer
  022018960176 Spec-Change: initial
SPEC TRAILER OK: lean/statements.lock changed in 4a4cc51...HEAD, with 1 valid Spec-Change trailer(s)
CI SUMMARY: 1 passed, 0 failed, 0 skipped (Lean gate not run; pass --lean)
```

and on a throwaway branch from `4a4cc51` with the same lock committed without a trailer:

```
SPEC TRAILER FAIL: lean/statements.lock changed in 4a4cc51...HEAD, but no commit of 4a4cc51..HEAD has a trailer Spec-Change: initial, tightening, weakening, refactor
```

Without a range, `spec-trailer` passes as a no-op unless the event is a pull request:

```
spec-trailer: no pull request range (SPEC_BASE and SPEC_HEAD unset, event 'none'), so nothing to check: passes as a no-op
$ SPEC_EVENT=pull_request bash scripts/ci.sh --strict --only spec-trailer
SPEC TRAILER FAIL: SPEC_BASE='' SPEC_HEAD='': both are needed on a pull request
```

## 3. xspec

`bash scripts/ci.sh --strict --only xspec-sync`: `vendored Spec is identical to lean/Spec`.

Cold build (`scripts/xspec/measure-cold.sh`, container `--memory 16g --memory-swap 16g --cpus 4`, fresh HOME so elan, the
v4.34.0 toolchain, the Mathlib v4.34.0 cache and ocaml-pq were all fetched or built from nothing, `XSPEC_WORK` under the
scratch directory; box load 13.5 at the start, 7.9 at the end):

```
tracked xspec files: 50, digest 2275c9041d092781
PHASE elan: wall 0:01.28, max RSS 0.01 GB
PHASE setup: wall 9:27.39, max RSS 10.05 GB
PHASE build: wall 2:16.83, max RSS 7.40 GB
checked: 144  reported: 144  axioms used: ['Classical.choice', 'Quot.sound', 'propext']
AXIOM GATE OK
PHASE axioms: wall 0:10.35, max RSS 6.74 GB
vendored Spec is identical to lean/Spec
TOTAL wall: 716 s
cgroup memory.peak: 16.00 GB
max sampled anon: 7.44 GB
oom 0
oom_kill 0
disk: home 3.4G, xwork 8.8G, xspec/.lake/build 153M
TRACKED XSPEC FILES UNCHANGED
```

The digest of the tracked xspec files before the build (`2275c9041d092781`) is the one `git ls-files xspec | shasum -a 256`
gives on the checkout, and it was the same after. `memory.peak` sits at the cap because page cache fills it; the anonymous
memory stayed at 7.4 GB and there was no out-of-memory event. 716 s and 7.4 GB fit the 6 h and 16 GB of the free runner with
a wide margin, so `.github/workflows/lean.yml` has a new weekly and `workflow_dispatch` job `xspec`. The scratch (13 GB)
was deleted afterwards.
