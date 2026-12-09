> **Ported history.** Measured on the stale base 404a0ca (branch `assurance/replay-vacuity`, 2026-12-08), three theorem
> lists, before main added the fused Montgomery verify (#18), the zeroize build (#20) and the 4-way ExpandA (#21). The numbers
> below are kept as history. The re-run on the current base (four lists, the zeroize build's included) is
> `bench/results/2026-12-09-vacuity.md`.

# Vacuity audit of the theorem lists, 2026-12-08

Question: can any proved theorem in `lean/headline-theorems.txt` (412), `lean/fast-verify-theorems.txt` (79) or
`lean/keccak4-theorems.txt` (6) be vacuous, true only because its hypotheses can never all hold or because its conclusion is
trivial? This is a spike: evidence plus a recommendation. Nothing in `lean/Proofs.lean`, `lakefile.toml` or the lists changed.
Tree: branch `fix/autopsy-findings` at 404a0ca, built on the build box (`lake build Impl Spec Proofs`:
`Build completed successfully (3337 jobs)`, `Exit status: 0`, 0 `error:`/`sorry` lines).

**Short answer.** No theorem was found to be vacuous. 189 of the 329 statements with a hypothesis now have a kernel-checked
instance that satisfies all of their hypotheses at once (146 of 183 with only input preconditions, 43 of 146 with a hypothesis on
another computation's result). Every mutation of the model or the spec broke a proof. Three things are weaker than
`docs/assurance.md` §1 suggests or are worth fixing:

* **V-1, trivial conclusion.** `verify_internal_x4_{44,65,87}_eq` (fast-verify list) holds by `rfl`. `api.verify_internal_NN` is
  by definition the 4-way call the theorem compares it with. The real content is in `verifyInternalX4API_eq` and
  `verify_internal_x4_eq` (with a `Params.Std` premise).
* **V-2, the `*_exact` theorems are premise-free only at the top level.** Parts (b) and (c) are implications
  (`Spec… = some b → Rust = ok b`, `Rust = ok b → ∃ F, Spec… = some b`). All three parts would hold if the Rust always diverged
  and the spec always returned `none`. Kernel-checked instances of the antecedents exist only for some outcomes and some
  parameter sets (table in section 4). The rest rests on the KATs and tests, not on a proof.
* **V-3, `Exhausted` has no witness.** Nine theorems assume `Sign.Exhausted` (all κ attempts rejected). Evaluating it needs
  about 16 384 signing attempts in the kernel, which is out of reach. These theorems stay unwitnessed, as §1.6 already says.

## 1. Tool

* `scripts/vacuity-audit.sh` with `scripts/vacuity-audit.lean` (Lean metaprogram, run by `lake env lean` against the built
  libraries) and `scripts/vacuity-audit.py` (classifier). Inventory mode: one JSON line per listed name, with the binder
  telescope of the statement (no unfolding), each hypothesis's features, conclusion probes, and the premise-free theorems whose
  proof terms reach it. Run: `VACUITY_LEAN_DIR=… scripts/vacuity-audit.sh OUT`. Box log: `VACDONE 497`,
  `VACUITY AUDIT LEAN OK: 497 statements`, wall 1:59. The output has 0 `VACERR` and 0 `VACMISSING` lines.
* Witness mode (`--witness`): for each statement with a hypothesis, walk the binders, make each data binder a metavariable, and
  pre-pass the hypotheses to infer forced values. That covers `Params.Std`/`Params.Valid` unified with ML-DSA-44, 65 or 87,
  `↑x = c` for scalars, `l.length = n` and `c < s.length` for lists and slices, and the closed side of an `Option`/`RustM`
  equation (`whnf`). Then each hypothesis is solved by splitting `∧`/`∨`/one-constructor `Prop` structures, unfolding
  `Proofs`/`Spec` definitions, defaults (zero arrays, `Nat` ∈ {0, 1, 512}), and `decide +kernel`, `rfl`, `omega` or `simp`.
  A success is added with `addDecl` as `VacuityWitness.<name> : H₁[v] ∧ … ∧ Hₖ[v]`, a closed proposition checked by the kernel.
  Its axioms are collected, and anything outside `propext`, `Classical.choice`, `Quot.sound` is rejected (one earlier round
  had let a `sorry` through an elaboration error; this check now catches it). The statement is derived mechanically from the
  theorem's type, so it cannot drift from the theorem. Run as 3 shards (`VACUITY_SHARD=i/3`) under a 30 GB address-space cap
  (`ulimit -v`). A statement whose attempt exhausts memory is recorded as `crash` and the run resumes after it.
  `scripts/vacuity-audit.skip` seeds the 13 known ones. Box logs: `VACUITY WITNESS DONE: 45 ok, 57 fail, 16 crash`
  (`511.41 s, 19729180 KB, exit 0`), `48 ok, 53 fail, 15 crash` (`509.22 s, 19759148 KB, exit 0`), `50 ok, 58 fail, 13 crash`
  (`309.09 s, 12677932 KB, exit 0`). The crash counts include the 13 seeded names in each shard. Over the 329 statements
  that makes 143 ok, 168 fail and 18 crash. Every ok line's axioms are a subset of the standard three (105 all three, 25
  `[propext]`, 8 `[propext, Quot.sound]`, 5 none; `grep -c sorryAx` on ok lines: 0).
* Hand-written witnesses (not imported by `lean/Proofs.lean`; `lake env lean <file>`):
  `lean/Proofs/Vacuity/Outcomes.lean` (3.0 s), `lean/Proofs/Vacuity/MixedBounds.lean` (2.8 s),
  `lean/Proofs/Vacuity/PreparedKeys.lean` (56 kernel `RejNTTPoly` evaluations, 2245.82 s and 13.2 GB on the box; see section
  3.3). Each ends with
  `#print axioms`. Outcomes and MixedBounds: every declaration `depends on axioms: [propext, Classical.choice, Quot.sound]`
  (`blkT_getD_full_edge`: `[propext, Quot.sound]`), `exit=0`, no `error:` line.
* `scripts/vacuity-audit.witnessed` maps theorems to the hand-written and weekly witnesses.

Full reproduction on the box, from a tree with `lake build Impl Spec Proofs` done:
`scripts/vacuity-audit.sh OUT && for i in 0 1 2; do VACUITY_SHARD=$i/3 VACUITY_SKIP_SEED=scripts/vacuity-audit.skip
scripts/vacuity-audit.sh --witness W$i; done && python3 -I scripts/vacuity-audit.py OUT --witnessed scripts/vacuity-audit.witnessed --witness W0 W1 W2 --detail`.

## 2. Inventory (step 1)

Classes come from the binder telescope of each statement:

* **A**: no hypothesis anywhere.
* **A\***: no top-level hypothesis, but a conjunct of the conclusion is an implication (the `*_exact` and `*_partial` API
  theorems).
* **B**: every hypothesis is a precondition on inputs: bounds, lengths, `Canonical`/`Repr*`, `Params.Std`/`StdParams`,
  `SignBuf` (the κ budget), loop invariants.
* **C**: at least one hypothesis is about the result of another computation: an equation at `Option _`/`RustM _`, `Exhausted`,
  `dspec`, `ShakeAbs`/`ShakeSqz`.

| list | A | A\* | B | C | total |
|---|---|---|---|---|---|
| headline | 109 | 36 | 135 | 132 | 412 |
| fast-verify | 16 | 3 | 46 | 14 | 79 |
| keccak4 | 4 | 0 | 2 | 0 | 6 |
| all | 129 | 39 | 183 | 146 | 497 |

Hypothesis shapes (number of theorems with at least one): bound 131, value equation 115, parameters 92, spec result 84,
`Repr*` 50, Rust result 44, compound (`∧`/`∨`/`∃`) 34, invariant 21, sponge state 9, `Exhausted` 9. 37 conclusions are
partial-correctness (`dspec`, by design: the `*_partial` theorems).

## 3. Satisfiability evidence (steps 2 and 3)

| class | (a) kernel-checked witness | (b) reached from `*_exact` only | (c) none |
|---|---|---|---|
| B (183) | 146: automatic 141, MixedBounds 5 | 31 | 6 |
| C (146) | 43: PreparedKeys 36, weekly `witness-check.sh` 4\*, automatic 2, in-list `rej_ntt_poly_premise_satisfiable` 1 | (not counted) | 103 |

\* `keygen_44_correct` (by `TopWitness.keygen_44_nonvacuous`), and `correct_44`, `sign_44_correct_some` and `verify_44_correct` (by
`TopWitnessCorrect.correct_44_nonvacuous`). I read both statements: each gives a concrete `ξ`, `m`, `ctx`, `rnd` with
`Spec.KeyGen … = some`, `Spec.Sign … = some σ₀` and `Spec.Verify … = some true`, which are exactly those theorems' hypotheses.
`witness-check.sh` was not re-run here (it takes 2 h 17 min). The last recorded pass is
`WITNESS CHECK OK: Proofs.TopWitnessCorrect: Build completed successfully (3324 jobs), 146 names checked, AXIOM GATE OK` on b1f47e0
(`docs/assurance-history.md`). That is 106 commits before this tree.

**(b) is weak evidence.** A theorem counts as (b) when the constant walk of a premise-free `*_exact` proof term reaches it
and no hypothesis is a result equation. That shows the proof uses it at a call site whose local context supplies the
hypotheses. It does not show that the context is consistent: the walk cannot see a use on a dead branch. Class C theorems are
never put in (b), because `verify_44_exact` hands its own antecedent `hs` to `verify_44_correct`, so reaching a lemma
discharges nothing there. The 31 (b) theorems are mostly lemmas whose binders carry `Repr*` relations the generator did not
infer (`hint_bit_pack_spec`, `pk_encode_spec`, `verify_core_spec`, …), the 3-lane and 4-lane sponge lemmas (`tr_*`, `rej3_*`,
`absorb_block_lane3_spec`), and 3 that exhausted memory (`keccak_step_lanes`, `rej_x4_body_spec`, `rej_x4_loop_spec`).

### 3.1 Category (c)

B (6): `w1_encode_spec`, `sig_encode_spec`, `sig_encode_signed_spec`, `Verify.w1_encode_spec_long`, `expand_a_x4_partial`
(generator gaps: a `ReprIntVec`/`ReprVec` output, `↑K = sp.k` not inferred), and `verify_internal_correct_of_isSome`
(a hypothesis `(Spec.Verify_internal …).isSome`).

C (103), grouped by the first spec or sponge function named in a hypothesis (computed from the classifier output):

| n | hypothesis on | theorems |
|---|---|---|
| 10 | `Spec.ExpandA` | `expand_a_spec`, `expand_a_spec_valid`, `SampleA.ExpandA_mono`, `verify_of_samplers`, `keygen_of_samplers`, `Verify.prepare_vk_spec`, `verify_decoded_partial`, `Sign.prepare_sk_spec`, `sign_prepared_partial`, `expandA_ent` |
| 9 | `Sign.Exhausted` | `Sign.sign_internal_spec_none`, `Sign.exhausted_spec_none`, `API.sign_exhausted_spec_none`, `sign_{44,65,87}_correct_exhausted`, `sign_internal_{44,65,87}_correct_exhausted` |
| 8 | a `none` result | `sign_{44,65,87}_none_only_if`, `sign_internal_{44,65,87}_none_only_if` (Rust returns `ok none`), `Verify.verify_of_sigDecode_none`, `Sign.exhausted_of_rejects` |
| 8 | `Spec.RejNTTPoly` | `SampleA.RejNTTPoly_mono`, `rej_ntt_poly_x4_spec`, `rej_ntt_poly_x3_tr_spec`, `tr_body_term`, `tr_loop_term`, `expand_a_x4_term`, `expand_a_from_x4_term`, `expand_a_tr_into_x4_term` |
| 6 | `Spec.SampleInBall` | `sample_in_ball_spec`, `SampleInBall_ternary`, `Corr.SampleInBall_weight`, `Corr.SampleInBall_ball`, `PartialSign.sampleInBall_fuel_mono`, `Verify.verify_decoded_spec` |
| 6 | `Spec.KeyGen_internal` | `keygen_internal_spec`, `keygen_internal_correct`, `KeyGen.keygen_some`, `correct_internal`, `skWellFormed_keygen`, `skConsistent_keygen` |
| 6 | `Spec.Verify_internal` | `verify_internal_spec`, `verify_internal_correct`, `Verify.verify_some`, `verify_internal_{44,65,87}_correct` |
| 5 | `Spec.KeyGen` (with Sign, Verify) | `keygen_{65,87}_correct`, `correct_external`, `correct_65`, `correct_87` |
| 5 | `ShakeAbs` | `absorb_spec`, `finalize_spec`, `absorb_two_spec`, `absorb_append_eq`, `ShakeAbs.unique` |
| 4 | `ShakeSqz` | `squeeze_spec`, `squeeze_G_spec`, `squeeze_H_spec`, `squeeze_twice_spec` |
| 4 | `Spec.RejBoundedPoly` | `rej_bounded_poly_spec`, `RejBoundedPoly_bounded`, `PartialSampleS.RejBoundedPoly_mono`, `PartialSampleS.ExpandS_of_samplers` |
| 4 | `Spec.Sign_internal_bounded` | `Sign.sign_internal_spec_some`, `sign_internal_{44,65,87}_correct_some` |
| 4 | `Sign.loopRes` | `Sign.sign_internal_core`, `Sign.sign_loop_spec`, `PartialSign.loopRes_fuel_mono`, `Sign.sign_prepared_core` |
| 4 | a generic `dspec` | `loop.dspec_rel`, `loop.dspec_inv`, `loop.dspec_ghost`, `rustM_eq_of_partial` |
| 4 | `skConsistentR` | `pk_from_sk_spec`, `pk_from_sk_{44,65,87}_total` |
| 2 | `Spec.ExpandS` | `expand_s_spec`, `PartialSampleS.ExpandS_mono` |
| 2 | `Spec.Verify` | `verify_{65,87}_correct` |
| 2 | `Spec.Sign` | `sign_{65,87}_correct_some` |
| 10 | other | `Sign.attempt_spec` (`attemptAt … = some`), `foldlM_fuel_mono`, `SampleInBall_of_runTo` (`runTo … = some`), `skConsistent_sound`, `rustM_div_iff`, `verify_internal_prepared_eq` (`prepare_vk … = ok`), `sign_internal_prepared_eq` (`prepSk … = ok`), `rej_ntt_cands8_spec`, `rej_ntt_block_x4_spec`, `rej_ntt_lane_x4_spec` (`LaneInv`) |

**Partial coverage.** Several C rows have per-hypothesis witnesses already in the headline list, but not joint ones.
`rej_ntt_poly_premise_satisfiable`, `expand_a_premise_satisfiable`, `sample_in_ball_premise_satisfiable`,
`rej_bounded_poly_premise_satisfiable` and `expand_s_premise_satisfiable(_65)` witness the sampler equation for ML-DSA-44
(and 65 for ExpandS). The other hypotheses of `expand_a_spec`, `sample_in_ball_spec` and the rest constrain only `ip K L sp`,
so the joint instance follows by combining them with `ML_DSA_44_std`. Nobody has written that combination as a theorem.
The weekly `lean/witness-theorems.txt` has the same kind of ML-DSA-44 pieces for the larger computations:
`TopWitness.expandA_44_isSome`, `expandS_44_isSome`, `keygen_44_isSome`, `sib_lit` (`SampleInBall … = some`), `attempt0`
(`Sign.attemptAt … = some`) and `sign_lit_isSome`. Those pieces give ML-DSA-44 instances of the result hypotheses of the
`Spec.ExpandA`, `Spec.ExpandS`, `Spec.KeyGen`, `Spec.SampleInBall`, `Sign.attemptAt` and `Spec.Sign` rows above. They are not
counted as (a), because no theorem states the joint instance of the generic statement.
The generic theorems over `I`, `T`, `P`, `x` (`loop.*`, `rustM_*`, `foldlM_fuel_mono`) are lemma schemas whose hypotheses
are about caller-supplied predicates. They are satisfiable trivially (a terminating body), but the generator does not
construct functions.

### 3.2 Leaf witnesses where bounds interact (step 3)

The automatic generator gave kernel-checked instances for the field arithmetic (`mul_shoup_spec`, `mont_reduce_spec`,
`barrett_reduce_spec`, `add/sub_spec`), the NTT (`ntt_correct`, `ntt_inverse_correct`), rounding (`power2round_spec`,
`decompose_spec`, `use_hint_g32_spec` on ML-DSA-65, `use_hint_g88_spec`, `make_hint_spec`, `Corr.highBits_add_small`,
`Corr.useHint_makeHint`), the codecs (`bit_pack_spec`, `bit_unpack_spec`, `pk_decode_spec`, `sk_decode_spec`,
`sig_decode_spec`, `hint_bit_unpack_spec`, the `Corr.*Decode_*Encode` round trips), the `ctx_long` early exits for all three
sets, the `Corr.cs_norm_bound*` bounds, and 141 B statements in all. `MixedBounds.lean` covers five more by hand:

* `expand_a_x4_eq` at the ML-DSA-87 edge: `sp.k ≤ 8` with `k = 8`, and `k + ℓ < 256`.
* `lazy_layer_spec`: `0 < LEN`, `LEN·ITER = 128`, `m + ITER < 256`, and `LazyBounded Bin w` with `Bin + 2q ≤ 2³²`, at
  `LEN = 1`, `ITER = 128`, `m = 0`, `Bin = q`.
* `shake_stream`: `p < 168` with `168·b + p < 3·N` at `b = 0`, `p = 167`, `N = 56`.
* `blkT_getD_full`: `t < |M|/136` with `j < 136` at `t = 1`, `j = 135`.
* `tr_groups_ok`: `n ≤ 2048` and `q + 5 ≤ Usize.max` at `n = 2048`.

### 3.3 Prepared keys

The 36 prepared-key theorems in class C (12 prepared `*_exact`, 12 prepared `*_div_iff` and 12 prepared `*_eq`) have exactly one hypothesis: `api.verifying_key_NN pk = ok vk` or `api.signing_key_NN sk = ok ssk`. If
those calls never returned `ok`, all 36 would be vacuous. `PreparedKeys.lean` derives `∃ pk vk, api.verifying_key_NN pk = ok vk`
(and the same for `signing_key`) for ML-DSA-44, 65 and 87 without evaluating any Rust. It combines the premise-free
`*_div_iff` and `*_not_fail` theorems with `ExpandA` terminating on the all-zero seed: 56 kernel `decide +kernel` evaluations
of `RejNTTPoly`, fuel 512, `k ≤ 8`, `ℓ ≤ 7`, and `(pkDecode pk₀).1 = 0³²`. Box job `vacuity-4`: the 9-line log has 0 `error` and 0 `sorry` lines and ends with
`'Proofs.Vacuity.verifying_key_44_ok' depends on axioms: [propext, Classical.choice, Quot.sound]`, the same line for
`signing_key_44_ok`, `verifying_key_65_ok`, `signing_key_65_ok`, `verifying_key_87_ok` and `signing_key_87_ok`, then
`2245.82 s, 13208108 KB` and `exit=0`. An earlier run of the same file stopped at a binder-syntax error in those six
statements after the 56 evaluations had passed. A copy with the evaluations replaced by `sorry` then checked the six proofs
in 3.3 s, and the full rerun above passed.

## 4. Conclusions (step 4)

Probes run on every statement, in its own context with a heartbeat budget. They check whether the conclusion is `True` or
`a = a`, whether it is defeq (reducible) to a hypothesis, and whether `trivial`/`assumption`, `simp_all only []` or `omega`
close it. For each `spec x p`/`dspec x p` conjunct they also check whether the postcondition `p` is trivially true, and,
following anneal's "property ignores its Program", whether `p` mentions its result at all.

* **V-1.** `verify_internal_x4_{44,65,87}_eq` closes by `trivial`. `Outcomes.lean` re-checks the 44 one as
  `example … : verifyInternalX4API 1312 2420 4 4 params.ML_DSA_44 pk m sig = api.verify_internal_44 pk m sig := rfl`.
  The statement is a definitional unfolding.
* **Postcondition `True`.** `expand_a_x4_term`, `expand_a_from_x4_term`, `expand_a_tr_into_x4_term` and `tr_groups_ok` have
  postcondition `fun _ => True`. These are termination lemmas, and `spec` is total correctness (`fail` and `div` give `False`),
  so they are not trivial. They are listed because the probe flags them.
* `k_le_8_{44,65,87}` are concrete facts (`ML_DSA_NN.k ≤ 8`) proved by `decide`. That is intended.
* No conclusion is `True`, `a = a`, or implied by the hypotheses through `simp_all only []` or `omega`.

**V-2, outcome coverage of the `*_exact` antecedents.** The table shows whether a kernel-checked instance exists in which both
the spec antecedent of part (b) and the Rust antecedent of part (c) hold.

| function | 44 | 65 | 87 |
|---|---|---|---|
| `verify_NN`, `ok true` | weekly (`correct_44_nonvacuous`) | none | none |
| `verify_NN`, `ok false` | `Outcomes.verify_44_false_outcome` (\|ctx\| > 255 only) | same, 65 | same, 87 |
| `verify_internal_NN` | none | none | none |
| `keygen_NN` | weekly (`keygen_44_nonvacuous`) | none | none |
| `sign_NN`, `ok (some σ)` | weekly | none | none |
| `sign_NN`, `ok none` | `Outcomes.sign_44_none_outcome` (\|ctx\| > 255; parts (b)/(c) are about `some`) | same | same |
| `pk_from_sk_NN` | none | none | none |
| prepared calls | through `PreparedKeys` (premise only) | same | same |

The `|ctx| > 255` instances reach FIPS 204 Algorithm 3 line 1 only: no ExpandA, NTT or verdict formula. They show that the
antecedents can hold, not that the main path's can.

## 5. Mutations (step 4)

A sub-agent ran each mutation in its own copy of the built tree on the box, in jobs `vacuity-mut-0` to `vacuity-mut-8c`. Each
job log starts with the `diff -u` of its mutation. I re-read every log (`rx logs vacuity-mut-N`). The first errors and the
`exit=1` / `error: build failed` lines below are quoted from them. The control copy (`vacuity-mut-0`) built
`Proofs.FieldFast` with `Build completed successfully (1705 jobs).` in 0.97 s. Mutations 5, 6 and 6b also updated the
`decide +kernel` sanity examples in `Spec`, so that `Spec` still compiles.

| # | mutation (from the log's diff) | first error (log) | kind |
|---|---|---|---|
| 1 | `Spec.Verify`: `return some false` → `return none`, `return Verify_internal …` → `return none` | `Proofs/API.lean:257:48: unsolved goals` in `Verify_long` (also `:261:110`, `Verify_short`) | breaks a lemma that restates Verify |
| 1b | as 1, with `Verify_long`/`Verify_short` restated `= none` | `API.lean:545:10`, `:588:10`, `:631:10: Application type mismatch` in `verify_{44,65,87}_ctx_long` | semantic: those statements are false under the mutation |
| 2 | verdict: `some (decide (‖z‖∞ < p.γ₁ - p.β) && …)` → `some (!(…))` | `Proofs/Verify.lean:81:100: unsolved goals` in `verify_some` | breaks a lemma that restates the formula |
| 2b | as 2, with `verify_some` restated `b = !(decide …` | `Proofs/Verify.lean:725:4: unsolved goals` in `verify_internal_spec` | semantic: the Rust verdict is pinned |
| 3 | `‖z‖∞ < p.γ₁ - p.β` → `≤` in `Spec.Verify_internal` | `Verify.lean:81:100: unsolved goals` in `verify_some` | breaks a lemma that restates the formula |
| 3b | as 3, with `verify_some` restated with `≤` | `Verify.lean:725:4: unsolved goals` in `verify_internal_spec` | semantic |
| 4 | Rust `field.mul_shoup`: `i2 >>> 32#i32` → `31#i32` | `Proofs/FieldFast.lean:75:12: omega could not prove the goal` in `mul_shoup_spec` | at the target |
| 5 | `ML_DSA_65`: `ω := 55` → `56` | `Proofs/Repr.lean:588:18: Tactic decide proved that the proposition …` in `ML_DSA_65_spec` | semantic, 65 only |
| 6 | `kappaBudget`: `… + 1` → `+ 2` | `Proofs/Sign.lean:1003:2: omega could not prove the goal` in `kappaBudget_cap` | proof script only; the sub-agent judged this mutant behaviorally equivalent, so 6b is the real test |
| 6b | `kappaBudget`: `… + 1` → `+ 0` | `Proofs/Sign.lean:1003:2: omega could not prove the goal` in `kappaBudget_cap` | semantic: `2^16 < B·ℓ + ℓ` is false (16383·4 + 4 = 2^16) |
| 7 | Rust `verify_arith.reduce_lazy`: `x >>> 23#i32` → `24#i32` | `Proofs/NTTPub.lean:311:4: omega could not prove the goal` in `reduce_lazy_spec` | at the target |
| 8a | 4-way Keccak round body: `lane_rounds2 s i i1 i3` → `… i3 i1` (two round constants swapped) | `Proofs/Keccak4.lean:292:6: unsolved goals` in `keccak_x4_states_loop_spec` | semantic |
| 8b | scalar Keccak: inserted `let i ← lift (i ^^^ 2#u64)` | `Proofs/KeccakPerm.lean:510:33: Application type mismatch` in `keccak_f1600_spec` | proof script only (the extra statement shifts generated hypotheses) |
| 8c | shared table `keccak.RC`: `138#u64` → `139#u64` | `Proofs/KeccakPerm.lean:35:2: Tactic decide failed` in `RC_eq` | semantic |

Every mutation broke the build (`exit=1` in each log). Three of the breaks (6, 8b, and a first 8a attempt reported by the
sub-agent, whose log was overwritten by the 8a rerun) are proof-script breaks only, not evidence of sensitivity. Two caveats:

* Lake stops at the first failing module, so none of the named targets (`verify_44_exact`, `sign_44_exact`, …) was itself
  rebuilt under a mutation. The table shows the lemma that broke on the way to it.
* Mutations 1, 2 and 3 first break at lemmas that only restate the spec formula. The "b" variants patch those restatements in
  the scratch copy, to show that the Rust-versus-spec proof itself is sensitive.

A break shows that a conclusion is sensitive to the change. It does not show that the theorem's hypotheses are satisfiable;
sections 3 and 4 cover that.

## 6. anneal (step 5)

google/anneal (commit 35053cd) emits these warnings from `trusted/audit/TrustedBoundary/SpecLint.lean` (lines 2185–2430).
`THREAT_MODEL.md` section 2 says that "automated vacuity checks cannot defend against adversarial specification weakening"
and that it does not treat them as a security defense:

* `unsatisfiable_safety`: the precondition reduces to `False` under `Kernel.whnf` with bounded fuel and constructor
  case-splits (`isTrivialFalseProp`).
* `vacuity_check_truncated`: that per-body check was skipped or cut short (more than 32 arguments, or body extraction
  truncated).
* `trivial_property`: the property reduces to `True`.
* The property ignores its `Program` argument.
* Unused spec bindings.

What carried over: the `True`-conclusion and ignores-its-result probes, already in `vacuity-audit.lean`. A reduces-to-`False`
check on hypotheses is strictly weaker than the witnesses here: none of our hypotheses reduce to `False`, and that check could
not find a contradiction between two bounds. anneal's threat-model argument also applies here: a witness shows a theorem is
not vacuous, not that its hypotheses are as weak as they should be. That judgment stays with review of the theorem lists.

## 7. Recommendation

1. **Gate on the inventory and conclusion probes in the PR `lean` job.** They run in 2 min on the box after the build, so
   probably a few minutes on the free runner (not measured there). The gate would fail on a new list entry that has a `True`/`a = a`/hypothesis-defeq conclusion
   or a `spec` postcondition flagged trivial, unless it is on an allowlist (today: the three `verify_internal_x4_NN_eq`, the
   three `k_le_8_NN`, and the four termination lemmas `expand_a_x4_term`, `expand_a_from_x4_term`,
   `expand_a_tr_into_x4_term`, `tr_groups_ok`). A new class C theorem with no entry in `scripts/vacuity-audit.witnessed` would
   only produce a warning.
2. **Run the automatic witnesses weekly, next to `witness-check.sh`.** The three shards took 5 to 9 min each on the box, with
   up to 20 GB RSS per shard and 18 statements over 30 GB. That is too much memory for the 16 GB free runner unless the skip
   list grows or `bounded` budgets shrink. The check: the 143 current automatic witnesses must stay ok, with standard axioms.
   A statement that drops from ok to fail is a regression to look at. Add `PreparedKeys.lean` to the same weekly job
   (37 min, 13.2 GB on the box, so tight on a 16 GB runner). `Outcomes.lean` and `MixedBounds.lean` take about 3 s each
   after the build, so they can go in the PR `lean` job.
3. **Cheap evidence to add** (each a short Lean file, all three sets):
   * the joint instances for the sampler specs, combining the `*_premise_satisfiable` theorems with `ML_DSA_NN_std`;
   * a `verify_internal_NN` `ok false` instance through a malformed hint, the `sigDecode = none` early return.
   Keygen and sign for 65/87 are the expensive gap: a `correct_65`/`correct_87` witness in the style of `TopWitnessCorrect`,
   which takes hours.
4. **V-1.** Drop `verify_internal_x4_NN_eq` from the fast-verify list or say in it that the identity is definitional.

Wording that §1.6 could honestly use. It extends the current paragraph, which stays as it is:

> **1.6 Witnesses and non-vacuity.** *(current text on `Params.Std` and `correct_44_nonvacuous`, unchanged)* In addition,
> `scripts/vacuity-audit.sh` lists the hypotheses of every statement in the three theorem lists and checks that no conclusion
> is trivially true. Three statements have a definitional conclusion (`verify_internal_x4_NN_eq`). Of the 329 statements with a
> hypothesis, 189 have a kernel-checked instance where all hypotheses hold at once:
> * 143 found automatically;
> * 41 hand-written in `lean/Proofs/Vacuity/`, including the prepared-key premise for all three sets;
> * 5 from this section's ML-DSA-44 witness and the in-list `*_premise_satisfiable` theorems.
>
> Those instances cover the field arithmetic, NTT, rounding, codecs and the |ctx| > 255 early exit for all three parameter
> sets. The other 140 have no joint instance:
> * 31 lemmas are only shown to be used by a premise-free `*_exact` proof;
> * 6 lemmas with input preconditions only, which the generator could not instantiate;
> * 103 statements assume that a spec sampler, KeyGen, Sign, Verify or the sponge returns a result. For the samplers, KeyGen
>   and Sign, only the ML-DSA-44 inputs of this section are witnessed. The 9 that assume `Exhausted` have no witness.
>
> The `*_exact` theorems have no top-level premise, but parts (b) and (c) are implications. Their antecedents have
> kernel-checked instances on the main path for ML-DSA-44 only. For ML-DSA-65 and 87, instances exist only on the |ctx| > 255
> early exit of `verify_NN` and `sign_NN`.

## 8. CI gates (2026-12-08)

Tree: this branch on 4a4cc51, built on the build box (`lake build Impl Spec Proofs`: `Build completed successfully (3337 jobs)`).
Every measurement below ran in an Ubuntu 24.04 container with `docker run --memory 16g --memory-swap 16g --cpus 4` (the free
runner's shape) against that tree, bind-mounted with the elan toolchain, on a build machine busy with other jobs (load 11 to
32 on 60 vCPUs). Memory columns come from `scripts/vacuity-measure.sh`: GNU `time` max RSS of the largest process, the
largest anonymous memory sampled every 2 s from the container's `memory.stat`, and `oom_kill` from `memory.events`.

### 8.1 PR gate (`scripts/lean-check.sh`, after the build)

`scripts/vacuity-gate.sh` runs the inventory and conclusion probes of `scripts/vacuity-audit.sh` and fails on any `VACERR` or
`VACMISSING` line, a missing `VACDONE`, an analyzed set that differs from the names of the three lists (497 entries, 497
distinct names, parsed by the Python side on its own), a conclusion flag or probe timeout that `scripts/vacuity-audit.trivial`
does not allow for that exact statement, and a stale allowlist entry. Class C statements with no witness of any kind are
warnings (103 of 146).

* **Probe timeouts.** In the spike, `bounded` turned a heartbeat timeout into "not trivial". The probes now report
  `timeout` (`Exception.isRuntime`: the heartbeat or recursion-depth limit) or `error` as their own state. At the spike's
  budgets, 42 probes on 33 statements timed out (box job, gate run in about 100 s). At ten times those budgets, 25 probes on 22
  statements time out, and none of the 17 probes that resolved raised a flag. The gate uses the tenfold budgets. The 25
  timeouts are allowlisted with a reason each: `closesTrivial` on closed equations between large computations (a Keccak round
  or permutation, the NTT, a 2560-byte key check) and the postcondition probe on the Keccak, `sk_is_well_formed` and
  `pk_from_sk` specs.
* **Flagged set**, from the run: 14 flags on the 10 expected statements (`verify_internal_x4_{44,65,87}_eq` and
  `k_le_8_{44,65,87}` `closesTrivial`; `expand_a_x4_term`, `expand_a_from_x4_term`, `expand_a_tr_into_x4_term` and
  `tr_groups_ok` `conj0:postTrivial,conj0:postIgnoresResult`), and no others.
* **Time:** `MEASURE gate: exit 0, wall 240 s, max RSS 3936 MB, cgroup memory.peak 731 MB, anon peak 512 MB (2 s samples),
  oom_kill 0` (inventory and probes 234 s, fixture run 6 s).
* **Verdict lines** (container, and the box `lean-check.sh` run below):
  `VACUITY GATE OK: 497 statements (497 distinct names in 3 lists), 14 conclusion flags on 10 names, all allowlisted, 25 probe
  timeouts on 22 names, all allowlisted (32 entries in all); 103 of 146 class C statements without a witness (warnings)`.
* **Self-test** (in the gate). A second Lean run (6 s) on `scripts/vacuity-fixture.txt` analyzes two fixture theorems from
  `scripts/vacuity-fixture.lean` that are trivially true (Lean flags `defeqHyp, closesTrivial, closesSimpAllOnly, closesOmega` and
  `isTrue, closesTrivial, closesSimpAllOnly`), a name that does not exist, and `Proofs.mul_shoup_spec` with its probes forced to
  a one-heartbeat budget (all six probes report `timeout`). Each fault is injected into the clean output on its own:
  ```
  VACUITY SELF-TEST: trivial fixture theorem VacuityFixture.trivial_hyp: the gate fails: VacuityFixture.trivial_hyp: new conclusion flag closesOmega not in vacuity-audit.trivial
  VACUITY SELF-TEST: trivial fixture theorem VacuityFixture.trivial_true: the gate fails: VacuityFixture.trivial_true: new conclusion flag closesSimpAllOnly not in vacuity-audit.trivial
  VACUITY SELF-TEST: missing name: the gate fails: VACMISSING: VacuityFixture.does_not_exist (a listed name the Lean environment does not have)
  VACUITY SELF-TEST: forced probe timeout: the gate fails: Proofs.mul_shoup_spec: probe closesOmega ended in a timeout (an unknown answer is not a pass; allowlist `timeout:closesOmega` in vacuity-audit.trivial only with a reason)
  VACUITY SELF-TEST: stale allowlist entry (not flagged): the gate fails: stale allowlist entry Proofs.ntt_correct closesOmega: the probes no longer raise it
  VACUITY SELF-TEST: stale allowlist entry (not listed): the gate fails: stale allowlist entry Proofs.no_such_theorem: not in the lists
  VACUITY SELF-TEST: allowlisted name with a new flag: the gate fails: Proofs.k_le_8_44: new conclusion flag isTrue not in vacuity-audit.trivial
  VACUITY SELF-TEST: analyzed count: the gate fails: analyzed count 496 (496 distinct) differs from the lists: 497 entries, 497 distinct names; not analyzed: ['Proofs.mul_shoup_spec'], not listed: []
  VACUITY SELF-TEST: no VACDONE: the gate fails: no VACDONE line: the Lean run did not finish
  VACUITY SELF-TEST: VACERR: the gate fails: VACERR: Proofs.ntt_correct injected error
  VACUITY SELF-TEST OK: 10 injected faults each failed the gate with its own reason, and the clean run passed
  ```
  The first box run of the gate, before the timeouts were allowlisted, ended `VACUITY GATE FAIL: 42 problems` with exit 1.
* **Hand-written witnesses.** `scripts/vacuity-witness-files.sh` builds `Outcomes.lean` and `MixedBounds.lean` as module targets
  (`lake build Proofs.Vacuity.Outcomes`, ...; Lake prints the `#print axioms` lines, and replays them when the module is up to
  date), then checks them against the manifest `scripts/vacuity-witness-files.txt`. (The container runs quoted here used
  `lake env lean <file>`, the first version; the build adds only the .olean.) It fails on a nonzero exit, an `error:` line or a
  `sorry` warning. It also fails if a manifest declaration is not declared in the file, has no `#print axioms` there, or has no
  axioms line in the output, and on any axiom outside the standard three. Every `#print axioms` in the file and every witness of
  the file named in `.witnessed` must be in the manifest, and every `Proofs.Vacuity.*` witness that `.witnessed` credits must be
  in the manifest of some file. It also fails if a module outside `Proofs/Vacuity/` imports a
  `Proofs.Vacuity` module. A Python self-test of the output check runs first:
  `VACUITY WITNESS FILE SELF-TEST OK: 7 injected faults each failed, the clean case passed` (missing axioms line, `sorryAx`,
  another axiom, `error:` line, `sorry` warning, deleted `#print axioms`, exit 137). Container:
  `MEASURE witness-files: exit 0, wall 8 s, max RSS 3738 MB, ... anon peak 86 MB, oom_kill 0`. The lines are
  `VACUITY WITNESS FILE OK: Proofs/Vacuity/Outcomes.lean: 6 declarations, each with only standard axioms (6 of them named in vacuity-audit.witnessed)`,
  the same for `MixedBounds.lean` (6 declarations, 5 named), and `VACUITY WITNESS FILES OK: 2 files: ...`.
* **The no-declarations scan and the Vacuity modules.** On 4a4cc51 itself `scripts/lean-check.sh` fails at
  `scripts/check-no-decls.sh`: `NODECLS FAIL (env): module Proofs.Vacuity.MixedBounds has no built .olean and is not an allowed
  unbuilt module` (the same for Outcomes and PreparedKeys), then `NO-DECLS GATE FAIL`. The spike's modules are imported by no
  root, and only `Proofs.TopWitness*` was excused. The fix keeps every module under some job's environment scan:
  `lean-check.sh` now runs the vacuity block before `check-no-decls.sh`, so Outcomes and MixedBounds are built and scanned.
  By default only `Proofs.Vacuity.PreparedKeys` (40 min) joins the TopWitness modules in the excused set (text scan only).
  `--all-built` (`witness-check.sh`, which builds the TopWitness modules but not the Vacuity ones) now excuses the
  `Proofs.Vacuity` modules instead of nothing. A new `--vacuity-built` (the weekly job, after building all three Vacuity modules)
  excuses only the TopWitness modules. The no-decls self-test also checks the default excused set.
  `scripts/ci-selftest.sh` (the `repo-checks` job) copies the real `lean-check.sh` into a stub tree, so it now stubs
  `vacuity-gate.sh` and `vacuity-witness-files.sh` too; without that it failed 8 cases (`scripts/vacuity-gate.sh: No such file
  or directory`). An earlier box run of `lean-check.sh` (job `hard-vac`, with a job-only patch of `UNBUILT_OK`) ended
  `LEAN CHECK OK: ` in 336 s; the run on a clean snapshot of the final branch is below (8.4).

### 8.2 Weekly (`scripts/vacuity-weekly.sh`, job `vacuity-weekly` of `.github/workflows/lean.yml`)

* **Memory model.** A `lean` process starts at 3.7 GiB resident (VmRSS 3902640 kB) with 15.0 GiB of address space (VmPeak
  15733176 kB; 13.9 GiB, 14619060 kB, with `LEAN_NUM_THREADS=2` as in CI): 11.3 GiB (10.2 GiB) is mapped and never touched.
  So `ulimit -v` bounds the resident size at about the cap minus that. The spike's 30 GB cap allowed about 18 GB,
  which does not fit a 16 GB runner. Without an address-space cap, the out-of-memory killer of the 16 GB container ended a
  shard: on `Proofs.pk_from_sk_spec` it killed `lean`, `lake` and the driving `bash` together, and the container exited 137.
* **Split.** 3 shards (`VACUITY_SHARD=i/3`, as in the spike). The address-space cap is 25 GiB, about 13.7 GiB resident (14.8 GiB with `LEAN_NUM_THREADS=2`). A fresh
  `lean` process starts after any statement that leaves more than 6 GiB resident (`VACUITY_RESTART_KB`). The skip list is 18
  statements: the spike's 13, plus the 5 that exhaust memory under these caps (`Verify.prepare_vk_spec`, `Sign.prepare_sk_spec`
  and `sign_prepared_partial` were killed at the 16 GB cgroup; `pk_from_sk_spec` and `verify_decoded_partial` hit
  `out of memory` at 25 GiB). They are the same 5 that the spike recorded as crashes at 30 GB.
* **Expected-ok list.** First run: one `lean` process per statement, so each statement's own peak is measured. Shard 0 had a
  40 GB cap (the cgroup was binding); shards 1 and 2 had 25 GiB. Result: 143 ok, 168 fail, 18 crash, the same 143 ok names as
  the spike's round 4. Margin rule: keep an ok name only if its process peaked at ≤ 10 GiB resident (at least 6 GiB under the
  runner) and ≤ 21 GiB of address space (at least 4 GiB under the cap). All 143 passed: the largest peaks were 6.30 GiB
  resident (`bit_pack_pub_spec_repr`, `okAt_iff`, `scale_by_2d_spec`, `bit_pack_spec_repr`, `pack_signed_spec`) and
  18.01 GiB of address space. So `scripts/vacuity-expected-ok.txt` has **143 names, the same as the spike's 143**. The heaviest
  statements fail rather than pass (`rej_ntt_poly_spec`, `rej_ntt_poly_x4_spec`, `SampleA.RejNTTPoly_mono` at 11.9 GiB).
  Per-statement wall time: shards 1316 s, 1169 s and 1021 s.
* **Confirmation with the committed settings** (`scripts/vacuity-weekly.sh shard<i>`, each in its own container, then `check`):

  | shard | wall | anon peak | max RSS | `lean` processes | oom_kill | ok / fail / crash |
  |---|---|---|---|---|---|---|
  | 0/3 | 349 s | 8840 MB | 12274 MB | 2 | 0 | 45 / 57 / 18 |
  | 1/3 | 446 s | 4209 MB | 7636 MB | 5 | 0 | 48 / 53 / 18 |
  | 2/3 | 354 s | 8801 MB | 12234 MB | 4 | 0 | 50 / 58 / 18 |

  (Each shard prints all 18 skipped names as crashes.) `VACUITY WEEKLY WITNESSES OK: 143 of 143 expected-ok statements ok
  with standard axioms; 143 ok, 168 fail, 18 crash over 329 statements; 0 newly ok`. The check fails if an expected-ok name is
  not `ok`, if an `ok` line has an axiom outside the standard three or `sorryAx`, or if a shard has no `VACWITDONE`. A newly ok
  name is a `VACUITY WEEKLY NOTE`. Its self-test: `VACUITY WEEKLY SELF-TEST OK: 6 injected faults each failed, a newly ok name is
  only reported`.
* **PreparedKeys.lean** through `scripts/vacuity-witness-files.sh`: `MEASURE preparedkeys: exit 0, wall 2385 s, max RSS
  11660 MB, cgroup memory.peak 11376 MB, anon peak 9442 MB (2 s samples), oom_kill 0`. It fits the 16 GB container. The six
  lines `'Proofs.Vacuity.{verifying,signing}_key_{44,65,87}_ok' depends on axioms: [propext, Classical.choice, Quot.sound]` and
  `VACUITY WITNESS FILE OK: Proofs/Vacuity/PreparedKeys.lean: 6 declarations, each with only standard axioms`.
* **Job time.** Shards 1149 s and PreparedKeys 2385 s in the container. With the cold build (about 34 min in ci.yml's `lean`
  job) and that job's container-to-GitHub factor of 1.27, the job should take about 1 h 55 min (not measured on GitHub),
  against a 300 min timeout.

### 8.3 Wording for `docs/assurance.md` §1.6

The counts below were re-derived on this tree: `python3 -I scripts/vacuity-audit.py` on the gate's output with the three
weekly shard outputs printed `class B evidence (a): 146` (141 automatic, 5 MixedBounds) and `class C evidence (a): 43` (36
PreparedKeys, 4 weekly TopWitness, 2 automatic, 1 in-list `rej_ntt_poly_premise_satisfiable`), `class C evidence (c): 103`.
The 6 `*_ctx_long` statements that `Outcomes.lean` covers also have automatic witnesses and are counted there.

> In addition, `scripts/vacuity-audit.sh` lists the hypotheses of every statement in the three theorem lists (497) and probes
> whether its conclusion is trivially true. The PR `lean` job fails on a new flagged conclusion, a probe that runs out of
> budget, or a listed name the audit cannot analyze, unless `scripts/vacuity-audit.trivial` allows that exact flag with a
> reason. Today it allows 10 flagged statements: the definitional `verify_internal_x4_NN_eq`, the concrete `k_le_8_NN`, and four
> termination lemmas whose `spec` postcondition is `True`. It also allows 25 probe timeouts on 22 statements about large concrete
> computations. Of the 329 statements with a hypothesis, 189 have a kernel-checked instance where all hypotheses hold at once:
> * 143 found automatically, re-checked weekly: the generator must find each one again, with only the standard axioms;
> * 41 hand-written in `lean/Proofs/Vacuity/`: 5 in MixedBounds, checked in the PR job, and 36 through PreparedKeys (the
>   prepared-key premise for all three sets, 40 min), checked weekly;
> * 5 from this section's ML-DSA-44 witness and the in-list `*_premise_satisfiable` theorems.
>
> The other 140 have no joint instance (*rest unchanged from section 7*).

### 8.4 Final runs on the branch

* **PR gate on a clean snapshot.** `scripts/lean-check.sh` on a fresh build-box checkout of the branch (cold `lake build`, no
  `.olean` under `Proofs/Vacuity/` before the run, nothing built by hand): `LEAN CHECK OK: ` in 22 min 05 s wall, largest
  process 11.1 GB resident (GNU `time`; not in a container). The vacuity lines it printed:
  `VACUITY GATE OK: 497 statements (497 distinct names in 3 lists), 14 conclusion flags on 10 names, all allowlisted, 25 probe
  timeouts on 22 names, all allowlisted (32 entries in all); 103 of 146 class C statements without a witness (warnings)`
  (inventory and probes 229 s, fixture run 5 s), `VACUITY SELF-TEST OK: 10 injected faults each failed the gate with its own
  reason, and the clean run passed`, `VACUITY WITNESS FILES OK: 2 files: Proofs/Vacuity/Outcomes.lean
  Proofs/Vacuity/MixedBounds.lean` (`lake build` of each in 4 s), then `NO-DECLS GATE OK` with `no-decls env scan: 81 modules,
  13935 constants, 0 violations` and the self-test line `... by default only the TopWitness* modules and
  Proofs.Vacuity.PreparedKeys are excused`.
* **No-declarations scan.** On 4a4cc51, `scripts/check-no-decls.sh` failed in `lean-check.sh` because the three
  `Proofs.Vacuity` modules had no `.olean`. Now `lean-check.sh` builds Outcomes and MixedBounds (as module targets, through
  `scripts/vacuity-witness-files.sh`) before the scan, so its environment scan covers them; only `Proofs.Vacuity.PreparedKeys`
  (40 min) is excused there. The weekly job builds all three and runs `check-no-decls.sh --vacuity-built`, which excuses
  only the TopWitness modules; `--all-built` (witness-check.sh) now excuses the Vacuity modules, which that job does not build.
  Every module is in the environment scan of at least one job.
* **Weekly in the CI job's shape** (`--memory 16g --memory-swap 16g --cpus 4`, pinned to 4 CPUs, `LEAN_NUM_THREADS=2`, load 6
  to 12): shard 0/3 341 s, anonymous memory at most 8.8 GB, largest process 12.3 GB resident, first-statement VmPeak 13.9 GiB,
  oom_kill 0; `check` with it and the two shards of 8.2: `VACUITY WEEKLY WITNESSES OK: 143 of 143 expected-ok statements ok
  with standard axioms; 143 ok, 168 fail, 18 crash over 329 statements; 0 newly ok`. Steps `prepared-keys no-decls`: 2338 s,
  anonymous memory at most 9.2 GB, cgroup memory.peak 11.5 GB, oom_kill 0; `VACUITY WITNESS FILES OK: 3 files` (PreparedKeys
  built in 2322 s, its six declarations each `depends on axioms: [propext, Classical.choice, Quot.sound]`), `no-decls env scan:
  82 modules, 14101 constants, 0 violations`, `VACUITY WEEKLY OK: prepared-keys no-decls`.

## 9. After the ML-DSA-65/87 witnesses (2026-12-09)

`bench/results/2026-12-08-witnesses-65-87.md` added kernel witnesses for 8 more class C statements (`verify_internal_44_correct`,
`pk_from_sk_44_total`, and `verify_NN_correct`, `verify_internal_NN_correct`, `pk_from_sk_NN_total` for 65 and 87), credited in
`scripts/vacuity-audit.witnessed`. Recounted on the build box from the merged tree (369b45d, cold `lake build Impl Spec Proofs`):
`scripts/vacuity-audit.sh` for the inventory, `scripts/vacuity-weekly.sh shard0 shard1 shard2 check` for the automatic witnesses
(`VACUITY WEEKLY WITNESSES OK: 143 of 143 expected-ok statements ok with standard axioms; 143 ok, 168 fail, 18 crash over 329
statements; 0 newly ok`), then `python3 -I scripts/vacuity-audit.py OUT --witnessed scripts/vacuity-audit.witnessed --witness
lean/.lake/vacuity-weekly-{0,1,2}.jsonl`:

```
classes: A (no hypothesis) 129, A* (premise-free, implication conjuncts) 39, B (input preconditions only) 183, C (a hypothesis on another computation's result) 146
class B evidence (a): 146
class B evidence (b): 31
class B evidence (c): 6
class C evidence (a): 51
class C evidence (c): 95
```

So 197 of the 329 statements with a hypothesis now have a kernel-checked joint instance (146 + 51; 189 before): 143 automatic,
41 in `lean/Proofs/Vacuity/`, and 13 more: 12 from the `witness-check.sh` witnesses and the in-list
`rej_ntt_poly_premise_satisfiable`. The PR gate
(`scripts/lean-check.sh` on the same tree) printed `VACUITY GATE OK: 497 statements (497 distinct names in 3 lists), 14 conclusion
flags on 10 names, all allowlisted, 25 probe timeouts on 22 names, all allowlisted (32 entries in all); 95 of 146 class C
statements without a witness (warnings)`.

The V-2 table of section 4 now reads, for the main path (one input per set): `verify_NN` `ok true` on 44, 65, 87 and `ok false`
at the `c̃` comparison on 65 and 87 (44 still only at |ctx| > 255); `verify_internal_NN` `ok true` on 44, 65, 87 and `ok false` on
65 and 87; `pk_from_sk_NN` `ok (some pk)` on 44, 65, 87. `keygen_NN` and `sign_NN` are unchanged: main path on 44 only.
