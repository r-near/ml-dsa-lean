import Proofs.API
import Proofs.PartialAPI
import Proofs.FastVerify

/-!
# Vacuity audit: concrete outcomes of the API theorems for all three parameter sets

Not imported by `lean/Proofs.lean`; compile with `lake env lean Proofs/Vacuity/Outcomes.lean` against the built libraries
(bench/results/2026-12-08-vacuity-audit.md).

`verify_NN_exact` parts (b) and (c) are implications whose antecedents are `Spec.Verify … F = some b` and
`api.verify_NN … = ok b`. `lean/witness-theorems.txt` shows both antecedents hold for ML-DSA-44 with `b = true` (2 h 17 min).
Here, for every parameter set and in seconds: both antecedents hold with `b = false` on the early-exit path `|ctx| > 255`
(FIPS 204 Algorithm 3, line 1), and `api.sign_NN` and the spec's `Sign` both return `none` there. This is the cheap path
only: it does not reach ExpandA, the NTT, or the verdict formula, so it says nothing about those parts' antecedents.
-/

open Aeneas Aeneas.Std RustM
open Impl

namespace Proofs.Vacuity

theorem exists_slice (l : List UInt8) (h : l.length ≤ Usize.max) : ∃ s : Slice U8, bytes s = l := by
  refine ⟨⟨l.map (fun b => (⟨b.toBitVec⟩ : U8)), by simpa using h⟩, ?_⟩
  unfold bytes
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left (fun b _ => ?_)
  simp [Function.comp, UScalar.val]

theorem ctx256 : ∃ s : Slice U8, bytes s = List.replicate 256 0 :=
  exists_slice _ (by have := Usize.cMax_bound_concrete.1; rw [List.length_replicate]; omega)

theorem verify_44_false_outcome : ∃ (pk : Array U8 1312#usize) (m ctx : Slice U8) (sig : Array U8 2420#usize),
    Spec.Verify Spec.ML_DSA_44 (bytesA pk) (bytes m) (bytesA sig) (bytes ctx) {} = some false ∧
      api.verify_44 pk m ctx sig = ok false := by
  obtain ⟨ctx, hctx⟩ := ctx256
  obtain ⟨hs, hr⟩ := verify_44_ctx_long (Array.repeat _ 0#u8) ctx ctx (Array.repeat _ 0#u8) {} (by rw [hctx, List.length_replicate]; decide)
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists hr
  exact ⟨_, ctx, ctx, _, hs, hr⟩

theorem verify_65_false_outcome : ∃ (pk : Array U8 1952#usize) (m ctx : Slice U8) (sig : Array U8 3309#usize),
    Spec.Verify Spec.ML_DSA_65 (bytesA pk) (bytes m) (bytesA sig) (bytes ctx) {} = some false ∧
      api.verify_65 pk m ctx sig = ok false := by
  obtain ⟨ctx, hctx⟩ := ctx256
  obtain ⟨hs, hr⟩ := verify_65_ctx_long (Array.repeat _ 0#u8) ctx ctx (Array.repeat _ 0#u8) {} (by rw [hctx, List.length_replicate]; decide)
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists hr
  exact ⟨_, ctx, ctx, _, hs, hr⟩

theorem verify_87_false_outcome : ∃ (pk : Array U8 2592#usize) (m ctx : Slice U8) (sig : Array U8 4627#usize),
    Spec.Verify Spec.ML_DSA_87 (bytesA pk) (bytes m) (bytesA sig) (bytes ctx) {} = some false ∧
      api.verify_87 pk m ctx sig = ok false := by
  obtain ⟨ctx, hctx⟩ := ctx256
  obtain ⟨hs, hr⟩ := verify_87_ctx_long (Array.repeat _ 0#u8) ctx ctx (Array.repeat _ 0#u8) {} (by rw [hctx, List.length_replicate]; decide)
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists hr
  exact ⟨_, ctx, ctx, _, hs, hr⟩

theorem sign_44_none_outcome : ∃ (sk : Array U8 2560#usize) (m ctx : Slice U8) (rnd : Array U8 32#usize),
    Spec.Sign Spec.ML_DSA_44 (bytesA sk) (bytes m) (bytes ctx) (bytesA rnd) {} = none ∧
      api.sign_44 sk m ctx rnd = ok none := by
  obtain ⟨ctx, hctx⟩ := ctx256
  obtain ⟨hs, hr⟩ := sign_44_correct_ctx_long (Array.repeat _ 0#u8) ctx ctx (Array.repeat _ 0#u8) {} (by rw [hctx, List.length_replicate]; decide)
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists hr
  exact ⟨_, ctx, ctx, _, hs, hr⟩

theorem sign_65_none_outcome : ∃ (sk : Array U8 4032#usize) (m ctx : Slice U8) (rnd : Array U8 32#usize),
    Spec.Sign Spec.ML_DSA_65 (bytesA sk) (bytes m) (bytes ctx) (bytesA rnd) {} = none ∧
      api.sign_65 sk m ctx rnd = ok none := by
  obtain ⟨ctx, hctx⟩ := ctx256
  obtain ⟨hs, hr⟩ := sign_65_correct_ctx_long (Array.repeat _ 0#u8) ctx ctx (Array.repeat _ 0#u8) {} (by rw [hctx, List.length_replicate]; decide)
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists hr
  exact ⟨_, ctx, ctx, _, hs, hr⟩

theorem sign_87_none_outcome : ∃ (sk : Array U8 4896#usize) (m ctx : Slice U8) (rnd : Array U8 32#usize),
    Spec.Sign Spec.ML_DSA_87 (bytesA sk) (bytes m) (bytes ctx) (bytesA rnd) {} = none ∧
      api.sign_87 sk m ctx rnd = ok none := by
  obtain ⟨ctx, hctx⟩ := ctx256
  obtain ⟨hs, hr⟩ := sign_87_correct_ctx_long (Array.repeat _ 0#u8) ctx ctx (Array.repeat _ 0#u8) {} (by rw [hctx, List.length_replicate]; decide)
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists hr
  exact ⟨_, ctx, ctx, _, hs, hr⟩

/-- `verify_internal_x4_NN_eq` holds by `rfl`: `api.verify_internal_NN` is, by definition, the 4-way call it is compared with
(finding V-1 of the audit). -/
example (pk : Array U8 1312#usize) (m : Slice U8) (sig : Array U8 2420#usize) :
    APIInternal.verifyInternalX4API 1312#usize 2420#usize 4#usize 4#usize params.ML_DSA_44 pk m sig =
      api.verify_internal_44 pk m sig := rfl

end Proofs.Vacuity

#print axioms Proofs.Vacuity.verify_44_false_outcome
#print axioms Proofs.Vacuity.verify_65_false_outcome
#print axioms Proofs.Vacuity.verify_87_false_outcome
#print axioms Proofs.Vacuity.sign_44_none_outcome
#print axioms Proofs.Vacuity.sign_65_none_outcome
#print axioms Proofs.Vacuity.sign_87_none_outcome
