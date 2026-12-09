import Proofs.TopWitnessCorrect
import Proofs.TopWitnessGen

/-!
# `verify_internal_44` and `pk_from_sk_44` are non-vacuous (ML-DSA-44)

No new kernel evaluation: both follow from the witness of `TopWitnessCorrect` (`ξ = 0, 1, ..., 31`, `rnd = 0^32`,
`M = [0]`, `ctx = []`).

* `verify_internal_44_nonvacuous`: `Spec.Verify` on `(pk₀, [0], σ₀, [])` is `Spec.Verify_internal` on
  `M′ = 0 ‖ 0 ‖ [0]` (`API.Verify_short`), so that call returns `some true`, and part (b) of `verify_internal_44_exact`
  gives `api.verify_internal_44 pk m′ σ = ok true`.
* `pk_from_sk_44_nonvacuous`: the key pair of `KeyGen` is consistent (`skConsistent_keygen`), so `skConsistentR` returns
  `some (some pk₀)` on `sk₀`, and part (b) of `pk_from_sk_44_exact` gives `api.pk_from_sk_44 sk = ok (some pk')` with the
  bytes of `pk₀`. Here `sk₀` comes from KeyGen (it is `skEncode` of the literals of `TopWitnessKG`), not from an ACVP file.

The Rust results come from the `*_exact` theorems, so they show that those theorems' hypotheses hold; they are not an
independent evaluation of the Rust.
-/

open Aeneas Aeneas.Std RustM
open Spec
open Impl

namespace Proofs
namespace TopWitness

/-- **`verify_internal_44` accepts on the main path** (ML-DSA-44): for `M′ = 0 ‖ 0 ‖ [0]` and the key pair and
signature of `correct_44_nonvacuous`, the spec's `Verify_internal` returns `some true` and the extracted
`api.verify_internal_44` returns `ok true`. -/
theorem verify_internal_44_nonvacuous :
    ∃ (pk : Array U8 1312#usize) (m : Slice U8) (sig : Array U8 2420#usize),
      bytes m = [0, 0, 0] ∧
      Spec.Verify_internal Spec.ML_DSA_44 (bytesA pk) (bytes m) (bytesA sig) {} = some true ∧
      api.verify_internal_44 pk m sig = ok true := by
  obtain ⟨ξ, m, ctx, rnd, pk₀, sk₀, σ₀, -, hm, hctx, -, -, -, hv, pk, sk, σ, -, hpk, -, -, hσ, -⟩ :=
    correct_44_nonvacuous
  obtain ⟨m', hm'⟩ := exists_slice_g [0, 0, 0] (by have := Usize.cMax_bound_concrete.1; simp; omega)
  have e : Spec.Verify Spec.ML_DSA_44 pk₀ [0] σ₀ [] {} = Spec.Verify_internal Spec.ML_DSA_44 pk₀ [0, 0, 0] σ₀ {} :=
    API.Verify_short _ _ _ _ _ _ (by decide)
  rw [hm, hctx, e] at hv
  have hvi : Spec.Verify_internal Spec.ML_DSA_44 (bytesA pk) (bytes m') (bytesA σ) {} = some true := by
    rw [hm', hpk, hσ]; exact hv
  exact ⟨pk, m', σ, hm', hvi, (verify_internal_44_exact pk m' σ).2.1 {} true hvi⟩

/-- **`pk_from_sk_44` returns the public key of a KeyGen key pair** (ML-DSA-44): for the secret key of
`correct_44_nonvacuous`, `skConsistentR` returns `some (some pk₀)` and the extracted `api.pk_from_sk_44` returns
`ok (some pk')` with `pk'` the bytes of the public key that `api.keygen_44` returned. -/
theorem pk_from_sk_44_nonvacuous :
    ∃ (ξ : Array U8 32#usize) (pk : Array U8 1312#usize) (sk : Array U8 2560#usize) (pk' : Array U8 1312#usize),
      bytesA ξ = xiL ∧ api.keygen_44 ξ = ok (pk, sk) ∧
      skConsistentR Spec.ML_DSA_44 (bytesA sk) 512 = some (some (bytesA pk)) ∧
      api.pk_from_sk_44 sk = ok (some pk') ∧ bytesA pk' = bytesA pk := by
  obtain ⟨ξ, m, ctx, rnd, pk₀, sk₀, σ₀, hξ, -, -, -, hk, -, -, pk, sk, σ, hkg, hpk, hsk, -⟩ := correct_44_nonvacuous
  have hc : skConsistent Spec.ML_DSA_44 sk₀ ({} : Spec.Fuel).rejNTT = some pk₀ :=
    skConsistent_keygen stdParams_44 {} (bytesA ξ) pk₀ sk₀ hk
  have hs : skConsistentR Spec.ML_DSA_44 (bytesA sk) 512 = some (some (bytesA pk)) := by
    rw [hsk, hpk]
    exact (skConsistent_eq_some_iff _ _ _ _).mp hc
  obtain ⟨r, hr, hmap⟩ := (pk_from_sk_44_exact sk).2.1 512 _ hs
  cases r with
  | none => cases hmap
  | some pk' => exact ⟨ξ, pk, sk, pk', hξ, hkg, hs, hr, Option.some.inj hmap⟩

end TopWitness
end Proofs
