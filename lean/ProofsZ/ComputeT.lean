import ProofsZ.Eq
import Proofs.Steps

/-!
# The counterpart of `compute_t_spec` in the zeroize build

`Proofs.compute_t_spec` is about `keygen::compute_t`, which takes NTT(s1). The zeroize build has no such function: KeyGen
and pk_from_sk call `compute_t_into`, which takes s1 itself and computes NTT(s1) in a local buffer it wipes. So the
theorem does not transfer as it stands (lean/ProofsZ/Headline excludes it, naming this one), and this is its counterpart:
`compute_t_into` on s1 gives NTT⁻¹(Â ∘ NTT(s1)) + s2, for any destination buffer `t`. Proved from
`ZEq.keygen.compute_t_into` (it is `ntt_vec` followed by `compute_t`), `ntt_vec_spec` and `compute_t_spec`.
-/

open Aeneas Aeneas.Std RustM Spec

namespace ProofsZ
open Proofs Impl

theorem compute_t_into_spec {K L : Usize} {k ℓ : Nat}
    (a_hat : Array (Array (Array U32 256#usize) L) K) (M : Vector (Vector Poly ℓ) k) (hM : ReprMat a_hat M)
    (s1 : Array (Array U32 256#usize) L) (S1 : Vector Poly ℓ) (hs1 : ReprVec s1 S1)
    (s2 : Array (Array U32 256#usize) K) (S2 : Vector RPoly k) (hs2 : ReprIntVec s2 S2)
    (t : Array (Array U32 256#usize) K) :
    ImplZ.keygen.compute_t_into a_hat s1 s2 t ⦃ r =>
      ReprVec r (NTTInvVec (MatrixVectorNTT M (Spec.NTTVec S1)) + S2.map RPoly.toZq) ⦄ := by
  rw [ZEq.keygen.compute_t_into]
  step with ntt_vec_spec s1 S1 hs1 as ⟨s1_hat, h⟩
  exact compute_t_spec a_hat M hM s1_hat (Spec.NTTVec S1) h s2 S2 hs2

end ProofsZ
