import ProofsZ.Eq

/-!
# The in-place and `_into` variants of the zeroize build

The zeroize build computes into caller buffers (and transforms polynomials in place) where the default build returns
by value, so that no copy of a secret is left behind. Each variant is proved equal to the function it replaces, on every
input, failing and divergent runs included:

- here, `ZInto.g : t = @Impl.g` for each by-value function `Impl.g` that the zeroize build no longer has, with `t` the
  zeroize build's replacement (lean/ProofsZ/Transfer uses these to transfer theorems about `Impl.g`);
- in lean/ProofsZ/Eq: `ZEq.keygen.compute_t_into` (= `ntt_vec` then `compute_t`), `ZEq.keygen.vec_power2round_into`,
  `ZEq.rounding.poly_power2round_into`, `ZEq.keygen.add_poly_into` (= `add_poly`), `ZEq.sampling.expand_s_into`
  (= `expand_s`), whatever the destination buffers hold.
-/

open Aeneas Aeneas.Std RustM ProofsZ

/-- NTT in place is the default build's by-value NTT. -/
theorem ZInto.ntt.ntt : @ImplZ.ntt.ntt_in_place = @Impl.ntt.ntt := by
  rw [ZEq.ntt.ntt_in_place, ProofsZ.ntt_eq_in_place]

/-- NTT⁻¹ in place is the default build's by-value NTT⁻¹. -/
theorem ZInto.ntt.ntt_inverse : @ImplZ.ntt.ntt_inverse_in_place = @Impl.ntt.ntt_inverse := by
  rw [ZEq.ntt.ntt_inverse_in_place, ProofsZ.ntt_inverse_eq_in_place]

/-- `ntt_vec_into v out` is `ntt_vec v`, whatever `out` holds (stated here with zero `out`). -/
theorem ZInto.ntt.ntt_vec :
    (fun {N : Usize} (v : Array (Array U32 256#usize) N) =>
      ImplZ.ntt.ntt_vec_into v (Array.repeat N (Array.repeat 256#usize 0#u32))) = @Impl.ntt.ntt_vec := by
  funext N v
  rw [ZEq.ntt.ntt_vec_into, ProofsZ.ntt_vec_into_eq]

theorem ZInto.ntt.ntt_vec_into {N : Usize} (v out : Array (Array U32 256#usize) N) :
    ImplZ.ntt.ntt_vec_into v out = Impl.ntt.ntt_vec v := by
  rw [ZEq.ntt.ntt_vec_into, ProofsZ.ntt_vec_into_eq]

/-- `matrix_vector_ntt_into m v out` is `matrix_vector_ntt m v`, whatever `out` holds (stated here with zero `out`). -/
theorem ZInto.ntt.matrix_vector_ntt :
    (fun {K L : Usize} (m : Array (Array (Array U32 256#usize) L) K) (v : Array (Array U32 256#usize) L) =>
      ImplZ.ntt.matrix_vector_ntt_into m v (Array.repeat K (Array.repeat 256#usize 0#u32))) =
      @Impl.ntt.matrix_vector_ntt := by
  funext K L m v
  rw [ZEq.ntt.matrix_vector_ntt_into, ProofsZ.matrix_vector_ntt_into_eq]

theorem ZInto.ntt.matrix_vector_ntt_into {K L : Usize} (m : Array (Array (Array U32 256#usize) L) K)
    (v : Array (Array U32 256#usize) L) (out : Array (Array U32 256#usize) K) :
    ImplZ.ntt.matrix_vector_ntt_into m v out = Impl.ntt.matrix_vector_ntt m v := by
  rw [ZEq.ntt.matrix_vector_ntt_into, ProofsZ.matrix_vector_ntt_into_eq]

/-- `vec_power2round_into t t1 t0` is `vec_power2round t`, whatever `t1` and `t0` hold (stated here with zero ones). -/
theorem ZInto.keygen.vec_power2round :
    (fun {K : Usize} (t : Array (Array U32 256#usize) K) =>
      ImplZ.keygen.vec_power2round_into t (Array.repeat K (Array.repeat 256#usize 0#u32))
        (Array.repeat K (Array.repeat 256#usize 0#u32))) = @Impl.keygen.vec_power2round := by
  funext K t
  exact ZEq.keygen.vec_power2round_into _ _ _

/-- `response_into` on zero buffers is the default build's `response`. -/
theorem ZInto.sign.response :
    (fun {K L : Usize} (p : Impl.params.Params) (y : Array (Array U32 256#usize) L) (c_hat : Array U32 256#usize)
        (s1_hat : Array (Array U32 256#usize) L) (s2_hat w : Array (Array U32 256#usize) K) =>
      ImplZ.sign.response_into p y c_hat s1_hat s2_hat w (Array.repeat L (Array.repeat 256#usize 0#u32))
        (Array.repeat K (Array.repeat 256#usize 0#u32)) (Array.repeat K (Array.repeat 256#usize 0#u32))) =
      @Impl.sign.response := by
  funext K L p y c_hat s1_hat s2_hat w
  rw [ZEq.sign.response_into, ProofsZ.response_eq]

/-- `hint_step_into` on zero buffers, its results reordered, is the default build's `hint_step`. -/
theorem ZInto.sign.hint_step :
    (fun {K : Usize} (p : Impl.params.Params) (c_hat : Array U32 256#usize) (t0_hat w_cs2 : Array (Array U32 256#usize) K) =>
      (do
        let (ones, hint, ct0) ← ImplZ.sign.hint_step_into p c_hat t0_hat w_cs2
          (Array.repeat K (Array.repeat 256#usize false)) (Array.repeat K (Array.repeat 256#usize 0#u32))
        ok (hint, ct0, ones) : RustM _)) = @Impl.sign.hint_step := by
  funext K p c_hat t0_hat w_cs2
  rw [ZEq.sign.hint_step_into]
  unfold Impl.sign.hint_step
  rfl
