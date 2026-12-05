import ProofsZ.Eq.Gen1

/-!
# Hand-written layer 2 of the zeroize build

The definitions the `zeroize` feature changes whose callees are in Gen1 or Man1 (see Man1 for what the theorems say).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
-- `simp` usually closes the goal itself; the `all_goals rfl` after it is for the goals it leaves.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std RustM ProofsZ

/-- `compute_t_into a_hat s1 s2 t` is the default build's `compute_t a_hat (ntt_vec s1) s2`, whatever `t` holds. -/
theorem ZEq.keygen.compute_t_into {K L : Usize} (a_hat : Array (Array (Array U32 256#usize) L) K)
    (s1 : Array (Array U32 256#usize) L) (s2 t : Array (Array U32 256#usize) K) :
    ImplZ.keygen.compute_t_into a_hat s1 s2 t =
      (do let s1_hat ← Impl.ntt.ntt_vec s1; Impl.keygen.compute_t a_hat s1_hat s2) := by
  unfold ImplZ.keygen.compute_t_into Impl.keygen.compute_t
  rw [ZEq.ntt.ntt_vec_into, ZEq.ntt.matrix_vector_ntt_into]
  simp only [ProofsZ.ntt_vec_into_eq, ProofsZ.matrix_vector_ntt_into_eq, ZEq.keygen.compute_t_into_loop,
    ImplZ.wipe.wipe_vec, bind_tc_ok, bind_ok_r]

theorem ZEq.keygen.pk_check : @ImplZ.keygen.pk_check = @Impl.keygen.pk_check := by
  funext K L a_hat dec pk
  unfold ImplZ.keygen.pk_check Impl.keygen.pk_check
  rw [ZEq.encode.pk_encode, ZEq.keccak.Shake.shake256, ZEq.keccak.Shake.absorb, ZEq.keccak.Shake.finalize,
    ZEq.keccak.Shake.squeeze, ZEq.keygen.vec_diff, ZEq.verify.prefix_eq]
  simp only [ZEq.keygen.compute_t_into, ZEq.keygen.vec_power2round_into, ImplZ.wipe.wipe_vec, bind_tc_ok,
    bind_assoc_eq]

theorem ZEq.keygen.pk_from_sk : @ImplZ.keygen.pk_from_sk = @Impl.keygen.pk_from_sk := by
  funext K L p sk pk
  unfold ImplZ.keygen.pk_from_sk Impl.keygen.pk_from_sk
  rw [ZEq.encode.sk_is_well_formed, ZEq.encode.sk_decode_into, ZEq.sampling.expand_a_hat_into, ZEq.keygen.pk_check]
  simp only [ImplZ.keygen.wipe_decoded, ImplZ.wipe.wipe_bytes, ImplZ.wipe.wipe_vec, bind_tc_ok]
  congr 1
  funext b
  split
  · congr 1
    funext dec
    congr 1
    funext a_hat
    generalize Impl.keygen.pk_check a_hat dec pk = r
    cases r <;> rfl
  · rfl

theorem ZEq.sampling.expand_s : @ImplZ.sampling.expand_s = @Impl.sampling.expand_s := by
  funext K L p rho
  unfold ImplZ.sampling.expand_s Impl.sampling.expand_s
  rewrite [ZEq.sampling.expand_s_loop0, ZEq.sampling.expand_s_loop1]
  simp only [ProofsZ.expand_s_loop2_eq, ImplZ.wipe.wipe_bytes, ImplZ.wipe.wipe_vec, bind_tc_ok, bind_assoc_eq]
  all_goals rfl

theorem ZEq.sign.response_into : @ImplZ.sign.response_into = @Impl.sign.response_into := by
  funext K L p y c_hat s1_hat s2_hat w z w_cs2 r0
  unfold ImplZ.sign.response_into Impl.sign.response_into
  rewrite [ZEq.ntt.scalar_vector_ntt_inverse_into, ZEq.sign.response_into_loop0, ZEq.sign.response_into_loop1]
  simp only [ImplZ.wipe.wipe_vec, bind_tc_ok]
  all_goals rfl

/-- The default build's `response` is its `response_into` on zero buffers. -/
theorem ProofsZ.response_eq {K L : Usize} (p : Impl.params.Params) (y : Array (Array U32 256#usize) L)
    (c_hat : Array U32 256#usize) (s1_hat : Array (Array U32 256#usize) L) (s2_hat w : Array (Array U32 256#usize) K) :
    Impl.sign.response p y c_hat s1_hat s2_hat w =
      Impl.sign.response_into p y c_hat s1_hat s2_hat w (Array.repeat L (Array.repeat 256#usize 0#u32))
        (Array.repeat K (Array.repeat 256#usize 0#u32)) (Array.repeat K (Array.repeat 256#usize 0#u32)) := by
  unfold Impl.sign.response; rfl

theorem ZEq.sign.attempt : @ImplZ.sign.attempt = @Impl.sign.attempt := by
  funext K L p a_hat s1_hat s2_hat t0_hat mu rho_pp kappa
  unfold ImplZ.sign.attempt Impl.sign.attempt
  rewrite [ZEq.sampling.expand_mask, ZEq.ntt.ntt_vec_into, ZEq.ntt.matrix_vector_ntt_into, ZEq.sign.attempt_loop,
    ZEq.encode.w1_encode, ZEq.keccak.Shake.shake256, ZEq.keccak.Shake.absorb, ZEq.keccak.Shake.finalize,
    ZEq.keccak.Shake.squeeze, ZEq.sampling.sample_in_ball, ZEq.ntt.ntt_in_place, ZEq.sign.response_into,
    ZEq.rounding.vec_infinity_norm, ZEq.sign.hint_step_into]
  rw [ProofsZ.ntt_eq_in_place]
  simp only [ProofsZ.ntt_vec_into_eq, ProofsZ.matrix_vector_ntt_into_eq, ProofsZ.response_eq, Impl.sign.hint_step,
    ImplZ.sign.wipe_attempt, ImplZ.wipe.wipe_vec, ImplZ.wipe.wipe_poly, ImplZ.wipe.wipe_bytes, ImplZ.wipe.wipe_hint,
    ImplZ.keccak.Shake.wipe, bind_tc_ok, bind_assoc_eq]
  all_goals rfl

theorem ZEq.keygen.keygen_internal : @ImplZ.keygen.keygen_internal = @Impl.keygen.keygen_internal := by
  funext K L p xi pk sk
  unfold ImplZ.keygen.keygen_internal Impl.keygen.keygen_internal
  rewrite [ZEq.keccak.Shake.shake256, ZEq.keccak.Shake.absorb, ZEq.keccak.Shake.finalize, ZEq.keccak.Shake.squeeze,
    ZEq.keygen.keygen_internal_loop0, ZEq.keygen.keygen_internal_loop1, ZEq.sampling.expand_a_hat_into, ZEq.encode.pk_encode,
    ZEq.encode.sk_encode]
  simp only [ZEq.sampling.expand_s_into, ZEq.keygen.compute_t_into, ZEq.keygen.vec_power2round_into,
    ImplZ.keygen.wipe_keygen, ImplZ.keccak.Shake.wipe, ImplZ.wipe.wipe_bytes, ImplZ.wipe.wipe_vec, bind_tc_ok,
    bind_assoc_eq]
  all_goals rfl

theorem ZEq.sign.prepare_sk_into : @ImplZ.sign.prepare_sk_into = @Impl.sign.prepare_sk_into := by
  funext K L p sk out
  unfold ImplZ.sign.prepare_sk_into Impl.sign.prepare_sk_into
  rewrite [ZEq.encode.sk_decode_into, ZEq.ntt.ntt_vec_into, ZEq.sampling.expand_a_hat_into]
  simp only [ImplZ.sign.wipe_decoded, ImplZ.wipe.wipe_bytes, ImplZ.wipe.wipe_vec, bind_tc_ok]
  all_goals rfl

theorem ZEq.sign.sign_prepared_internal_loop.body :
    @ImplZ.sign.sign_prepared_internal_loop.body = @Impl.sign.sign_prepared_internal_loop.body := by
  funext K L p a a1 a2 a3 sig mu rho_pp kappa
  unfold ImplZ.sign.sign_prepared_internal_loop.body Impl.sign.sign_prepared_internal_loop.body
  rewrite [ZEq.sign.more_attempts, ZEq.sign.attempt, ZEq.encode.sig_encode]
  simp only [ImplZ.sign.wipe_rho_pp, ImplZ.wipe.wipe_bytes, bind_tc_ok]
  all_goals rfl
