import ProofsZ.Eq.Gen0
import ProofsZ.Basic
import ProofsZ.Wipe

/-!
# Hand-written layer 1 of the zeroize build

The definitions the `zeroize` feature changes, whose callees are all in Gen0. Each `ZEq.<f>` says that the zeroize
build's `f` is the default build's `f`, as functions (every input, failing and divergent runs included). The `_into`
equalities say what the variants the zeroize build adds compute, in terms of the default build's functions.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
-- `simp` usually closes the goal itself; the `all_goals rfl` after it is for the goals it leaves.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std RustM ProofsZ

/-! ## The default build's by-value and in-place transforms are one function -/

theorem ProofsZ.ntt_eq_in_place : @Impl.ntt.ntt = @Impl.ntt.ntt_in_place := by
  funext w
  unfold Impl.ntt.ntt Impl.ntt.ntt_in_place Impl.ntt.dispatch.ntt Impl.ntt.dispatch.ntt_in_place Impl.ntt.ntt_body
  rfl

theorem ProofsZ.ntt_inverse_eq_in_place : @Impl.ntt.ntt_inverse = @Impl.ntt.ntt_inverse_in_place := by
  funext w
  unfold Impl.ntt.ntt_inverse Impl.ntt.ntt_inverse_in_place Impl.ntt.dispatch.ntt_inverse
    Impl.ntt.dispatch.ntt_inverse_in_place Impl.ntt.ntt_inverse_body
  rfl

/-! ## Loop bodies and functions the feature changes (required by the generated layers) -/

theorem ZEq.ntt.ntt_vec_into_loop.body :
    @ImplZ.ntt.ntt_vec_into_loop.body = @Impl.ntt.ntt_vec_into_loop.body := by
  funext N v out i
  unfold ImplZ.ntt.ntt_vec_into_loop.body Impl.ntt.ntt_vec_into_loop.body
  rw [ZEq.ntt.ntt_in_place]
  simp only [ImplZ.wipe.wipe_poly, bind_tc_ok]

theorem ZEq.ntt.matrix_vector_ntt_into_loop0_loop0.body :
    @ImplZ.ntt.matrix_vector_ntt_into_loop0_loop0.body = @Impl.ntt.matrix_vector_ntt_into_loop0_loop0.body := by
  funext K L m v i out j
  unfold ImplZ.ntt.matrix_vector_ntt_into_loop0_loop0.body Impl.ntt.matrix_vector_ntt_into_loop0_loop0.body
  rw [ZEq.ntt.multiply_ntt, ZEq.ntt.add_poly]
  simp only [ImplZ.wipe.wipe_poly, bind_tc_ok]
  by_cases hj : j < L
  · simp only [if_pos hj]
    by_cases hi : i.val < K.val
    · obtain ⟨a, hm⟩ := index_some m i hi
      obtain ⟨b, ho⟩ := index_some out i hi
      simp only [index_usize_of hm, index_usize_of ho, bind_tc_ok]
    · simp only [index_usize_none (index_none m i hi), index_usize_none (index_none out i hi), bind_tc_fail]
  · simp only [if_neg hj]

theorem ZEq.encode.unpack_signed_into : @ImplZ.encode.unpack_signed_into = @Impl.encode.unpack_signed_into := by
  funext v b c w
  unfold ImplZ.encode.unpack_signed_into Impl.encode.unpack_signed_into
  rw [ZEq.encode.bit_unpack, ZEq.encode.unpack_signed_into_loop]
  simp only [ImplZ.wipe.wipe_poly, bind_tc_ok, bind_ok_r]

theorem ZEq.encode.eta_block_bad : @ImplZ.encode.eta_block_bad = @Impl.encode.eta_block_bad := by
  funext p v
  unfold ImplZ.encode.eta_block_bad Impl.encode.eta_block_bad
  rw [ZEq.encode.unpack_signed_into, ZEq.encode.poly_eta_bad]
  simp only [ImplZ.wipe.wipe_poly, bind_tc_ok, bind_ok_r]

/-! ## The `_into` variants of KeyGen's arithmetic -/

theorem ZEq.keygen.add_poly_into_loop.body : @ImplZ.keygen.add_poly_into_loop.body = @Impl.ntt.add_poly_loop.body := by
  delta ImplZ.keygen.add_poly_into_loop.body Impl.ntt.add_poly_loop.body
  rw [ZEq.field.add]

theorem ZEq.keygen.add_poly_into_loop (a b out : Array U32 256#usize) (i : Usize) :
    ImplZ.keygen.add_poly_into_loop a b out i = Impl.ntt.add_poly_loop a b out i := by
  unfold ImplZ.keygen.add_poly_into_loop Impl.ntt.add_poly_loop
  rw [ZEq.keygen.add_poly_into_loop.body]

/-- `add_poly_into a b out` is `add_poly a b`, whatever `out` holds. -/
theorem ZEq.keygen.add_poly_into (a b out : Array U32 256#usize) :
    ImplZ.keygen.add_poly_into a b out = Impl.ntt.add_poly a b := by
  unfold ImplZ.keygen.add_poly_into Impl.ntt.add_poly
  rw [ZEq.keygen.add_poly_into_loop]

theorem ZEq.rounding.poly_power2round_into_loop.body :
    @ImplZ.rounding.poly_power2round_into_loop.body = @Impl.rounding.poly_power2round_loop.body := by
  delta ImplZ.rounding.poly_power2round_into_loop.body Impl.rounding.poly_power2round_loop.body
  rw [ZEq.rounding.power2round]

theorem ZEq.rounding.poly_power2round_into_loop (t t1 t0 : Array U32 256#usize) (j : Usize) :
    ImplZ.rounding.poly_power2round_into_loop t t1 t0 j = Impl.rounding.poly_power2round_loop t t1 t0 j := by
  unfold ImplZ.rounding.poly_power2round_into_loop Impl.rounding.poly_power2round_loop
  rw [ZEq.rounding.poly_power2round_into_loop.body]

/-- `poly_power2round_into t t1 t0` is `poly_power2round t`, whatever `t1` and `t0` hold. -/
theorem ZEq.rounding.poly_power2round_into (t t1 t0 : Array U32 256#usize) :
    ImplZ.rounding.poly_power2round_into t t1 t0 = Impl.rounding.poly_power2round t := by
  unfold ImplZ.rounding.poly_power2round_into Impl.rounding.poly_power2round
  rw [ZEq.rounding.poly_power2round_into_loop]

theorem ZEq.keygen.vec_power2round_into_loop.body :
    @ImplZ.keygen.vec_power2round_into_loop.body = @Impl.keygen.vec_power2round_loop.body := by
  funext K t t1 t0 i
  unfold ImplZ.keygen.vec_power2round_into_loop.body Impl.keygen.vec_power2round_loop.body
  by_cases hi : i < K
  · simp only [if_pos hi]
    have hi' : i.val < K.val := hi
    obtain ⟨a, ht⟩ := index_some t i hi'
    obtain ⟨b, ht1⟩ := index_some t1 i hi'
    obtain ⟨c, ht0⟩ := index_some t0 i hi'
    simp only [index_usize_of ht, index_mut_of ht1, index_mut_of ht0, update_of ht1, update_of ht0,
      ZEq.rounding.poly_power2round_into, bind_tc_ok]
    all_goals rfl
  · simp only [if_neg hi]

theorem ZEq.keygen.vec_power2round_into_loop {K : Usize} (t t1 t0 : Array (Array U32 256#usize) K) (i : Usize) :
    ImplZ.keygen.vec_power2round_into_loop t t1 t0 i = Impl.keygen.vec_power2round_loop t t1 t0 i := by
  unfold ImplZ.keygen.vec_power2round_into_loop Impl.keygen.vec_power2round_loop
  rw [ZEq.keygen.vec_power2round_into_loop.body]

/-- `vec_power2round_into t t1 t0` is `vec_power2round t`, whatever `t1` and `t0` hold. -/
theorem ZEq.keygen.vec_power2round_into {K : Usize} (t t1 t0 : Array (Array U32 256#usize) K) :
    ImplZ.keygen.vec_power2round_into t t1 t0 = Impl.keygen.vec_power2round t := by
  unfold ImplZ.keygen.vec_power2round_into Impl.keygen.vec_power2round
  rw [ZEq.keygen.vec_power2round_into_loop]

theorem ZEq.keygen.compute_t_into_loop.body :
    @ImplZ.keygen.compute_t_into_loop.body = @Impl.keygen.compute_t_loop.body := by
  funext K s2 prod t i
  unfold ImplZ.keygen.compute_t_into_loop.body Impl.keygen.compute_t_loop.body
  rw [ZEq.ntt.ntt_inverse_in_place, ← ProofsZ.ntt_inverse_eq_in_place]
  by_cases hi : i < K
  · simp only [if_pos hi]
    have hi' : i.val < K.val := hi
    obtain ⟨a, hp⟩ := index_some prod i hi'
    obtain ⟨b, hs⟩ := index_some s2 i hi'
    obtain ⟨c, ht⟩ := index_some t i hi'
    simp only [index_usize_of hp, index_usize_of hs, index_mut_of ht, update_of ht, ZEq.keygen.add_poly_into,
      ImplZ.wipe.wipe_poly, bind_tc_ok]
    all_goals rfl
  · simp only [if_neg hi]

theorem ZEq.keygen.compute_t_into_loop {K : Usize} (s2 t prod : Array (Array U32 256#usize) K) (i : Usize) :
    ImplZ.keygen.compute_t_into_loop s2 t prod i = Impl.keygen.compute_t_loop s2 prod t i := by
  unfold ImplZ.keygen.compute_t_into_loop Impl.keygen.compute_t_loop
  rw [ZEq.keygen.compute_t_into_loop.body]

/-! ## Facts about the default build used by the layers above -/

/-- The default build's `ntt_vec_into v out` is its `ntt_vec v`, whatever `out` holds. -/
theorem ProofsZ.ntt_vec_into_eq {N : Usize} (v out : Array (Array U32 256#usize) N) :
    Impl.ntt.ntt_vec_into v out = Impl.ntt.ntt_vec v := by
  have hb : @Impl.ntt.ntt_vec_into_loop.body = @Impl.ntt.ntt_vec_loop.body := by
    funext N v out i
    unfold Impl.ntt.ntt_vec_into_loop.body Impl.ntt.ntt_vec_loop.body
    rw [ProofsZ.ntt_eq_in_place]
  unfold Impl.ntt.ntt_vec_into Impl.ntt.ntt_vec Impl.ntt.ntt_vec_into_loop Impl.ntt.ntt_vec_loop
  rw [hb]

/-- The default build's `matrix_vector_ntt_into m v out` is its `matrix_vector_ntt m v`, whatever `out` holds. -/
theorem ProofsZ.matrix_vector_ntt_into_eq {K L : Usize} (m : Array (Array (Array U32 256#usize) L) K)
    (v : Array (Array U32 256#usize) L) (out : Array (Array U32 256#usize) K) :
    Impl.ntt.matrix_vector_ntt_into m v out = Impl.ntt.matrix_vector_ntt m v := by
  unfold Impl.ntt.matrix_vector_ntt Impl.ntt.matrix_vector_ntt_into
  rfl

/-! ## More functions the feature changes (wipes added; no change of shape) -/

theorem ZEq.encode.pack_signed : @ImplZ.encode.pack_signed = @Impl.encode.pack_signed := by
  funext w b c out
  unfold ImplZ.encode.pack_signed Impl.encode.pack_signed
  rewrite [ZEq.encode.pack_signed_loop, ZEq.encode.bit_pack]
  simp only [ImplZ.wipe.wipe_poly, bind_tc_ok, bind_ok_r]

theorem ZEq.ntt.scalar_vector_ntt_inverse_into_loop.body :
    @ImplZ.ntt.scalar_vector_ntt_inverse_into_loop.body = @Impl.ntt.scalar_vector_ntt_inverse_into_loop.body := by
  funext N c_hat v_hat out i
  unfold ImplZ.ntt.scalar_vector_ntt_inverse_into_loop.body Impl.ntt.scalar_vector_ntt_inverse_into_loop.body
  rewrite [ZEq.ntt.multiply_ntt, ZEq.ntt.ntt_inverse_in_place]
  simp only [ImplZ.wipe.wipe_poly, bind_tc_ok]

theorem ZEq.sign.response_into_loop1.body :
    @ImplZ.sign.response_into_loop1.body = @Impl.sign.response_into_loop1.body := by
  funext K p w cs2 w_cs2 r0 i
  unfold ImplZ.sign.response_into_loop1.body Impl.sign.response_into_loop1.body
  rewrite [ZEq.ntt.sub_poly, ZEq.rounding.poly_low_bits]
  simp only [ImplZ.wipe.wipe_poly, bind_tc_ok]

theorem ZEq.sign.attempt_loop.body : @ImplZ.sign.attempt_loop.body = @Impl.sign.attempt_loop.body := by
  funext K p w_hat w w1 i
  unfold ImplZ.sign.attempt_loop.body Impl.sign.attempt_loop.body
  rewrite [ZEq.ntt.ntt_inverse_in_place, ZEq.rounding.poly_high_bits]
  rw [← ProofsZ.ntt_inverse_eq_in_place]
  by_cases hi : i < K
  · simp only [if_pos hi]
    have hi' : i.val < K.val := hi
    obtain ⟨a, hwh⟩ := index_some w_hat i hi'
    obtain ⟨b, hw⟩ := index_some w i hi'
    obtain ⟨c, hw1⟩ := index_some w1 i hi'
    -- the zeroize build writes ŵ_i into w, transforms it there and reads it back; set_set makes its w the default
    -- build's (the pair match it binds is reduced by `rfl`)
    simp only [index_usize_of hwh, update_of hw, update_of hw1, index_mut_of (set_self w i a hi'), set_set,
      bind_tc_ok]
    rfl
  · simp only [if_neg hi]

/-! ## Loops whose stop value the feature changes

The zeroize build's loop also returns the state it leaves behind (a sponge, a buffer), which the function then wipes; the
default build's loop returns only the result. The bodies take the same steps (the `StepRel` lemmas, applied repeatedly
down to the leaves), so the default build's loop is the first component of the zeroize build's (`loop_map_done`). -/

theorem ProofsZ.rej_bounded_poly_body (p : Impl.params.Params) (a : Array U32 256#usize) (ctx : Impl.keccak.Shake)
    (j : Usize) : StepRel (fun x y => x = y) Prod.fst (ImplZ.sampling.rej_bounded_poly_loop.body p a ctx j)
      (Impl.sampling.rej_bounded_poly_loop.body p a ctx j) := by
  unfold ImplZ.sampling.rej_bounded_poly_loop.body Impl.sampling.rej_bounded_poly_loop.body
  rewrite [ZEq.keccak.Shake.squeeze, ZEq.sampling.coeff_from_half_byte]
  repeat' (first
      | exact StepRel.cont rfl
      | exact StepRel.done rfl
      | exact StepRel.fail _
      | (apply StepRel.bind4; intro _ _ _ _; try dsimp only)
      | (apply StepRel.bind3; intro _ _ _; try dsimp only)
      | (apply StepRel.bind2; intro _ _; try dsimp only)
      | (apply StepRel.bind; intro _; try dsimp only)
      | (apply StepRel.ite <;> intro _)
      | (split <;> (try subst_vars) <;> (try dsimp only)))

theorem ProofsZ.rej_bounded_poly_loop_eq (p : Impl.params.Params) (a : Array U32 256#usize)
    (ctx : Impl.keccak.Shake) (j : Usize) :
    Impl.sampling.rej_bounded_poly_loop p a ctx j =
      (do let r ← ImplZ.sampling.rej_bounded_poly_loop p a ctx j; ok r.1) := by
  unfold ImplZ.sampling.rej_bounded_poly_loop Impl.sampling.rej_bounded_poly_loop
  exact loop_map_done _ _ Prod.fst (fun ⟨a, ctx, j⟩ => ProofsZ.rej_bounded_poly_body p a ctx j) (a, ctx, j)

theorem ZEq.sampling.rej_bounded_poly : @ImplZ.sampling.rej_bounded_poly = @Impl.sampling.rej_bounded_poly := by
  funext p rho
  unfold ImplZ.sampling.rej_bounded_poly Impl.sampling.rej_bounded_poly
  rewrite [ZEq.keccak.Shake.shake256, ZEq.keccak.Shake.absorb, ZEq.keccak.Shake.finalize]
  simp only [ProofsZ.rej_bounded_poly_loop_eq, ImplZ.keccak.Shake.wipe, bind_tc_ok]
  all_goals rfl

theorem ProofsZ.sample_in_ball_body (i : Usize) (h : U64) (c : Array U32 256#usize) (ctx : Impl.keccak.Shake)
    (i1 : Usize) : StepRel (fun x y => x = y) Prod.fst (ImplZ.sampling.sample_in_ball_loop1.body i h c ctx i1)
      (Impl.sampling.sample_in_ball_loop1.body i h c ctx i1) := by
  unfold ImplZ.sampling.sample_in_ball_loop1.body Impl.sampling.sample_in_ball_loop1.body
  rewrite [ZEq.keccak.Shake.squeeze, ZEq.sampling.sample_in_ball_loop1_loop0, ZEq.field.Q]
  repeat' (first
      | exact StepRel.cont rfl
      | exact StepRel.done rfl
      | exact StepRel.fail _
      | (apply StepRel.bind4; intro _ _ _ _; try dsimp only)
      | (apply StepRel.bind3; intro _ _ _; try dsimp only)
      | (apply StepRel.bind2; intro _ _; try dsimp only)
      | (apply StepRel.bind; intro _; try dsimp only)
      | (apply StepRel.ite <;> intro _)
      | (split <;> (try subst_vars) <;> (try dsimp only)))

theorem ProofsZ.sample_in_ball_loop1_eq (i : Usize) (c : Array U32 256#usize) (ctx : Impl.keccak.Shake) (h : U64)
    (i1 : Usize) :
    Impl.sampling.sample_in_ball_loop1 i c ctx h i1 =
      (do let r ← ImplZ.sampling.sample_in_ball_loop1 i c ctx h i1; ok r.1) := by
  unfold ImplZ.sampling.sample_in_ball_loop1 Impl.sampling.sample_in_ball_loop1
  exact loop_map_done _ _ Prod.fst (fun ⟨c, ctx, i1⟩ => ProofsZ.sample_in_ball_body i h c ctx i1) (c, ctx, i1)

theorem ZEq.sampling.sample_in_ball : @ImplZ.sampling.sample_in_ball = @Impl.sampling.sample_in_ball := by
  funext p rho
  unfold ImplZ.sampling.sample_in_ball Impl.sampling.sample_in_ball
  rewrite [ZEq.keccak.Shake.shake256, ZEq.keccak.Shake.absorb, ZEq.keccak.Shake.finalize, ZEq.keccak.Shake.squeeze,
    ZEq.sampling.sample_in_ball_loop0]
  simp only [ProofsZ.sample_in_ball_loop1_eq, ImplZ.keccak.Shake.wipe, ImplZ.wipe.wipe_bytes, bind_tc_ok,
    bind_assoc_eq]
  all_goals rfl

theorem ProofsZ.expand_mask_body {L : Usize} (p : Impl.params.Params) (i : U32) (rho : Array U8 64#usize) (mu : U16)
    (y : Array (Array U32 256#usize) L) (v : Array U8 640#usize) (r : Usize) :
    StepRel (fun x y => x = y) Prod.fst (ImplZ.sampling.expand_mask_loop0.body p i rho mu y v r)
      (Impl.sampling.expand_mask_loop0.body p i rho mu y v r) := by
  unfold ImplZ.sampling.expand_mask_loop0.body Impl.sampling.expand_mask_loop0.body
  rewrite [ZEq.keccak.Shake.shake256, ZEq.keccak.Shake.absorb, ZEq.keccak.Shake.finalize, ZEq.keccak.Shake.squeeze,
    ZEq.encode.bit_unpack, ZEq.sampling.expand_mask_loop0_loop0]
  simp only [ImplZ.keccak.Shake.wipe, ImplZ.wipe.wipe_poly, bind_tc_ok]
  repeat' (first
      | exact StepRel.cont rfl
      | exact StepRel.done rfl
      | exact StepRel.fail _
      | (apply StepRel.bind4; intro _ _ _ _; try dsimp only)
      | (apply StepRel.bind3; intro _ _ _; try dsimp only)
      | (apply StepRel.bind2; intro _ _; try dsimp only)
      | (apply StepRel.bind; intro _; try dsimp only)
      | (apply StepRel.ite <;> intro _)
      | (split <;> (try subst_vars) <;> (try dsimp only)))

theorem ProofsZ.expand_mask_loop0_eq {L : Usize} (p : Impl.params.Params) (i : U32) (rho : Array U8 64#usize)
    (mu : U16) (y : Array (Array U32 256#usize) L) (v : Array U8 640#usize) (r : Usize) :
    Impl.sampling.expand_mask_loop0 p i rho mu y v r =
      (do let x ← ImplZ.sampling.expand_mask_loop0 p i rho mu y v r; ok x.1) := by
  unfold ImplZ.sampling.expand_mask_loop0 Impl.sampling.expand_mask_loop0
  exact loop_map_done _ _ Prod.fst (fun ⟨y, v, r⟩ => ProofsZ.expand_mask_body p i rho mu y v r) (y, v, r)

theorem ZEq.sampling.expand_mask : @ImplZ.sampling.expand_mask = @Impl.sampling.expand_mask := by
  funext L p rho mu
  unfold ImplZ.sampling.expand_mask Impl.sampling.expand_mask
  simp only [ProofsZ.expand_mask_loop0_eq, ImplZ.wipe.wipe_bytes, bind_tc_ok]
  all_goals rfl

theorem ProofsZ.expand_s_body {K : Usize} (L : Usize) (p : Impl.params.Params) (s2 : Array (Array U32 256#usize) K)
    (seed : Array U8 66#usize) (r : Usize) :
    StepRel (fun x y => x = y) Prod.fst (ImplZ.sampling.expand_s_loop2.body L p s2 seed r)
      (Impl.sampling.expand_s_loop2.body L p s2 seed r) := by
  unfold ImplZ.sampling.expand_s_loop2.body Impl.sampling.expand_s_loop2.body
  rewrite [ZEq.sampling.rej_bounded_poly]
  repeat' (first
      | exact StepRel.cont rfl
      | exact StepRel.done rfl
      | exact StepRel.fail _
      | (apply StepRel.bind4; intro _ _ _ _; try dsimp only)
      | (apply StepRel.bind3; intro _ _ _; try dsimp only)
      | (apply StepRel.bind2; intro _ _; try dsimp only)
      | (apply StepRel.bind; intro _; try dsimp only)
      | (apply StepRel.ite <;> intro _)
      | (split <;> (try subst_vars) <;> (try dsimp only)))

theorem ProofsZ.expand_s_loop2_eq {K : Usize} (L : Usize) (p : Impl.params.Params)
    (s2 : Array (Array U32 256#usize) K) (seed : Array U8 66#usize) (r : Usize) :
    Impl.sampling.expand_s_loop2 L p s2 seed r =
      (do let x ← ImplZ.sampling.expand_s_loop2 L p s2 seed r; ok x.1) := by
  unfold ImplZ.sampling.expand_s_loop2 Impl.sampling.expand_s_loop2
  exact loop_map_done _ _ Prod.fst (fun ⟨s2, seed, r⟩ => ProofsZ.expand_s_body L p s2 seed r) (s2, seed, r)

/-! ## `expand_s_into` is `expand_s` -/

theorem ProofsZ.expand_s_into_body2 {K : Usize} (L : Usize) (p : Impl.params.Params)
    (s2 : Array (Array U32 256#usize) K) (seed : Array U8 66#usize) (r : Usize) :
    StepRel (fun x y => x = y) Prod.fst (ImplZ.sampling.expand_s_into_loop2.body L p s2 seed r)
      (Impl.sampling.expand_s_loop2.body L p s2 seed r) := by
  unfold ImplZ.sampling.expand_s_into_loop2.body Impl.sampling.expand_s_loop2.body
  rewrite [ZEq.sampling.rej_bounded_poly]
  repeat' (first
      | exact StepRel.cont rfl
      | exact StepRel.done rfl
      | exact StepRel.fail _
      | (apply StepRel.bind4; intro _ _ _ _; try dsimp only)
      | (apply StepRel.bind3; intro _ _ _; try dsimp only)
      | (apply StepRel.bind2; intro _ _; try dsimp only)
      | (apply StepRel.bind; intro _; try dsimp only)
      | (apply StepRel.ite <;> intro _)
      | (split <;> (try subst_vars) <;> (try dsimp only)))

/-- `expand_s_into p ρ′ s1 s2` is `expand_s K L p ρ′`, whatever `s1` and `s2` hold. -/
theorem ZEq.sampling.expand_s_into {K L : Usize} (p : Impl.params.Params) (rho : Array U8 64#usize)
    (s1 : Array (Array U32 256#usize) L) (s2 : Array (Array U32 256#usize) K) :
    ImplZ.sampling.expand_s_into p rho s1 s2 = Impl.sampling.expand_s K L p rho := by
  have h0 : @ImplZ.sampling.expand_s_into_loop0.body = @Impl.sampling.expand_s_loop0.body := by
    delta ImplZ.sampling.expand_s_into_loop0.body Impl.sampling.expand_s_loop0.body; rfl
  have h1 : @ImplZ.sampling.expand_s_into_loop1.body = @Impl.sampling.expand_s_loop1.body := by
    delta ImplZ.sampling.expand_s_into_loop1.body Impl.sampling.expand_s_loop1.body
    rw [ZEq.sampling.rej_bounded_poly]
  have l2 : ∀ (s2 : Array (Array U32 256#usize) K) seed r,
      Impl.sampling.expand_s_loop2 L p s2 seed r =
        (do let x ← ImplZ.sampling.expand_s_into_loop2 L p s2 seed r; ok x.1) := by
    intro s2 seed r
    unfold ImplZ.sampling.expand_s_into_loop2 Impl.sampling.expand_s_loop2
    exact loop_map_done _ _ Prod.fst (fun ⟨s2, seed, r⟩ => ProofsZ.expand_s_into_body2 L p s2 seed r) (s2, seed, r)
  unfold ImplZ.sampling.expand_s_into Impl.sampling.expand_s ImplZ.sampling.expand_s_into_loop0
    ImplZ.sampling.expand_s_into_loop1 Impl.sampling.expand_s_loop0 Impl.sampling.expand_s_loop1
  rw [h0, h1]
  simp only [l2, ImplZ.wipe.wipe_bytes, bind_tc_ok, bind_assoc_eq]
  all_goals rfl
