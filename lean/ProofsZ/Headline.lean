import ProofsZ.Defs
import Proofs.FieldFast
import Proofs.NTT
import Proofs.NTTInverse
import Proofs.Repr
import Proofs.NTTOps
import Proofs.Coeff
import Proofs.Rounding
import Proofs.Keccak
import Proofs.Hint
import Proofs.EncodeKeys
import Proofs.SigCodec
import Proofs.SampleA
import Proofs.SampleBall
import Proofs.ExpandMask
import Proofs.Steps
import Proofs.SampleS
import Proofs.StdParams
import Proofs.SampleBallWitness
import Proofs.Bridge
import Proofs.Witnesses
import Proofs.KeyGen
import Proofs.Verify
import Proofs.Sign
import Proofs.API
import Proofs.CorrBall
import Proofs.CorrRound
import Proofs.CorrCodec
import Proofs.CorrNTT
import Proofs.Correctness
import Proofs.APIInternal
import Proofs.SkWellFormed
import Proofs.Partial
import Proofs.PartialSample
import Proofs.PartialBall
import Proofs.PartialVerify
import Proofs.PartialAPI
import Proofs.PartialSampleS
import Proofs.PartialKeyGen
import Proofs.PartialSign
import Proofs.ExpandA4
import Proofs.PkFromSk
import Proofs.Divergence
import Proofs.PreparedVerify
import Proofs.PreparedSign

/-!
# The headline theorems of the zeroize build

One line for each theorem of lean/headline-theorems.txt (scripts/check-zeroize-headlines.py checks that none is missing):
- `theorem ProofsZ.T : zeroize_stmt% Proofs.T := zeroize_pf% Proofs.T`: the same statement about the zeroize build
  (lean/ProofsZ/Transfer computes it and its proof from `Proofs.T`; the kernel checks it);
- `zeroize_shared Proofs.T`: the statement is about the specification only (no function of either build), so it holds
  for the zeroize build as it stands;
- `zeroize_excluded Proofs.T "reason"`: no counterpart, for the reason given (Lean checks that it does not transfer).

The four definitions of lean/Proofs these statements use that call functions of the default build are transferred in
lean/ProofsZ/Defs.
-/

theorem ProofsZ.mul_shoup_spec : zeroize_stmt% Proofs.mul_shoup_spec := zeroize_pf% Proofs.mul_shoup_spec
theorem ProofsZ.mont_reduce_spec : zeroize_stmt% Proofs.mont_reduce_spec := zeroize_pf% Proofs.mont_reduce_spec
theorem ProofsZ.mul_mont_spec : zeroize_stmt% Proofs.mul_mont_spec := zeroize_pf% Proofs.mul_mont_spec
theorem ProofsZ.small_reduce_spec : zeroize_stmt% Proofs.small_reduce_spec := zeroize_pf% Proofs.small_reduce_spec
theorem ProofsZ.small_reduce_barrier_eq : zeroize_stmt% Proofs.small_reduce_barrier_eq := zeroize_pf% Proofs.small_reduce_barrier_eq
theorem ProofsZ.barrett_reduce_spec : zeroize_stmt% Proofs.barrett_reduce_spec := zeroize_pf% Proofs.barrett_reduce_spec
theorem ProofsZ.add_spec : zeroize_stmt% Proofs.add_spec := zeroize_pf% Proofs.add_spec
theorem ProofsZ.sub_spec : zeroize_stmt% Proofs.sub_spec := zeroize_pf% Proofs.sub_spec
theorem ProofsZ.shoup_tables : zeroize_stmt% Proofs.shoup_tables := zeroize_pf% Proofs.shoup_tables
theorem ProofsZ.f_shoup_eq : zeroize_stmt% Proofs.f_shoup_eq := zeroize_pf% Proofs.f_shoup_eq
theorem ProofsZ.ntt_correct : zeroize_stmt% Proofs.ntt_correct := zeroize_pf% Proofs.ntt_correct
theorem ProofsZ.ntt_inverse_correct : zeroize_stmt% Proofs.ntt_inverse_correct := zeroize_pf% Proofs.ntt_inverse_correct
theorem ProofsZ.ML_DSA_44_valid : zeroize_stmt% Proofs.ML_DSA_44_valid := zeroize_pf% Proofs.ML_DSA_44_valid
theorem ProofsZ.ML_DSA_65_valid : zeroize_stmt% Proofs.ML_DSA_65_valid := zeroize_pf% Proofs.ML_DSA_65_valid
theorem ProofsZ.ML_DSA_87_valid : zeroize_stmt% Proofs.ML_DSA_87_valid := zeroize_pf% Proofs.ML_DSA_87_valid
theorem ProofsZ.infinity_norm_repr : zeroize_stmt% Proofs.infinity_norm_repr := zeroize_pf% Proofs.infinity_norm_repr
theorem ProofsZ.vec_infinity_norm_spec : zeroize_stmt% Proofs.vec_infinity_norm_spec := zeroize_pf% Proofs.vec_infinity_norm_spec
theorem ProofsZ.add_poly_spec : zeroize_stmt% Proofs.add_poly_spec := zeroize_pf% Proofs.add_poly_spec
theorem ProofsZ.sub_poly_spec : zeroize_stmt% Proofs.sub_poly_spec := zeroize_pf% Proofs.sub_poly_spec
theorem ProofsZ.multiply_ntt_spec : zeroize_stmt% Proofs.multiply_ntt_spec := zeroize_pf% Proofs.multiply_ntt_spec
theorem ProofsZ.ntt_vec_spec : zeroize_stmt% Proofs.ntt_vec_spec := zeroize_pf% Proofs.ntt_vec_spec
theorem ProofsZ.scalar_vector_ntt_inverse_spec : zeroize_stmt% Proofs.scalar_vector_ntt_inverse_spec := zeroize_pf% Proofs.scalar_vector_ntt_inverse_spec
theorem ProofsZ.matrix_vector_ntt_spec : zeroize_stmt% Proofs.matrix_vector_ntt_spec := zeroize_pf% Proofs.matrix_vector_ntt_spec
theorem ProofsZ.neg_zmod : zeroize_stmt% Proofs.neg_zmod := zeroize_pf% Proofs.neg_zmod
theorem ProofsZ.coeff_from_three_bytes_spec : zeroize_stmt% Proofs.coeff_from_three_bytes_spec := zeroize_pf% Proofs.coeff_from_three_bytes_spec
theorem ProofsZ.coeff_from_half_byte_spec : zeroize_stmt% Proofs.coeff_from_half_byte_spec := zeroize_pf% Proofs.coeff_from_half_byte_spec
theorem ProofsZ.power2round_spec : zeroize_stmt% Proofs.power2round_spec := zeroize_pf% Proofs.power2round_spec
theorem ProofsZ.decompose_spec : zeroize_stmt% Proofs.decompose_spec := zeroize_pf% Proofs.decompose_spec
theorem ProofsZ.high_bits_spec : zeroize_stmt% Proofs.high_bits_spec := zeroize_pf% Proofs.high_bits_spec
theorem ProofsZ.low_bits_spec : zeroize_stmt% Proofs.low_bits_spec := zeroize_pf% Proofs.low_bits_spec
theorem ProofsZ.make_hint_spec : zeroize_stmt% Proofs.make_hint_spec := zeroize_pf% Proofs.make_hint_spec
theorem ProofsZ.use_hint_spec : zeroize_stmt% Proofs.use_hint_spec := zeroize_pf% Proofs.use_hint_spec
theorem ProofsZ.poly_high_bits_spec : zeroize_stmt% Proofs.poly_high_bits_spec := zeroize_pf% Proofs.poly_high_bits_spec
theorem ProofsZ.poly_low_bits_spec : zeroize_stmt% Proofs.poly_low_bits_spec := zeroize_pf% Proofs.poly_low_bits_spec
theorem ProofsZ.poly_use_hint_spec : zeroize_stmt% Proofs.poly_use_hint_spec := zeroize_pf% Proofs.poly_use_hint_spec
theorem ProofsZ.use_hint_g32_spec : zeroize_stmt% Proofs.use_hint_g32_spec := zeroize_pf% Proofs.use_hint_g32_spec
theorem ProofsZ.use_hint_g88_spec : zeroize_stmt% Proofs.use_hint_g88_spec := zeroize_pf% Proofs.use_hint_g88_spec
theorem ProofsZ.poly_use_hint_pub_spec : zeroize_stmt% Proofs.poly_use_hint_pub_spec := zeroize_pf% Proofs.poly_use_hint_pub_spec
theorem ProofsZ.poly_power2round_spec : zeroize_stmt% Proofs.poly_power2round_spec := zeroize_pf% Proofs.poly_power2round_spec
theorem ProofsZ.rounding_hypotheses_ML_DSA_44 : zeroize_stmt% Proofs.rounding_hypotheses_ML_DSA_44 := zeroize_pf% Proofs.rounding_hypotheses_ML_DSA_44
theorem ProofsZ.rounding_hypotheses_ML_DSA_65 : zeroize_stmt% Proofs.rounding_hypotheses_ML_DSA_65 := zeroize_pf% Proofs.rounding_hypotheses_ML_DSA_65
theorem ProofsZ.rounding_hypotheses_ML_DSA_87 : zeroize_stmt% Proofs.rounding_hypotheses_ML_DSA_87 := zeroize_pf% Proofs.rounding_hypotheses_ML_DSA_87
theorem ProofsZ.keccak_f1600_spec : zeroize_stmt% Proofs.keccak_f1600_spec := zeroize_pf% Proofs.keccak_f1600_spec
theorem ProofsZ.shake128_spec : zeroize_stmt% Proofs.shake128_spec := zeroize_pf% Proofs.shake128_spec
theorem ProofsZ.shake256_spec : zeroize_stmt% Proofs.shake256_spec := zeroize_pf% Proofs.shake256_spec
theorem ProofsZ.absorb_spec : zeroize_stmt% Proofs.absorb_spec := zeroize_pf% Proofs.absorb_spec
theorem ProofsZ.finalize_spec : zeroize_stmt% Proofs.finalize_spec := zeroize_pf% Proofs.finalize_spec
theorem ProofsZ.squeeze_spec : zeroize_stmt% Proofs.squeeze_spec := zeroize_pf% Proofs.squeeze_spec
theorem ProofsZ.squeeze_G_spec : zeroize_stmt% Proofs.squeeze_G_spec := zeroize_pf% Proofs.squeeze_G_spec
theorem ProofsZ.squeeze_H_spec : zeroize_stmt% Proofs.squeeze_H_spec := zeroize_pf% Proofs.squeeze_H_spec
theorem ProofsZ.squeeze_twice_spec : zeroize_stmt% Proofs.squeeze_twice_spec := zeroize_pf% Proofs.squeeze_twice_spec
theorem ProofsZ.absorb_two_spec : zeroize_stmt% Proofs.absorb_two_spec := zeroize_pf% Proofs.absorb_two_spec
theorem ProofsZ.absorb_append_eq : zeroize_stmt% Proofs.absorb_append_eq := zeroize_pf% Proofs.absorb_append_eq
theorem ProofsZ.shake128_abs : zeroize_stmt% Proofs.shake128_abs := zeroize_pf% Proofs.shake128_abs
theorem ProofsZ.shake256_abs : zeroize_stmt% Proofs.shake256_abs := zeroize_pf% Proofs.shake256_abs
theorem ProofsZ.finalize_exists : zeroize_stmt% Proofs.finalize_exists := zeroize_pf% Proofs.finalize_exists
theorem ProofsZ.shake256_correct : zeroize_stmt% Proofs.shake256_correct := zeroize_pf% Proofs.shake256_correct
theorem ProofsZ.hint_bit_unpack_spec : zeroize_stmt% Proofs.hint_bit_unpack_spec := zeroize_pf% Proofs.hint_bit_unpack_spec
theorem ProofsZ.hint_bit_pack_spec : zeroize_stmt% Proofs.hint_bit_pack_spec := zeroize_pf% Proofs.hint_bit_pack_spec
theorem ProofsZ.hint_bit_unpack_row_spec : zeroize_stmt% Proofs.hint_bit_unpack_row_spec := zeroize_pf% Proofs.hint_bit_unpack_row_spec
theorem ProofsZ.hint_bit_unpack_rows_spec : zeroize_stmt% Proofs.hint_bit_unpack_rows_spec := zeroize_pf% Proofs.hint_bit_unpack_rows_spec
theorem ProofsZ.hint_bit_unpack_padding_spec : zeroize_stmt% Proofs.hint_bit_unpack_padding_spec := zeroize_pf% Proofs.hint_bit_unpack_padding_spec
theorem ProofsZ.bit_pack_spec : zeroize_stmt% Proofs.bit_pack_spec := zeroize_pf% Proofs.bit_pack_spec
theorem ProofsZ.bit_pack_spec_repr : zeroize_stmt% Proofs.bit_pack_spec_repr := zeroize_pf% Proofs.bit_pack_spec_repr
theorem ProofsZ.bit_unpack_spec : zeroize_stmt% Proofs.bit_unpack_spec := zeroize_pf% Proofs.bit_unpack_spec
theorem ProofsZ.bit_unpack_spec_repr : zeroize_stmt% Proofs.bit_unpack_spec_repr := zeroize_pf% Proofs.bit_unpack_spec_repr
theorem ProofsZ.bit_unpack_pub_core : zeroize_stmt% Proofs.bit_unpack_pub_core := zeroize_pf% Proofs.bit_unpack_pub_core
theorem ProofsZ.bit_unpack_pub_spec_repr : zeroize_stmt% Proofs.bit_unpack_pub_spec_repr := zeroize_pf% Proofs.bit_unpack_pub_spec_repr
theorem ProofsZ.pack_signed_spec : zeroize_stmt% Proofs.pack_signed_spec := zeroize_pf% Proofs.pack_signed_spec
theorem ProofsZ.unpack_signed_spec : zeroize_stmt% Proofs.unpack_signed_spec := zeroize_pf% Proofs.unpack_signed_spec
theorem ProofsZ.w1_encode_spec : zeroize_stmt% Proofs.w1_encode_spec := zeroize_pf% Proofs.w1_encode_spec
theorem ProofsZ.pk_encode_spec : zeroize_stmt% Proofs.pk_encode_spec := zeroize_pf% Proofs.pk_encode_spec
theorem ProofsZ.pk_decode_spec : zeroize_stmt% Proofs.pk_decode_spec := zeroize_pf% Proofs.pk_decode_spec
theorem ProofsZ.sk_encode_spec : zeroize_stmt% Proofs.sk_encode_spec := zeroize_pf% Proofs.sk_encode_spec
theorem ProofsZ.sk_decode_spec : zeroize_stmt% Proofs.sk_decode_spec := zeroize_pf% Proofs.sk_decode_spec
theorem ProofsZ.sig_encode_spec : zeroize_stmt% Proofs.sig_encode_spec := zeroize_pf% Proofs.sig_encode_spec
theorem ProofsZ.sig_encode_signed_spec : zeroize_stmt% Proofs.sig_encode_signed_spec := zeroize_pf% Proofs.sig_encode_signed_spec
theorem ProofsZ.sig_decode_spec : zeroize_stmt% Proofs.sig_decode_spec := zeroize_pf% Proofs.sig_decode_spec
theorem ProofsZ.sigcodec_hypotheses_ML_DSA_44 : zeroize_stmt% Proofs.sigcodec_hypotheses_ML_DSA_44 := zeroize_pf% Proofs.sigcodec_hypotheses_ML_DSA_44
theorem ProofsZ.sigcodec_hypotheses_ML_DSA_65 : zeroize_stmt% Proofs.sigcodec_hypotheses_ML_DSA_65 := zeroize_pf% Proofs.sigcodec_hypotheses_ML_DSA_65
theorem ProofsZ.sigcodec_hypotheses_ML_DSA_87 : zeroize_stmt% Proofs.sigcodec_hypotheses_ML_DSA_87 := zeroize_pf% Proofs.sigcodec_hypotheses_ML_DSA_87
theorem ProofsZ.rej_ntt_poly_spec : zeroize_stmt% Proofs.rej_ntt_poly_spec := zeroize_pf% Proofs.rej_ntt_poly_spec
theorem ProofsZ.expand_a_spec : zeroize_stmt% Proofs.expand_a_spec := zeroize_pf% Proofs.expand_a_spec
theorem ProofsZ.expand_a_spec_valid : zeroize_stmt% Proofs.expand_a_spec_valid := zeroize_pf% Proofs.expand_a_spec_valid
theorem ProofsZ.sample_in_ball_spec : zeroize_stmt% Proofs.sample_in_ball_spec := zeroize_pf% Proofs.sample_in_ball_spec
theorem ProofsZ.expand_mask_spec : zeroize_stmt% Proofs.expand_mask_spec := zeroize_pf% Proofs.expand_mask_spec
theorem ProofsZ.expand_mask_exists : zeroize_stmt% Proofs.expand_mask_exists := zeroize_pf% Proofs.expand_mask_exists
theorem ProofsZ.scale_by_2d_spec : zeroize_stmt% Proofs.scale_by_2d_spec := zeroize_pf% Proofs.scale_by_2d_spec
theorem ProofsZ.scale_vec_by_2d_spec : zeroize_stmt% Proofs.scale_vec_by_2d_spec := zeroize_pf% Proofs.scale_vec_by_2d_spec
theorem ProofsZ.prefix_eq_spec : zeroize_stmt% Proofs.prefix_eq_spec := zeroize_pf% Proofs.prefix_eq_spec
theorem ProofsZ.ctx_prefix_spec : zeroize_stmt% Proofs.ctx_prefix_spec := zeroize_pf% Proofs.ctx_prefix_spec
theorem ProofsZ.response_spec : zeroize_stmt% Proofs.response_spec := zeroize_pf% Proofs.response_spec
theorem ProofsZ.hint_step_spec : zeroize_stmt% Proofs.hint_step_spec := zeroize_pf% Proofs.hint_step_spec
theorem ProofsZ.vec_power2round_spec : zeroize_stmt% Proofs.vec_power2round_spec := zeroize_pf% Proofs.vec_power2round_spec
theorem ProofsZ.rej_bounded_poly_spec : zeroize_stmt% Proofs.rej_bounded_poly_spec := zeroize_pf% Proofs.rej_bounded_poly_spec
theorem ProofsZ.expand_s_spec : zeroize_stmt% Proofs.expand_s_spec := zeroize_pf% Proofs.expand_s_spec
theorem ProofsZ.ML_DSA_44_std : zeroize_stmt% Proofs.ML_DSA_44_std := zeroize_pf% Proofs.ML_DSA_44_std
theorem ProofsZ.ML_DSA_65_std : zeroize_stmt% Proofs.ML_DSA_65_std := zeroize_pf% Proofs.ML_DSA_65_std
theorem ProofsZ.ML_DSA_87_std : zeroize_stmt% Proofs.ML_DSA_87_std := zeroize_pf% Proofs.ML_DSA_87_std
theorem ProofsZ.vec_infinity_norm_spec_zq : zeroize_stmt% Proofs.vec_infinity_norm_spec_zq := zeroize_pf% Proofs.vec_infinity_norm_spec_zq
theorem ProofsZ.vec_infinity_norm_lowbits_spec : zeroize_stmt% Proofs.vec_infinity_norm_lowbits_spec := zeroize_pf% Proofs.vec_infinity_norm_lowbits_spec
theorem ProofsZ.pk_decode_spec_range : zeroize_stmt% Proofs.pk_decode_spec_range := zeroize_pf% Proofs.pk_decode_spec_range
theorem ProofsZ.scale_vec_by_2d_pk_decode : zeroize_stmt% Proofs.scale_vec_by_2d_pk_decode := zeroize_pf% Proofs.scale_vec_by_2d_pk_decode
theorem ProofsZ.expand_s_premise_satisfiable_65 : zeroize_stmt% Proofs.expand_s_premise_satisfiable_65 := zeroize_pf% Proofs.expand_s_premise_satisfiable_65
theorem ProofsZ.keygen_internal_spec : zeroize_stmt% Proofs.keygen_internal_spec := zeroize_pf% Proofs.keygen_internal_spec
theorem ProofsZ.keygen_internal_correct : zeroize_stmt% Proofs.keygen_internal_correct := zeroize_pf% Proofs.keygen_internal_correct
theorem ProofsZ.verify_internal_spec : zeroize_stmt% Proofs.verify_internal_spec := zeroize_pf% Proofs.verify_internal_spec
theorem ProofsZ.verify_internal_correct : zeroize_stmt% Proofs.verify_internal_correct := zeroize_pf% Proofs.verify_internal_correct
theorem ProofsZ.verify_internal_correct_of_isSome : zeroize_stmt% Proofs.verify_internal_correct_of_isSome := zeroize_pf% Proofs.verify_internal_correct_of_isSome
theorem ProofsZ.Verify.verify_loop_spec : zeroize_stmt% Proofs.Verify.verify_loop_spec := zeroize_pf% Proofs.Verify.verify_loop_spec
theorem ProofsZ.Verify.w1_encode_spec_long : zeroize_stmt% Proofs.Verify.w1_encode_spec_long := zeroize_pf% Proofs.Verify.w1_encode_spec_long
theorem ProofsZ.Sign.sign_internal_spec_some : zeroize_stmt% Proofs.Sign.sign_internal_spec_some := zeroize_pf% Proofs.Sign.sign_internal_spec_some
theorem ProofsZ.Sign.sign_internal_spec_none : zeroize_stmt% Proofs.Sign.sign_internal_spec_none := zeroize_pf% Proofs.Sign.sign_internal_spec_none
theorem ProofsZ.Sign.sign_internal_core : zeroize_stmt% Proofs.Sign.sign_internal_core := zeroize_pf% Proofs.Sign.sign_internal_core
theorem ProofsZ.Sign.attempt_spec : zeroize_stmt% Proofs.Sign.attempt_spec := zeroize_pf% Proofs.Sign.attempt_spec
theorem ProofsZ.Sign.sign_loop_spec : zeroize_stmt% Proofs.Sign.sign_loop_spec := zeroize_pf% Proofs.Sign.sign_loop_spec
theorem ProofsZ.keygen_44_correct : zeroize_stmt% Proofs.keygen_44_correct := zeroize_pf% Proofs.keygen_44_correct
theorem ProofsZ.verify_44_correct : zeroize_stmt% Proofs.verify_44_correct := zeroize_pf% Proofs.verify_44_correct
theorem ProofsZ.verify_44_ctx_long : zeroize_stmt% Proofs.verify_44_ctx_long := zeroize_pf% Proofs.verify_44_ctx_long
theorem ProofsZ.sign_44_correct_some : zeroize_stmt% Proofs.sign_44_correct_some := zeroize_pf% Proofs.sign_44_correct_some
theorem ProofsZ.sign_44_correct_ctx_long : zeroize_stmt% Proofs.sign_44_correct_ctx_long := zeroize_pf% Proofs.sign_44_correct_ctx_long
theorem ProofsZ.sign_44_correct_exhausted : zeroize_stmt% Proofs.sign_44_correct_exhausted := zeroize_pf% Proofs.sign_44_correct_exhausted
theorem ProofsZ.keygen_65_correct : zeroize_stmt% Proofs.keygen_65_correct := zeroize_pf% Proofs.keygen_65_correct
theorem ProofsZ.verify_65_correct : zeroize_stmt% Proofs.verify_65_correct := zeroize_pf% Proofs.verify_65_correct
theorem ProofsZ.verify_65_ctx_long : zeroize_stmt% Proofs.verify_65_ctx_long := zeroize_pf% Proofs.verify_65_ctx_long
theorem ProofsZ.sign_65_correct_some : zeroize_stmt% Proofs.sign_65_correct_some := zeroize_pf% Proofs.sign_65_correct_some
theorem ProofsZ.sign_65_correct_ctx_long : zeroize_stmt% Proofs.sign_65_correct_ctx_long := zeroize_pf% Proofs.sign_65_correct_ctx_long
theorem ProofsZ.sign_65_correct_exhausted : zeroize_stmt% Proofs.sign_65_correct_exhausted := zeroize_pf% Proofs.sign_65_correct_exhausted
theorem ProofsZ.keygen_87_correct : zeroize_stmt% Proofs.keygen_87_correct := zeroize_pf% Proofs.keygen_87_correct
theorem ProofsZ.verify_87_correct : zeroize_stmt% Proofs.verify_87_correct := zeroize_pf% Proofs.verify_87_correct
theorem ProofsZ.verify_87_ctx_long : zeroize_stmt% Proofs.verify_87_ctx_long := zeroize_pf% Proofs.verify_87_ctx_long
theorem ProofsZ.sign_87_correct_some : zeroize_stmt% Proofs.sign_87_correct_some := zeroize_pf% Proofs.sign_87_correct_some
theorem ProofsZ.sign_87_correct_ctx_long : zeroize_stmt% Proofs.sign_87_correct_ctx_long := zeroize_pf% Proofs.sign_87_correct_ctx_long
theorem ProofsZ.sign_87_correct_exhausted : zeroize_stmt% Proofs.sign_87_correct_exhausted := zeroize_pf% Proofs.sign_87_correct_exhausted
theorem ProofsZ.correct_44 : zeroize_stmt% Proofs.correct_44 := zeroize_pf% Proofs.correct_44
theorem ProofsZ.correct_65 : zeroize_stmt% Proofs.correct_65 := zeroize_pf% Proofs.correct_65
theorem ProofsZ.correct_87 : zeroize_stmt% Proofs.correct_87 := zeroize_pf% Proofs.correct_87
theorem ProofsZ.sign_internal_44_correct_some : zeroize_stmt% Proofs.sign_internal_44_correct_some := zeroize_pf% Proofs.sign_internal_44_correct_some
theorem ProofsZ.sign_internal_44_correct_exhausted : zeroize_stmt% Proofs.sign_internal_44_correct_exhausted := zeroize_pf% Proofs.sign_internal_44_correct_exhausted
theorem ProofsZ.sign_internal_44_none_only_if : zeroize_stmt% Proofs.sign_internal_44_none_only_if := zeroize_pf% Proofs.sign_internal_44_none_only_if
theorem ProofsZ.verify_internal_44_correct : zeroize_stmt% Proofs.verify_internal_44_correct := zeroize_pf% Proofs.verify_internal_44_correct
theorem ProofsZ.sign_44_none_only_if : zeroize_stmt% Proofs.sign_44_none_only_if := zeroize_pf% Proofs.sign_44_none_only_if
theorem ProofsZ.sign_internal_65_correct_some : zeroize_stmt% Proofs.sign_internal_65_correct_some := zeroize_pf% Proofs.sign_internal_65_correct_some
theorem ProofsZ.sign_internal_65_correct_exhausted : zeroize_stmt% Proofs.sign_internal_65_correct_exhausted := zeroize_pf% Proofs.sign_internal_65_correct_exhausted
theorem ProofsZ.sign_internal_65_none_only_if : zeroize_stmt% Proofs.sign_internal_65_none_only_if := zeroize_pf% Proofs.sign_internal_65_none_only_if
theorem ProofsZ.verify_internal_65_correct : zeroize_stmt% Proofs.verify_internal_65_correct := zeroize_pf% Proofs.verify_internal_65_correct
theorem ProofsZ.sign_65_none_only_if : zeroize_stmt% Proofs.sign_65_none_only_if := zeroize_pf% Proofs.sign_65_none_only_if
theorem ProofsZ.sign_internal_87_correct_some : zeroize_stmt% Proofs.sign_internal_87_correct_some := zeroize_pf% Proofs.sign_internal_87_correct_some
theorem ProofsZ.sign_internal_87_correct_exhausted : zeroize_stmt% Proofs.sign_internal_87_correct_exhausted := zeroize_pf% Proofs.sign_internal_87_correct_exhausted
theorem ProofsZ.sign_internal_87_none_only_if : zeroize_stmt% Proofs.sign_internal_87_none_only_if := zeroize_pf% Proofs.sign_internal_87_none_only_if
theorem ProofsZ.verify_internal_87_correct : zeroize_stmt% Proofs.verify_internal_87_correct := zeroize_pf% Proofs.verify_internal_87_correct
theorem ProofsZ.sign_87_none_only_if : zeroize_stmt% Proofs.sign_87_none_only_if := zeroize_pf% Proofs.sign_87_none_only_if
theorem ProofsZ.poly_eta_bad_loop_spec : zeroize_stmt% Proofs.poly_eta_bad_loop_spec := zeroize_pf% Proofs.poly_eta_bad_loop_spec
theorem ProofsZ.eta_block_bad_spec : zeroize_stmt% Proofs.eta_block_bad_spec := zeroize_pf% Proofs.eta_block_bad_spec
theorem ProofsZ.sk_is_well_formed_loop_spec : zeroize_stmt% Proofs.sk_is_well_formed_loop_spec := zeroize_pf% Proofs.sk_is_well_formed_loop_spec
theorem ProofsZ.sk_is_well_formed_spec : zeroize_stmt% Proofs.sk_is_well_formed_spec := zeroize_pf% Proofs.sk_is_well_formed_spec
theorem ProofsZ.skWellFormedAPI_spec : zeroize_stmt% Proofs.skWellFormedAPI_spec := zeroize_pf% Proofs.skWellFormedAPI_spec
theorem ProofsZ.sk_is_well_formed_44_correct : zeroize_stmt% Proofs.sk_is_well_formed_44_correct := zeroize_pf% Proofs.sk_is_well_formed_44_correct
theorem ProofsZ.sk_is_well_formed_65_correct : zeroize_stmt% Proofs.sk_is_well_formed_65_correct := zeroize_pf% Proofs.sk_is_well_formed_65_correct
theorem ProofsZ.sk_is_well_formed_87_correct : zeroize_stmt% Proofs.sk_is_well_formed_87_correct := zeroize_pf% Proofs.sk_is_well_formed_87_correct
theorem ProofsZ.rej_ntt_poly_partial : zeroize_stmt% Proofs.rej_ntt_poly_partial := zeroize_pf% Proofs.rej_ntt_poly_partial
theorem ProofsZ.expand_a_partial : zeroize_stmt% Proofs.expand_a_partial := zeroize_pf% Proofs.expand_a_partial
theorem ProofsZ.expand_a_hat_into_spec : zeroize_stmt% Proofs.expand_a_hat_into_spec := zeroize_pf% Proofs.expand_a_hat_into_spec
theorem ProofsZ.expand_a_hat_into_partial : zeroize_stmt% Proofs.expand_a_hat_into_partial := zeroize_pf% Proofs.expand_a_hat_into_partial
theorem ProofsZ.sample_in_ball_partial : zeroize_stmt% Proofs.sample_in_ball_partial := zeroize_pf% Proofs.sample_in_ball_partial
theorem ProofsZ.verify_internal_partial : zeroize_stmt% Proofs.verify_internal_partial := zeroize_pf% Proofs.verify_internal_partial
theorem ProofsZ.verify_44_partial : zeroize_stmt% Proofs.verify_44_partial := zeroize_pf% Proofs.verify_44_partial
theorem ProofsZ.verify_65_partial : zeroize_stmt% Proofs.verify_65_partial := zeroize_pf% Proofs.verify_65_partial
theorem ProofsZ.verify_87_partial : zeroize_stmt% Proofs.verify_87_partial := zeroize_pf% Proofs.verify_87_partial
theorem ProofsZ.verify_internal_44_partial : zeroize_stmt% Proofs.verify_internal_44_partial := zeroize_pf% Proofs.verify_internal_44_partial
theorem ProofsZ.verify_internal_65_partial : zeroize_stmt% Proofs.verify_internal_65_partial := zeroize_pf% Proofs.verify_internal_65_partial
theorem ProofsZ.verify_internal_87_partial : zeroize_stmt% Proofs.verify_internal_87_partial := zeroize_pf% Proofs.verify_internal_87_partial
theorem ProofsZ.verify_44_exact : zeroize_stmt% Proofs.verify_44_exact := zeroize_pf% Proofs.verify_44_exact
theorem ProofsZ.verify_65_exact : zeroize_stmt% Proofs.verify_65_exact := zeroize_pf% Proofs.verify_65_exact
theorem ProofsZ.verify_87_exact : zeroize_stmt% Proofs.verify_87_exact := zeroize_pf% Proofs.verify_87_exact
theorem ProofsZ.verify_internal_44_exact : zeroize_stmt% Proofs.verify_internal_44_exact := zeroize_pf% Proofs.verify_internal_44_exact
theorem ProofsZ.verify_internal_65_exact : zeroize_stmt% Proofs.verify_internal_65_exact := zeroize_pf% Proofs.verify_internal_65_exact
theorem ProofsZ.verify_internal_87_exact : zeroize_stmt% Proofs.verify_internal_87_exact := zeroize_pf% Proofs.verify_internal_87_exact
theorem ProofsZ.rej_bounded_poly_partial : zeroize_stmt% Proofs.rej_bounded_poly_partial := zeroize_pf% Proofs.rej_bounded_poly_partial
theorem ProofsZ.expand_s_partial : zeroize_stmt% Proofs.expand_s_partial := zeroize_pf% Proofs.expand_s_partial
theorem ProofsZ.keygen_internal_partial : zeroize_stmt% Proofs.keygen_internal_partial := zeroize_pf% Proofs.keygen_internal_partial
theorem ProofsZ.keygen_44_partial : zeroize_stmt% Proofs.keygen_44_partial := zeroize_pf% Proofs.keygen_44_partial
theorem ProofsZ.keygen_65_partial : zeroize_stmt% Proofs.keygen_65_partial := zeroize_pf% Proofs.keygen_65_partial
theorem ProofsZ.keygen_87_partial : zeroize_stmt% Proofs.keygen_87_partial := zeroize_pf% Proofs.keygen_87_partial
theorem ProofsZ.keygen_44_exact : zeroize_stmt% Proofs.keygen_44_exact := zeroize_pf% Proofs.keygen_44_exact
theorem ProofsZ.keygen_65_exact : zeroize_stmt% Proofs.keygen_65_exact := zeroize_pf% Proofs.keygen_65_exact
theorem ProofsZ.keygen_87_exact : zeroize_stmt% Proofs.keygen_87_exact := zeroize_pf% Proofs.keygen_87_exact
theorem ProofsZ.PartialSign.attempt_partial : zeroize_stmt% Proofs.PartialSign.attempt_partial := zeroize_pf% Proofs.PartialSign.attempt_partial
theorem ProofsZ.PartialSign.sign_loop_partial : zeroize_stmt% Proofs.PartialSign.sign_loop_partial := zeroize_pf% Proofs.PartialSign.sign_loop_partial
theorem ProofsZ.sign_internal_partial : zeroize_stmt% Proofs.sign_internal_partial := zeroize_pf% Proofs.sign_internal_partial
theorem ProofsZ.signInternalAPI_partial : zeroize_stmt% Proofs.signInternalAPI_partial := zeroize_pf% Proofs.signInternalAPI_partial
theorem ProofsZ.signAPI_partial : zeroize_stmt% Proofs.signAPI_partial := zeroize_pf% Proofs.signAPI_partial
theorem ProofsZ.sign_internal_44_partial : zeroize_stmt% Proofs.sign_internal_44_partial := zeroize_pf% Proofs.sign_internal_44_partial
theorem ProofsZ.sign_44_partial : zeroize_stmt% Proofs.sign_44_partial := zeroize_pf% Proofs.sign_44_partial
theorem ProofsZ.sign_internal_65_partial : zeroize_stmt% Proofs.sign_internal_65_partial := zeroize_pf% Proofs.sign_internal_65_partial
theorem ProofsZ.sign_65_partial : zeroize_stmt% Proofs.sign_65_partial := zeroize_pf% Proofs.sign_65_partial
theorem ProofsZ.sign_internal_87_partial : zeroize_stmt% Proofs.sign_internal_87_partial := zeroize_pf% Proofs.sign_internal_87_partial
theorem ProofsZ.sign_87_partial : zeroize_stmt% Proofs.sign_87_partial := zeroize_pf% Proofs.sign_87_partial
theorem ProofsZ.sign_internal_44_exact : zeroize_stmt% Proofs.sign_internal_44_exact := zeroize_pf% Proofs.sign_internal_44_exact
theorem ProofsZ.sign_44_exact : zeroize_stmt% Proofs.sign_44_exact := zeroize_pf% Proofs.sign_44_exact
theorem ProofsZ.sign_internal_65_exact : zeroize_stmt% Proofs.sign_internal_65_exact := zeroize_pf% Proofs.sign_internal_65_exact
theorem ProofsZ.sign_65_exact : zeroize_stmt% Proofs.sign_65_exact := zeroize_pf% Proofs.sign_65_exact
theorem ProofsZ.sign_internal_87_exact : zeroize_stmt% Proofs.sign_internal_87_exact := zeroize_pf% Proofs.sign_internal_87_exact
theorem ProofsZ.sign_87_exact : zeroize_stmt% Proofs.sign_87_exact := zeroize_pf% Proofs.sign_87_exact
theorem ProofsZ.poly_diff_spec : zeroize_stmt% Proofs.poly_diff_spec := zeroize_pf% Proofs.poly_diff_spec
theorem ProofsZ.vec_diff_spec : zeroize_stmt% Proofs.vec_diff_spec := zeroize_pf% Proofs.vec_diff_spec
theorem ProofsZ.pk_check_spec : zeroize_stmt% Proofs.pk_check_spec := zeroize_pf% Proofs.pk_check_spec
theorem ProofsZ.pk_from_sk_spec : zeroize_stmt% Proofs.pk_from_sk_spec := zeroize_pf% Proofs.pk_from_sk_spec
theorem ProofsZ.pk_from_sk_dspec : zeroize_stmt% Proofs.pk_from_sk_dspec := zeroize_pf% Proofs.pk_from_sk_dspec
theorem ProofsZ.pk_from_sk_44_dspec : zeroize_stmt% Proofs.pk_from_sk_44_dspec := zeroize_pf% Proofs.pk_from_sk_44_dspec
theorem ProofsZ.pk_from_sk_44_total : zeroize_stmt% Proofs.pk_from_sk_44_total := zeroize_pf% Proofs.pk_from_sk_44_total
theorem ProofsZ.pk_from_sk_44_exact : zeroize_stmt% Proofs.pk_from_sk_44_exact := zeroize_pf% Proofs.pk_from_sk_44_exact
theorem ProofsZ.pk_from_sk_44_consistent : zeroize_stmt% Proofs.pk_from_sk_44_consistent := zeroize_pf% Proofs.pk_from_sk_44_consistent
theorem ProofsZ.pk_from_sk_65_dspec : zeroize_stmt% Proofs.pk_from_sk_65_dspec := zeroize_pf% Proofs.pk_from_sk_65_dspec
theorem ProofsZ.pk_from_sk_65_total : zeroize_stmt% Proofs.pk_from_sk_65_total := zeroize_pf% Proofs.pk_from_sk_65_total
theorem ProofsZ.pk_from_sk_65_exact : zeroize_stmt% Proofs.pk_from_sk_65_exact := zeroize_pf% Proofs.pk_from_sk_65_exact
theorem ProofsZ.pk_from_sk_65_consistent : zeroize_stmt% Proofs.pk_from_sk_65_consistent := zeroize_pf% Proofs.pk_from_sk_65_consistent
theorem ProofsZ.pk_from_sk_87_dspec : zeroize_stmt% Proofs.pk_from_sk_87_dspec := zeroize_pf% Proofs.pk_from_sk_87_dspec
theorem ProofsZ.pk_from_sk_87_total : zeroize_stmt% Proofs.pk_from_sk_87_total := zeroize_pf% Proofs.pk_from_sk_87_total
theorem ProofsZ.pk_from_sk_87_exact : zeroize_stmt% Proofs.pk_from_sk_87_exact := zeroize_pf% Proofs.pk_from_sk_87_exact
theorem ProofsZ.pk_from_sk_87_consistent : zeroize_stmt% Proofs.pk_from_sk_87_consistent := zeroize_pf% Proofs.pk_from_sk_87_consistent
theorem ProofsZ.verify_44_div_iff : zeroize_stmt% Proofs.verify_44_div_iff := zeroize_pf% Proofs.verify_44_div_iff
theorem ProofsZ.verify_internal_44_div_iff : zeroize_stmt% Proofs.verify_internal_44_div_iff := zeroize_pf% Proofs.verify_internal_44_div_iff
theorem ProofsZ.keygen_44_div_iff : zeroize_stmt% Proofs.keygen_44_div_iff := zeroize_pf% Proofs.keygen_44_div_iff
theorem ProofsZ.sign_internal_44_div_iff : zeroize_stmt% Proofs.sign_internal_44_div_iff := zeroize_pf% Proofs.sign_internal_44_div_iff
theorem ProofsZ.sign_44_div_iff : zeroize_stmt% Proofs.sign_44_div_iff := zeroize_pf% Proofs.sign_44_div_iff
theorem ProofsZ.pk_from_sk_44_div_iff : zeroize_stmt% Proofs.pk_from_sk_44_div_iff := zeroize_pf% Proofs.pk_from_sk_44_div_iff
theorem ProofsZ.verify_65_div_iff : zeroize_stmt% Proofs.verify_65_div_iff := zeroize_pf% Proofs.verify_65_div_iff
theorem ProofsZ.verify_internal_65_div_iff : zeroize_stmt% Proofs.verify_internal_65_div_iff := zeroize_pf% Proofs.verify_internal_65_div_iff
theorem ProofsZ.keygen_65_div_iff : zeroize_stmt% Proofs.keygen_65_div_iff := zeroize_pf% Proofs.keygen_65_div_iff
theorem ProofsZ.sign_internal_65_div_iff : zeroize_stmt% Proofs.sign_internal_65_div_iff := zeroize_pf% Proofs.sign_internal_65_div_iff
theorem ProofsZ.sign_65_div_iff : zeroize_stmt% Proofs.sign_65_div_iff := zeroize_pf% Proofs.sign_65_div_iff
theorem ProofsZ.pk_from_sk_65_div_iff : zeroize_stmt% Proofs.pk_from_sk_65_div_iff := zeroize_pf% Proofs.pk_from_sk_65_div_iff
theorem ProofsZ.verify_87_div_iff : zeroize_stmt% Proofs.verify_87_div_iff := zeroize_pf% Proofs.verify_87_div_iff
theorem ProofsZ.verify_internal_87_div_iff : zeroize_stmt% Proofs.verify_internal_87_div_iff := zeroize_pf% Proofs.verify_internal_87_div_iff
theorem ProofsZ.keygen_87_div_iff : zeroize_stmt% Proofs.keygen_87_div_iff := zeroize_pf% Proofs.keygen_87_div_iff
theorem ProofsZ.sign_internal_87_div_iff : zeroize_stmt% Proofs.sign_internal_87_div_iff := zeroize_pf% Proofs.sign_internal_87_div_iff
theorem ProofsZ.sign_87_div_iff : zeroize_stmt% Proofs.sign_87_div_iff := zeroize_pf% Proofs.sign_87_div_iff
theorem ProofsZ.pk_from_sk_87_div_iff : zeroize_stmt% Proofs.pk_from_sk_87_div_iff := zeroize_pf% Proofs.pk_from_sk_87_div_iff
theorem ProofsZ.verifying_key_44_div_iff : zeroize_stmt% Proofs.verifying_key_44_div_iff := zeroize_pf% Proofs.verifying_key_44_div_iff
theorem ProofsZ.signing_key_44_div_iff : zeroize_stmt% Proofs.signing_key_44_div_iff := zeroize_pf% Proofs.signing_key_44_div_iff
theorem ProofsZ.verify_prepared_44_div_iff : zeroize_stmt% Proofs.verify_prepared_44_div_iff := zeroize_pf% Proofs.verify_prepared_44_div_iff
theorem ProofsZ.verify_internal_prepared_44_div_iff : zeroize_stmt% Proofs.verify_internal_prepared_44_div_iff := zeroize_pf% Proofs.verify_internal_prepared_44_div_iff
theorem ProofsZ.sign_prepared_44_div_iff : zeroize_stmt% Proofs.sign_prepared_44_div_iff := zeroize_pf% Proofs.sign_prepared_44_div_iff
theorem ProofsZ.sign_internal_prepared_44_div_iff : zeroize_stmt% Proofs.sign_internal_prepared_44_div_iff := zeroize_pf% Proofs.sign_internal_prepared_44_div_iff
theorem ProofsZ.verifying_key_65_div_iff : zeroize_stmt% Proofs.verifying_key_65_div_iff := zeroize_pf% Proofs.verifying_key_65_div_iff
theorem ProofsZ.signing_key_65_div_iff : zeroize_stmt% Proofs.signing_key_65_div_iff := zeroize_pf% Proofs.signing_key_65_div_iff
theorem ProofsZ.verify_prepared_65_div_iff : zeroize_stmt% Proofs.verify_prepared_65_div_iff := zeroize_pf% Proofs.verify_prepared_65_div_iff
theorem ProofsZ.verify_internal_prepared_65_div_iff : zeroize_stmt% Proofs.verify_internal_prepared_65_div_iff := zeroize_pf% Proofs.verify_internal_prepared_65_div_iff
theorem ProofsZ.sign_prepared_65_div_iff : zeroize_stmt% Proofs.sign_prepared_65_div_iff := zeroize_pf% Proofs.sign_prepared_65_div_iff
theorem ProofsZ.sign_internal_prepared_65_div_iff : zeroize_stmt% Proofs.sign_internal_prepared_65_div_iff := zeroize_pf% Proofs.sign_internal_prepared_65_div_iff
theorem ProofsZ.verifying_key_87_div_iff : zeroize_stmt% Proofs.verifying_key_87_div_iff := zeroize_pf% Proofs.verifying_key_87_div_iff
theorem ProofsZ.signing_key_87_div_iff : zeroize_stmt% Proofs.signing_key_87_div_iff := zeroize_pf% Proofs.signing_key_87_div_iff
theorem ProofsZ.verify_prepared_87_div_iff : zeroize_stmt% Proofs.verify_prepared_87_div_iff := zeroize_pf% Proofs.verify_prepared_87_div_iff
theorem ProofsZ.verify_internal_prepared_87_div_iff : zeroize_stmt% Proofs.verify_internal_prepared_87_div_iff := zeroize_pf% Proofs.verify_internal_prepared_87_div_iff
theorem ProofsZ.sign_prepared_87_div_iff : zeroize_stmt% Proofs.sign_prepared_87_div_iff := zeroize_pf% Proofs.sign_prepared_87_div_iff
theorem ProofsZ.sign_internal_prepared_87_div_iff : zeroize_stmt% Proofs.sign_internal_prepared_87_div_iff := zeroize_pf% Proofs.sign_internal_prepared_87_div_iff
theorem ProofsZ.Verify.hash_pk_spec : zeroize_stmt% Proofs.Verify.hash_pk_spec := zeroize_pf% Proofs.Verify.hash_pk_spec
theorem ProofsZ.Verify.hash_mu_spec : zeroize_stmt% Proofs.Verify.hash_mu_spec := zeroize_pf% Proofs.Verify.hash_mu_spec
theorem ProofsZ.Verify.prepare_vk_spec : zeroize_stmt% Proofs.Verify.prepare_vk_spec := zeroize_pf% Proofs.Verify.prepare_vk_spec
theorem ProofsZ.Verify.verify_core_spec : zeroize_stmt% Proofs.Verify.verify_core_spec := zeroize_pf% Proofs.Verify.verify_core_spec
theorem ProofsZ.Verify.verify_decoded_spec : zeroize_stmt% Proofs.Verify.verify_decoded_spec := zeroize_pf% Proofs.Verify.verify_decoded_spec
theorem ProofsZ.prepare_vk_partial : zeroize_stmt% Proofs.prepare_vk_partial := zeroize_pf% Proofs.prepare_vk_partial
theorem ProofsZ.verify_decoded_partial : zeroize_stmt% Proofs.verify_decoded_partial := zeroize_pf% Proofs.verify_decoded_partial
theorem ProofsZ.verify_internal_prepared_eq : zeroize_stmt% Proofs.verify_internal_prepared_eq := zeroize_pf% Proofs.verify_internal_prepared_eq
theorem ProofsZ.verifying_key_44_partial : zeroize_stmt% Proofs.verifying_key_44_partial := zeroize_pf% Proofs.verifying_key_44_partial
theorem ProofsZ.verifying_key_44_not_fail : zeroize_stmt% Proofs.verifying_key_44_not_fail := zeroize_pf% Proofs.verifying_key_44_not_fail
theorem ProofsZ.verify_prepared_44_eq : zeroize_stmt% Proofs.verify_prepared_44_eq := zeroize_pf% Proofs.verify_prepared_44_eq
theorem ProofsZ.verify_internal_prepared_44_eq : zeroize_stmt% Proofs.verify_internal_prepared_44_eq := zeroize_pf% Proofs.verify_internal_prepared_44_eq
theorem ProofsZ.verify_prepared_44_exact : zeroize_stmt% Proofs.verify_prepared_44_exact := zeroize_pf% Proofs.verify_prepared_44_exact
theorem ProofsZ.verify_internal_prepared_44_exact : zeroize_stmt% Proofs.verify_internal_prepared_44_exact := zeroize_pf% Proofs.verify_internal_prepared_44_exact
theorem ProofsZ.verifying_key_65_partial : zeroize_stmt% Proofs.verifying_key_65_partial := zeroize_pf% Proofs.verifying_key_65_partial
theorem ProofsZ.verifying_key_65_not_fail : zeroize_stmt% Proofs.verifying_key_65_not_fail := zeroize_pf% Proofs.verifying_key_65_not_fail
theorem ProofsZ.verify_prepared_65_eq : zeroize_stmt% Proofs.verify_prepared_65_eq := zeroize_pf% Proofs.verify_prepared_65_eq
theorem ProofsZ.verify_internal_prepared_65_eq : zeroize_stmt% Proofs.verify_internal_prepared_65_eq := zeroize_pf% Proofs.verify_internal_prepared_65_eq
theorem ProofsZ.verify_prepared_65_exact : zeroize_stmt% Proofs.verify_prepared_65_exact := zeroize_pf% Proofs.verify_prepared_65_exact
theorem ProofsZ.verify_internal_prepared_65_exact : zeroize_stmt% Proofs.verify_internal_prepared_65_exact := zeroize_pf% Proofs.verify_internal_prepared_65_exact
theorem ProofsZ.verifying_key_87_partial : zeroize_stmt% Proofs.verifying_key_87_partial := zeroize_pf% Proofs.verifying_key_87_partial
theorem ProofsZ.verifying_key_87_not_fail : zeroize_stmt% Proofs.verifying_key_87_not_fail := zeroize_pf% Proofs.verifying_key_87_not_fail
theorem ProofsZ.verify_prepared_87_eq : zeroize_stmt% Proofs.verify_prepared_87_eq := zeroize_pf% Proofs.verify_prepared_87_eq
theorem ProofsZ.verify_internal_prepared_87_eq : zeroize_stmt% Proofs.verify_internal_prepared_87_eq := zeroize_pf% Proofs.verify_internal_prepared_87_eq
theorem ProofsZ.verify_prepared_87_exact : zeroize_stmt% Proofs.verify_prepared_87_exact := zeroize_pf% Proofs.verify_prepared_87_exact
theorem ProofsZ.verify_internal_prepared_87_exact : zeroize_stmt% Proofs.verify_internal_prepared_87_exact := zeroize_pf% Proofs.verify_internal_prepared_87_exact
theorem ProofsZ.Sign.prepare_sk_spec : zeroize_stmt% Proofs.Sign.prepare_sk_spec := zeroize_pf% Proofs.Sign.prepare_sk_spec
theorem ProofsZ.Sign.sign_prepared_core : zeroize_stmt% Proofs.Sign.sign_prepared_core := zeroize_pf% Proofs.Sign.sign_prepared_core
theorem ProofsZ.prepare_sk_partial : zeroize_stmt% Proofs.prepare_sk_partial := zeroize_pf% Proofs.prepare_sk_partial
theorem ProofsZ.sign_prepared_partial : zeroize_stmt% Proofs.sign_prepared_partial := zeroize_pf% Proofs.sign_prepared_partial
theorem ProofsZ.sign_internal_prepared_eq : zeroize_stmt% Proofs.sign_internal_prepared_eq := zeroize_pf% Proofs.sign_internal_prepared_eq
theorem ProofsZ.signing_key_44_partial : zeroize_stmt% Proofs.signing_key_44_partial := zeroize_pf% Proofs.signing_key_44_partial
theorem ProofsZ.signing_key_44_not_fail : zeroize_stmt% Proofs.signing_key_44_not_fail := zeroize_pf% Proofs.signing_key_44_not_fail
theorem ProofsZ.sign_prepared_44_eq : zeroize_stmt% Proofs.sign_prepared_44_eq := zeroize_pf% Proofs.sign_prepared_44_eq
theorem ProofsZ.sign_internal_prepared_44_eq : zeroize_stmt% Proofs.sign_internal_prepared_44_eq := zeroize_pf% Proofs.sign_internal_prepared_44_eq
theorem ProofsZ.sign_prepared_44_exact : zeroize_stmt% Proofs.sign_prepared_44_exact := zeroize_pf% Proofs.sign_prepared_44_exact
theorem ProofsZ.sign_internal_prepared_44_exact : zeroize_stmt% Proofs.sign_internal_prepared_44_exact := zeroize_pf% Proofs.sign_internal_prepared_44_exact
theorem ProofsZ.signing_key_65_partial : zeroize_stmt% Proofs.signing_key_65_partial := zeroize_pf% Proofs.signing_key_65_partial
theorem ProofsZ.signing_key_65_not_fail : zeroize_stmt% Proofs.signing_key_65_not_fail := zeroize_pf% Proofs.signing_key_65_not_fail
theorem ProofsZ.sign_prepared_65_eq : zeroize_stmt% Proofs.sign_prepared_65_eq := zeroize_pf% Proofs.sign_prepared_65_eq
theorem ProofsZ.sign_internal_prepared_65_eq : zeroize_stmt% Proofs.sign_internal_prepared_65_eq := zeroize_pf% Proofs.sign_internal_prepared_65_eq
theorem ProofsZ.sign_prepared_65_exact : zeroize_stmt% Proofs.sign_prepared_65_exact := zeroize_pf% Proofs.sign_prepared_65_exact
theorem ProofsZ.sign_internal_prepared_65_exact : zeroize_stmt% Proofs.sign_internal_prepared_65_exact := zeroize_pf% Proofs.sign_internal_prepared_65_exact
theorem ProofsZ.signing_key_87_partial : zeroize_stmt% Proofs.signing_key_87_partial := zeroize_pf% Proofs.signing_key_87_partial
theorem ProofsZ.signing_key_87_not_fail : zeroize_stmt% Proofs.signing_key_87_not_fail := zeroize_pf% Proofs.signing_key_87_not_fail
theorem ProofsZ.sign_prepared_87_eq : zeroize_stmt% Proofs.sign_prepared_87_eq := zeroize_pf% Proofs.sign_prepared_87_eq
theorem ProofsZ.sign_internal_prepared_87_eq : zeroize_stmt% Proofs.sign_internal_prepared_87_eq := zeroize_pf% Proofs.sign_internal_prepared_87_eq
theorem ProofsZ.sign_prepared_87_exact : zeroize_stmt% Proofs.sign_prepared_87_exact := zeroize_pf% Proofs.sign_prepared_87_exact
theorem ProofsZ.sign_internal_prepared_87_exact : zeroize_stmt% Proofs.sign_internal_prepared_87_exact := zeroize_pf% Proofs.sign_internal_prepared_87_exact

zeroize_shared
  Proofs.toZq_inj
  Proofs.ShakeAbs.unique
  Proofs.rej_ntt_poly_satisfiable
  Proofs.rej_ntt_poly_premise_satisfiable
  Proofs.SampleInBall_ternary
  Proofs.SampleInBall_eq
  Proofs.expand_mask_range
  Proofs.power2roundVec_range
  Proofs.rej_bounded_poly_satisfiable
  Proofs.rej_bounded_poly_premise_satisfiable
  Proofs.expand_s_satisfiable
  Proofs.expand_s_premise_satisfiable
  Proofs.RejBoundedPoly_bounded
  Proofs.StdParams.stdGamma2
  Proofs.StdParams.stdSig
  Proofs.StdParams.eta_lt
  Proofs.stdParams_44
  Proofs.stdParams_65
  Proofs.stdParams_87
  Proofs.sample_in_ball_satisfiable
  Proofs.sample_in_ball_premise_satisfiable
  Proofs.LowBits_bounds
  Proofs.LowBitsVec_infNorm_le
  Proofs.pkDecode_t1_range
  Proofs.expand_a_satisfiable
  Proofs.expand_a_premise_satisfiable
  Proofs.expand_s_satisfiable_65
  Proofs.KeyGen.keygen_some
  Proofs.KeyGen.keygen_isSome_iff
  Proofs.Verify.verify_some
  Proofs.Verify.verify_isSome_iff
  Proofs.Verify.verify_of_sigDecode_none
  Proofs.Verify.verify_of_length_ne
  Proofs.k_le_8_44
  Proofs.k_le_8_65
  Proofs.k_le_8_87
  Proofs.StdParams.signBuf
  Proofs.Sign.Sign_internal_bounded_eq
  Proofs.Sign.sign_isSome_iff
  Proofs.Sign.sign_none_cases
  Proofs.Sign.exhausted_spec_none
  Proofs.Sign.exhausted_of_rejects
  Proofs.Sign.pre_isSome_iff
  Proofs.Sign.attemptAt_isSome_iff
  Proofs.Sign.signBuf_44
  Proofs.Sign.signBuf_65
  Proofs.Sign.signBuf_87
  Proofs.API.sign_exhausted_spec_none
  Proofs.Corr.SampleInBall_weight
  Proofs.Corr.SampleInBall_ball
  Proofs.Corr.power2Round_spec
  Proofs.Corr.power2RoundVec_spec
  Proofs.Corr.highBits_add_small
  Proofs.Corr.highBitsVec_add_small
  Proofs.Corr.highBitsVec_sub_add
  Proofs.Corr.useHint_makeHint
  Proofs.Corr.useHintVec_makeHintVec
  Proofs.Corr.useHintVec_makeHintVec_sign
  Proofs.Corr.sign_verify_w1
  Proofs.Corr.BitsToInteger_IntegerToBits
  Proofs.Corr.SimpleBitUnpack_SimpleBitPack
  Proofs.Corr.BitUnpack_BitPack
  Proofs.Corr.HintBitUnpack_HintBitPack
  Proofs.Corr.pkDecode_pkEncode
  Proofs.Corr.skDecode_skEncode
  Proofs.Corr.sigDecode_sigEncode
  Proofs.Corr.sigDecode_sigEncode_modPM
  Proofs.Corr.pkEncode_length
  Proofs.Corr.skEncode_length
  Proofs.Corr.sigEncode_length
  Proofs.Corr.Power2Round_t0_range
  Proofs.Corr.Power2Round_t1_range
  Proofs.Corr.NTTInv_NTT
  Proofs.Corr.NTT_NTTInv
  Proofs.Corr.NTT_add
  Proofs.Corr.NTT_smul
  Proofs.Corr.NTTInv_add
  Proofs.Corr.NTTInv_smul
  Proofs.Corr.NTTInv_MultiplyNTT
  Proofs.Corr.cs_norm_bound
  Proofs.Corr.cs_norm_bound_params
  Proofs.correct_internal
  Proofs.correct_external
  Proofs.skWellFormed_eq_true_iff
  Proofs.SkWF_iff_blocks
  Proofs.okAt_iff
  Proofs.eta_bit_nat
  Proofs.skWellFormed_keygen
  Proofs.skWellFormed_zero_44
  Proofs.skWellFormed_bad_44
  Proofs.loop.dspec_rel
  Proofs.loop.dspec_inv
  Proofs.loop.dspec_ghost
  Proofs.foldlM_fuel_mono
  Proofs.SampleA.RejNTTPoly_mono
  Proofs.SampleA.ExpandA_mono
  Proofs.SampleInBall_of_runTo
  Proofs.verify_of_samplers
  Proofs.PartialSampleS.RejBoundedPoly_mono
  Proofs.PartialSampleS.ExpandS_of_samplers
  Proofs.PartialSampleS.ExpandS_mono
  Proofs.keygen_of_samplers
  Proofs.PartialSign.sampleInBall_fuel_mono
  Proofs.PartialSign.loopRes_fuel_mono
  Proofs.skConsistent_keygen
  Proofs.skConsistent_sound
  Proofs.skConsistent_bad_44
  Proofs.rustM_div_iff

zeroize_excluded Proofs.compute_t_spec
  "keygen::compute_t (by value, from the NTT of s1) is not in the zeroize build: KeyGen and pk_from_sk call compute_t_into (from s1), which ZEq.keygen.compute_t_into proves equal to ntt_vec followed by compute_t. Its counterpart is ProofsZ.compute_t_into_spec (lean/ProofsZ/ComputeT); the theorems about its callers (keygen_internal_spec, pk_check_spec, ...) are transferred"
