| root | worst case (bytes) | without panic paths (bytes) | own frame | chain (frame sizes, outermost first) |
|---|---|---|---|---|
| keygen_44 | 64224 | 64224 | 3920 | api::keygen_44 3912 > keygen::keygen_internal::<..> 47848 > keygen::compute_t::<..> 10312 > ntt::matrix_vector_ntt_into::<..> 2120 |
| keygen_65 | 98064 | 98064 | 6032 | api::keygen_65 6024 > keygen::keygen_internal::<..> 75480 > keygen::compute_t::<..> 14408 > ntt::matrix_vector_ntt_into::<..> 2120 |
| keygen_87 | 142560 | 142560 | 7536 | api::keygen_87 7528 > keygen::keygen_internal::<..> 114472 > keygen::vec_power2round::<..> 20536 |
| pk_from_sk_44 | 61504 | 61504 | 1360 | api::pk_from_sk_44 1352 > keygen::pk_from_sk::<..> 47688 > keygen::compute_t::<..> 10312 > ntt::matrix_vector_ntt_into::<..> 2120 |
| pk_from_sk_65 | 94000 | 94000 | 2000 | api::pk_from_sk_65 1992 > keygen::pk_from_sk::<..> 75448 > keygen::compute_t::<..> 14408 > ntt::matrix_vector_ntt_into::<..> 2120 |
| pk_from_sk_87 | 142592 | 142592 | 2640 | api::pk_from_sk_87 2632 > keygen::pk_from_sk::<..> 119400 > keygen::vec_power2round::<..> 20536 |
| sign_44 | 99336 | 99336 | 3008 | api::sign_44 3000 > sign::sign_internal::<..> 42312 > sign::sign_prepared_internal::<..> 51784 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_65 | 140168 | 140168 | 3904 | api::sign_65 3896 > sign::sign_internal::<..> 66888 > sign::sign_prepared_internal::<..> 67144 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_87 | 209112 | 209112 | 5216 | api::sign_87 5208 > sign::sign_internal::<..> 105800 > sign::sign_prepared_internal::<..> 95864 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_internal_44 | 98808 | 98808 | 2480 | api::sign_internal_44 2472 > sign::sign_internal::<..> 42312 > sign::sign_prepared_internal::<..> 51784 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_internal_65 | 139640 | 139640 | 3376 | api::sign_internal_65 3368 > sign::sign_internal::<..> 66888 > sign::sign_prepared_internal::<..> 67144 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_internal_87 | 208584 | 208584 | 4688 | api::sign_internal_87 4680 > sign::sign_internal::<..> 105800 > sign::sign_prepared_internal::<..> 95864 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_internal_prepared_44 | 56488 | 56488 | 2480 | api::sign_internal_prepared_44 2472 > sign::sign_prepared_internal::<..> 51784 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_internal_prepared_65 | 72744 | 72744 | 3376 | api::sign_internal_prepared_65 3368 > sign::sign_prepared_internal::<..> 67144 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_internal_prepared_87 | 102776 | 102776 | 4688 | api::sign_internal_prepared_87 4680 > sign::sign_prepared_internal::<..> 95864 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_prepared_44 | 57016 | 57016 | 3008 | api::sign_prepared_44 3000 > sign::sign_prepared_internal::<..> 51784 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_prepared_65 | 73272 | 73272 | 3904 | api::sign_prepared_65 3896 > sign::sign_prepared_internal::<..> 67144 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| sign_prepared_87 | 103304 | 103304 | 5216 | api::sign_prepared_87 5208 > sign::sign_prepared_internal::<..> 95864 > sampling::expand_mask::<..> 2008 > <..> 40 > keccak::keccak_f1600 144 |
| signing_key_44 | 59192 | 59192 | 28800 | api::signing_key_44 28792 > sign::prepare_sk_into::<..> 28856 > sampling::expand_a::<..> 1368 > keccak::keccak_f1600 144 |
| signing_key_65 | 98104 | 98104 | 48256 | api::signing_key_65 48248 > sign::prepare_sk_into::<..> 48312 > sampling::expand_a::<..> 1368 > keccak::keccak_f1600 144 |
| signing_key_87 | 163640 | 163640 | 81024 | api::signing_key_87 81016 > sign::prepare_sk_into::<..> 81080 > sampling::expand_a::<..> 1368 > keccak::keccak_f1600 144 |
| sk_is_well_formed_44 | 2200 | 2200 | 8 | api::sk_is_well_formed_44 0 > encode::sk_is_well_formed::<..> 2184 |
| sk_is_well_formed_65 | 2200 | 2200 | 8 | api::sk_is_well_formed_65 0 > encode::sk_is_well_formed::<..> 2184 |
| sk_is_well_formed_87 | 2200 | 2200 | 8 | api::sk_is_well_formed_87 0 > encode::sk_is_well_formed::<..> 2184 |
| verify_44 | 64112 | 64112 | 53568 | api::verify_44 53560 > encode::sig_decode::<..> 9448 > encode::unpack_signed 1080 |
| verify_65 | 89696 | 89696 | 76608 | api::verify_65 76600 > encode::sig_decode::<..> 11992 > encode::unpack_signed 1080 |
| verify_87 | 131728 | 131728 | 114016 | api::verify_87 114008 > encode::sig_decode::<..> 16616 > encode::unpack_signed 1080 |
| verify_internal_44 | 63824 | 63824 | 53280 | api::verify_internal_44 53272 > encode::sig_decode::<..> 9448 > encode::unpack_signed 1080 |
| verify_internal_65 | 89408 | 89408 | 76320 | api::verify_internal_65 76312 > encode::sig_decode::<..> 11992 > encode::unpack_signed 1080 |
| verify_internal_87 | 131408 | 131408 | 113696 | api::verify_internal_87 113688 > encode::sig_decode::<..> 16616 > encode::unpack_signed 1080 |
| verify_internal_prepared_44 | 30736 | 30736 | 20192 | api::verify_internal_prepared_44 20184 > encode::sig_decode::<..> 9448 > encode::unpack_signed 1080 |
| verify_internal_prepared_65 | 37888 | 37888 | 24800 | api::verify_internal_prepared_65 24792 > encode::sig_decode::<..> 11992 > encode::unpack_signed 1080 |
| verify_internal_prepared_87 | 49168 | 49168 | 31456 | api::verify_internal_prepared_87 31448 > encode::sig_decode::<..> 16616 > encode::unpack_signed 1080 |
| verify_prepared_44 | 31024 | 31024 | 20480 | api::verify_prepared_44 20472 > encode::sig_decode::<..> 9448 > encode::unpack_signed 1080 |
| verify_prepared_65 | 38176 | 38176 | 25088 | api::verify_prepared_65 25080 > encode::sig_decode::<..> 11992 > encode::unpack_signed 1080 |
| verify_prepared_87 | 49456 | 49456 | 31744 | api::verify_prepared_87 31736 > encode::sig_decode::<..> 16616 > encode::unpack_signed 1080 |
| verifying_key_44 | 49600 | 49600 | 44384 | api::verifying_key_44 44376 > encode::pk_decode::<..> 5208 |
| verifying_key_65 | 74176 | 74176 | 66912 | api::verifying_key_65 66904 > encode::pk_decode::<..> 7256 |
| verifying_key_87 | 110912 | 110912 | 101600 | api::verifying_key_87 101592 > encode::pk_decode::<..> 9304 |

Frames of at least 1024 bytes among functions reachable from the api roots:

| function | frame (bytes) |
|---|---|
| ml_dsa_lean::keygen::pk_from_sk::<8, 7> | 119400 |
| ml_dsa_lean::keygen::keygen_internal::<8, 7> | 114472 |
| ml_dsa_lean::api::verify_87 | 114008 |
| ml_dsa_lean::api::verify_internal_87 | 113688 |
| ml_dsa_lean::sign::sign_internal::<8, 7> | 105800 |
| ml_dsa_lean::api::verifying_key_87 | 101592 |
| ml_dsa_lean::sign::sign_prepared_internal::<8, 7> | 95864 |
| ml_dsa_lean::sign::prepare_sk_into::<8, 7> | 81080 |
| ml_dsa_lean::api::signing_key_87 | 81016 |
| ml_dsa_lean::api::verify_65 | 76600 |
| ml_dsa_lean::api::verify_internal_65 | 76312 |
| ml_dsa_lean::keygen::keygen_internal::<6, 5> | 75480 |
| ml_dsa_lean::keygen::pk_from_sk::<6, 5> | 75448 |
| ml_dsa_lean::sign::sign_prepared_internal::<6, 5> | 67144 |
| ml_dsa_lean::api::verifying_key_65 | 66904 |
| ml_dsa_lean::sign::sign_internal::<6, 5> | 66888 |
| ml_dsa_lean::api::verify_44 | 53560 |
| ml_dsa_lean::api::verify_internal_44 | 53272 |
| ml_dsa_lean::sign::sign_prepared_internal::<4, 4> | 51784 |
| ml_dsa_lean::sign::prepare_sk_into::<6, 5> | 48312 |
| ml_dsa_lean::api::signing_key_65 | 48248 |
| ml_dsa_lean::keygen::keygen_internal::<4, 4> | 47848 |
| ml_dsa_lean::keygen::pk_from_sk::<4, 4> | 47688 |
| ml_dsa_lean::api::verifying_key_44 | 44376 |
| ml_dsa_lean::sign::sign_internal::<4, 4> | 42312 |
| ml_dsa_lean::api::verify_prepared_87 | 31736 |
| ml_dsa_lean::api::verify_internal_prepared_87 | 31448 |
| ml_dsa_lean::sign::prepare_sk_into::<4, 4> | 28856 |
| ml_dsa_lean::api::signing_key_44 | 28792 |
| ml_dsa_lean::api::verify_prepared_65 | 25080 |
| ml_dsa_lean::api::verify_internal_prepared_65 | 24792 |
| ml_dsa_lean::keygen::vec_power2round::<8> | 20536 |
| ml_dsa_lean::api::verify_prepared_44 | 20472 |
| ml_dsa_lean::api::verify_internal_prepared_44 | 20184 |
| ml_dsa_lean::encode::sig_decode::<8, 7> | 16616 |
| ml_dsa_lean::sampling::expand_s::<8, 7> | 16504 |
| ml_dsa_lean::keygen::compute_t::<6, 5> | 14408 |
| ml_dsa_lean::sampling::expand_s::<6, 5> | 12408 |
| ml_dsa_lean::encode::sig_decode::<6, 5> | 11992 |
| ml_dsa_lean::keygen::compute_t::<8, 7> | 11368 |
| ml_dsa_lean::keygen::compute_t::<4, 4> | 10312 |
| ml_dsa_lean::encode::sig_decode::<4, 4> | 9448 |
| ml_dsa_lean::sampling::expand_s::<4, 4> | 9336 |
| ml_dsa_lean::encode::pk_decode::<8> | 9304 |
| ml_dsa_lean::api::keygen_87 | 7528 |
| ml_dsa_lean::encode::pk_decode::<6> | 7256 |
| ml_dsa_lean::api::keygen_65 | 6024 |
| ml_dsa_lean::encode::pk_decode::<4> | 5208 |
| ml_dsa_lean::api::sign_87 | 5208 |
| ml_dsa_lean::api::sign_prepared_87 | 5208 |
| ml_dsa_lean::api::sign_internal_prepared_87 | 4680 |
| ml_dsa_lean::api::sign_internal_87 | 4680 |
| ml_dsa_lean::api::keygen_44 | 3912 |
| ml_dsa_lean::api::sign_65 | 3896 |
| ml_dsa_lean::api::sign_prepared_65 | 3896 |
| ml_dsa_lean::api::sign_internal_prepared_65 | 3368 |
| ml_dsa_lean::api::sign_internal_65 | 3368 |
| ml_dsa_lean::api::sign_44 | 3000 |
| ml_dsa_lean::api::sign_prepared_44 | 3000 |
| ml_dsa_lean::api::pk_from_sk_87 | 2632 |
| ml_dsa_lean::api::sign_internal_prepared_44 | 2472 |
| ml_dsa_lean::api::sign_internal_44 | 2472 |
| ml_dsa_lean::encode::sk_is_well_formed::<8, 7> | 2184 |
| ml_dsa_lean::encode::sk_is_well_formed::<6, 5> | 2184 |
| ml_dsa_lean::encode::sk_is_well_formed::<4, 4> | 2184 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<6, 5> | 2120 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<4, 4> | 2120 |
| ml_dsa_lean::sampling::expand_mask::<7> | 2008 |
| ml_dsa_lean::sampling::expand_mask::<5> | 2008 |
| ml_dsa_lean::sampling::expand_mask::<4> | 2008 |
| ml_dsa_lean::api::pk_from_sk_65 | 1992 |
| ml_dsa_lean::sampling::expand_a::<8, 7> | 1368 |
| ml_dsa_lean::sampling::expand_a::<6, 5> | 1368 |
| ml_dsa_lean::sampling::expand_a::<4, 4> | 1368 |
| ml_dsa_lean::api::pk_from_sk_44 | 1352 |
| ml_dsa_lean::encode::sk_decode_into::<8, 7> | 1144 |
| ml_dsa_lean::encode::sig_encode::<6, 5> | 1144 |
| ml_dsa_lean::encode::sig_encode::<4, 4> | 1144 |
| ml_dsa_lean::encode::sk_encode::<8, 7> | 1128 |
| ml_dsa_lean::encode::sk_decode_into::<6, 5> | 1128 |
| ml_dsa_lean::encode::sk_decode_into::<4, 4> | 1128 |
| ml_dsa_lean::encode::sig_encode::<8, 7> | 1128 |
| ml_dsa_lean::encode::sk_encode::<6, 5> | 1112 |
| ml_dsa_lean::encode::sk_encode::<4, 4> | 1112 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<8> | 1096 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<7> | 1096 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<6> | 1096 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<5> | 1096 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<4> | 1096 |
| ml_dsa_lean::encode::unpack_signed | 1080 |

Reachable functions with no recorded frame size (counted as 0 plus call overhead): 0
Reachable functions containing indirect calls: 57
  ml_dsa_lean::api::keygen_44
  ml_dsa_lean::api::keygen_65
  ml_dsa_lean::api::keygen_87
  ml_dsa_lean::api::verify_44
  ml_dsa_lean::api::verify_65
  ... (52 more)
Reachable functions that call themselves directly: 0
Call-graph cycles found: 0
Functions reachable from the api roots: 113
