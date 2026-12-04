| root | worst case (bytes) | without panic paths (bytes) | own frame | chain (frame sizes, outermost first) |
|---|---|---|---|---|
| keygen_44 | 63952 | 63952 | 3904 | api::keygen_44 3904 > keygen::keygen_internal::<..> 47600 > keygen::compute_t::<..> 10288 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| keygen_65 | 98032 | 98032 | 6016 | api::keygen_65 6016 > keygen::keygen_internal::<..> 75472 > keygen::compute_t::<..> 14384 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| keygen_87 | 144496 | 144496 | 7520 | api::keygen_87 7520 > keygen::keygen_internal::<..> 114288 > keygen::vec_power2round::<..> 20576 > rounding::poly_power2round 2096 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| pk_from_sk_44 | 67232 | 67232 | 1328 | api::pk_from_sk_44 1328 > keygen::pk_from_sk::<..> 53456 > keygen::compute_t::<..> 10288 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| pk_from_sk_65 | 101680 | 101680 | 1968 | api::pk_from_sk_65 1968 > keygen::pk_from_sk::<..> 83168 > keygen::compute_t::<..> 14384 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| pk_from_sk_87 | 140256 | 140256 | 2624 | api::pk_from_sk_87 2624 > keygen::pk_from_sk::<..> 114944 > keygen::vec_power2round::<..> 20576 > rounding::poly_power2round 2096 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| sign_44 | 96352 | 96352 | 2992 | api::sign_44 2992 > sign::sign_internal::<..> 42304 > sign::sign_prepared_internal::<..> 48736 > sampling::expand_mask::<..> 1952 > <..> 48 > keccak::keccak_f1600 320 |
| sign_65 | 140336 | 140336 | 3888 | api::sign_65 3888 > sign::sign_internal::<..> 66896 > sign::sign_prepared_internal::<..> 67216 > sampling::expand_mask::<..> 1968 > <..> 48 > keccak::keccak_f1600 320 |
| sign_87 | 202112 | 202112 | 5200 | api::sign_87 5200 > sign::sign_internal::<..> 105808 > sign::sign_prepared_internal::<..> 88768 > sampling::expand_mask::<..> 1968 > <..> 48 > keccak::keccak_f1600 320 |
| sign_internal_44 | 95824 | 95824 | 2464 | api::sign_internal_44 2464 > sign::sign_internal::<..> 42304 > sign::sign_prepared_internal::<..> 48736 > sampling::expand_mask::<..> 1952 > <..> 48 > keccak::keccak_f1600 320 |
| sign_internal_65 | 139808 | 139808 | 3360 | api::sign_internal_65 3360 > sign::sign_internal::<..> 66896 > sign::sign_prepared_internal::<..> 67216 > sampling::expand_mask::<..> 1968 > <..> 48 > keccak::keccak_f1600 320 |
| sign_internal_87 | 201600 | 201600 | 4688 | api::sign_internal_87 4688 > sign::sign_internal::<..> 105808 > sign::sign_prepared_internal::<..> 88768 > sampling::expand_mask::<..> 1968 > <..> 48 > keccak::keccak_f1600 320 |
| sign_internal_prepared_44 | 53520 | 53520 | 2464 | api::sign_internal_prepared_44 2464 > sign::sign_prepared_internal::<..> 48736 > sampling::expand_mask::<..> 1952 > <..> 48 > keccak::keccak_f1600 320 |
| sign_internal_prepared_65 | 72912 | 72912 | 3360 | api::sign_internal_prepared_65 3360 > sign::sign_prepared_internal::<..> 67216 > sampling::expand_mask::<..> 1968 > <..> 48 > keccak::keccak_f1600 320 |
| sign_internal_prepared_87 | 95776 | 95776 | 4672 | api::sign_internal_prepared_87 4672 > sign::sign_prepared_internal::<..> 88768 > sampling::expand_mask::<..> 1968 > <..> 48 > keccak::keccak_f1600 320 |
| sign_prepared_44 | 54032 | 54032 | 2976 | api::sign_prepared_44 2976 > sign::sign_prepared_internal::<..> 48736 > sampling::expand_mask::<..> 1952 > <..> 48 > keccak::keccak_f1600 320 |
| sign_prepared_65 | 73424 | 73424 | 3872 | api::sign_prepared_65 3872 > sign::sign_prepared_internal::<..> 67216 > sampling::expand_mask::<..> 1968 > <..> 48 > keccak::keccak_f1600 320 |
| sign_prepared_87 | 96288 | 96288 | 5184 | api::sign_prepared_87 5184 > sign::sign_prepared_internal::<..> 88768 > sampling::expand_mask::<..> 1968 > <..> 48 > keccak::keccak_f1600 320 |
| signing_key_44 | 52624 | 52576 | 28800 | api::signing_key_44 28800 > sign::prepare_sk_into::<..> 13504 > sampling::expand_a_hat_into::<..> 10256 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| signing_key_65 | 77232 | 77184 | 48256 | api::signing_key_65 48256 > sign::prepare_sk_into::<..> 18624 > sampling::expand_a_hat_into::<..> 10288 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| signing_key_87 | 116144 | 116096 | 81024 | api::signing_key_87 81024 > sign::prepare_sk_into::<..> 24768 > sampling::expand_a_hat_into::<..> 10288 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| sk_is_well_formed_44 | 2224 | 2160 | 0 | api::sk_is_well_formed_44 0 > encode::sk_is_well_formed::<..> 64 > encode::eta_block_bad 2096 > memset 0 |
| sk_is_well_formed_65 | 2240 | 2176 | 0 | api::sk_is_well_formed_65 0 > encode::sk_is_well_formed::<..> 80 > encode::eta_block_bad 2096 > memset 0 |
| sk_is_well_formed_87 | 2256 | 2192 | 0 | api::sk_is_well_formed_87 0 > encode::sk_is_well_formed::<..> 96 > encode::eta_block_bad 2096 > memset 0 |
| verify_44 | 62800 | 62736 | 52256 | api::verify_44 52256 > encode::sig_decode::<..> 9408 > encode::unpack_signed 1072 > memset 0 |
| verify_65 | 89424 | 89360 | 76320 | api::verify_65 76320 > encode::sig_decode::<..> 11968 > encode::unpack_signed 1072 > memset 0 |
| verify_87 | 131408 | 131344 | 113696 | api::verify_87 113696 > encode::sig_decode::<..> 16576 > encode::unpack_signed 1072 > memset 0 |
| verify_internal_44 | 62544 | 62480 | 52000 | api::verify_internal_44 52000 > encode::sig_decode::<..> 9408 > encode::unpack_signed 1072 > memset 0 |
| verify_internal_65 | 89168 | 89104 | 76064 | api::verify_internal_65 76064 > encode::sig_decode::<..> 11968 > encode::unpack_signed 1072 > memset 0 |
| verify_internal_87 | 131184 | 131120 | 113472 | api::verify_internal_87 113472 > encode::sig_decode::<..> 16576 > encode::unpack_signed 1072 > memset 0 |
| verify_internal_prepared_44 | 30896 | 30832 | 20352 | api::verify_internal_prepared_44 20352 > encode::sig_decode::<..> 9408 > encode::unpack_signed 1072 > memset 0 |
| verify_internal_prepared_65 | 38096 | 38032 | 24992 | api::verify_internal_prepared_65 24992 > encode::sig_decode::<..> 11968 > encode::unpack_signed 1072 > memset 0 |
| verify_internal_prepared_87 | 49360 | 49296 | 31648 | api::verify_internal_prepared_87 31648 > encode::sig_decode::<..> 16576 > encode::unpack_signed 1072 > memset 0 |
| verify_prepared_44 | 31152 | 31088 | 20608 | api::verify_prepared_44 20608 > encode::sig_decode::<..> 9408 > encode::unpack_signed 1072 > memset 0 |
| verify_prepared_65 | 38352 | 38288 | 25248 | api::verify_prepared_65 25248 > encode::sig_decode::<..> 11968 > encode::unpack_signed 1072 > memset 0 |
| verify_prepared_87 | 49616 | 49552 | 31904 | api::verify_prepared_87 31904 > encode::sig_decode::<..> 16576 > encode::unpack_signed 1072 > memset 0 |
| verifying_key_44 | 49488 | 49440 | 44128 | api::verifying_key_44 44128 > encode::pk_decode::<..> 5296 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verifying_key_65 | 74064 | 74016 | 66656 | api::verifying_key_65 66656 > encode::pk_decode::<..> 7344 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verifying_key_87 | 110960 | 110912 | 101504 | api::verifying_key_87 101504 > encode::pk_decode::<..> 9392 > memcpy 0 > compiler_builtins::mem::memcpy 16 |

Frames of at least 1024 bytes among functions reachable from the api roots:

| function | frame (bytes) |
|---|---|
| ml_dsa_lean::keygen::pk_from_sk::<8, 7> | 114944 |
| ml_dsa_lean::keygen::keygen_internal::<8, 7> | 114288 |
| ml_dsa_lean::api::verify_87 | 113696 |
| ml_dsa_lean::api::verify_internal_87 | 113472 |
| ml_dsa_lean::sign::sign_internal::<8, 7> | 105808 |
| ml_dsa_lean::api::verifying_key_87 | 101504 |
| ml_dsa_lean::sign::sign_prepared_internal::<8, 7> | 88768 |
| ml_dsa_lean::keygen::pk_from_sk::<6, 5> | 83168 |
| ml_dsa_lean::api::signing_key_87 | 81024 |
| ml_dsa_lean::api::verify_65 | 76320 |
| ml_dsa_lean::api::verify_internal_65 | 76064 |
| ml_dsa_lean::keygen::keygen_internal::<6, 5> | 75472 |
| ml_dsa_lean::sign::sign_prepared_internal::<6, 5> | 67216 |
| ml_dsa_lean::sign::sign_internal::<6, 5> | 66896 |
| ml_dsa_lean::api::verifying_key_65 | 66656 |
| ml_dsa_lean::keygen::pk_from_sk::<4, 4> | 53456 |
| ml_dsa_lean::api::verify_44 | 52256 |
| ml_dsa_lean::api::verify_internal_44 | 52000 |
| ml_dsa_lean::sign::sign_prepared_internal::<4, 4> | 48736 |
| ml_dsa_lean::api::signing_key_65 | 48256 |
| ml_dsa_lean::keygen::keygen_internal::<4, 4> | 47600 |
| ml_dsa_lean::api::verifying_key_44 | 44128 |
| ml_dsa_lean::sign::sign_internal::<4, 4> | 42304 |
| ml_dsa_lean::api::verify_prepared_87 | 31904 |
| ml_dsa_lean::api::verify_internal_prepared_87 | 31648 |
| ml_dsa_lean::api::signing_key_44 | 28800 |
| ml_dsa_lean::api::verify_prepared_65 | 25248 |
| ml_dsa_lean::api::verify_internal_prepared_65 | 24992 |
| ml_dsa_lean::sign::prepare_sk_into::<8, 7> | 24768 |
| ml_dsa_lean::api::verify_prepared_44 | 20608 |
| ml_dsa_lean::keygen::vec_power2round::<8> | 20576 |
| ml_dsa_lean::api::verify_internal_prepared_44 | 20352 |
| ml_dsa_lean::sign::prepare_sk_into::<6, 5> | 18624 |
| ml_dsa_lean::keygen::compute_t::<8, 7> | 18480 |
| ml_dsa_lean::encode::sig_decode::<8, 7> | 16576 |
| ml_dsa_lean::sampling::expand_s::<8, 7> | 16544 |
| ml_dsa_lean::keygen::compute_t::<6, 5> | 14384 |
| ml_dsa_lean::sign::prepare_sk_into::<4, 4> | 13504 |
| ml_dsa_lean::sampling::expand_s::<6, 5> | 12416 |
| ml_dsa_lean::encode::sig_decode::<6, 5> | 11968 |
| ml_dsa_lean::keygen::compute_t::<4, 4> | 10288 |
| ml_dsa_lean::sampling::expand_a_hat_into::<8, 7> | 10288 |
| ml_dsa_lean::sampling::expand_a_hat_into::<6, 5> | 10288 |
| ml_dsa_lean::sampling::expand_a_hat_into::<4, 4> | 10256 |
| ml_dsa_lean::encode::sig_decode::<4, 4> | 9408 |
| ml_dsa_lean::encode::pk_decode::<8> | 9392 |
| ml_dsa_lean::sampling::expand_s::<4, 4> | 9344 |
| ml_dsa_lean::api::keygen_87 | 7520 |
| ml_dsa_lean::encode::pk_decode::<6> | 7344 |
| ml_dsa_lean::api::keygen_65 | 6016 |
| ml_dsa_lean::encode::pk_decode::<4> | 5296 |
| ml_dsa_lean::api::sign_87 | 5200 |
| ml_dsa_lean::api::sign_prepared_87 | 5184 |
| ml_dsa_lean::api::sign_internal_87 | 4688 |
| ml_dsa_lean::api::sign_internal_prepared_87 | 4672 |
| ml_dsa_lean::api::keygen_44 | 3904 |
| ml_dsa_lean::api::sign_65 | 3888 |
| ml_dsa_lean::api::sign_prepared_65 | 3872 |
| ml_dsa_lean::api::sign_internal_prepared_65 | 3360 |
| ml_dsa_lean::api::sign_internal_65 | 3360 |
| ml_dsa_lean::api::sign_44 | 2992 |
| ml_dsa_lean::api::sign_prepared_44 | 2976 |
| ml_dsa_lean::api::pk_from_sk_87 | 2624 |
| ml_dsa_lean::api::sign_internal_prepared_44 | 2464 |
| ml_dsa_lean::api::sign_internal_44 | 2464 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<8, 7> | 2160 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<6, 5> | 2144 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<4, 4> | 2144 |
| ml_dsa_lean::encode::eta_block_bad | 2096 |
| ml_dsa_lean::rounding::poly_power2round | 2096 |
| ml_dsa_lean::sampling::expand_mask::<7> | 1968 |
| ml_dsa_lean::sampling::expand_mask::<5> | 1968 |
| ml_dsa_lean::api::pk_from_sk_65 | 1968 |
| ml_dsa_lean::sampling::expand_mask::<4> | 1952 |
| ml_dsa_lean::api::pk_from_sk_44 | 1328 |
| ml_dsa_lean::encode::sk_encode::<8, 7> | 1120 |
| ml_dsa_lean::encode::sk_encode::<6, 5> | 1120 |
| ml_dsa_lean::encode::sk_decode_into::<8, 7> | 1120 |
| ml_dsa_lean::encode::sk_decode_into::<6, 5> | 1120 |
| ml_dsa_lean::encode::sk_decode_into::<4, 4> | 1120 |
| ml_dsa_lean::encode::sig_encode::<8, 7> | 1120 |
| ml_dsa_lean::encode::sk_encode::<4, 4> | 1104 |
| ml_dsa_lean::encode::sig_encode::<6, 5> | 1104 |
| ml_dsa_lean::encode::sig_encode::<4, 4> | 1104 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<8> | 1088 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<7> | 1088 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<6> | 1088 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<5> | 1088 |
| ml_dsa_lean::encode::unpack_signed | 1072 |
| ml_dsa_lean::verify::scale_vec_by_2d::<8> | 1072 |
| ml_dsa_lean::verify::scale_vec_by_2d::<6> | 1072 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<4> | 1072 |

Reachable functions with no recorded frame size (counted as 0 plus call overhead): 0
Reachable functions containing indirect calls: 0
Reachable functions that call themselves directly: 0
Call-graph cycles found: 0
Functions reachable from the api roots: 123
