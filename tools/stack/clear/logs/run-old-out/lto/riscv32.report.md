| root | worst case (bytes) | without panic paths (bytes) | own frame | chain (frame sizes, outermost first) |
|---|---|---|---|---|
| verify_44 | 61632 | 61632 | 52224 | api::verify_44 52224 > encode::sig_decode::<..> 9392 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verify_65 | 88288 | 88288 | 76320 | api::verify_65 76320 > encode::sig_decode::<..> 11952 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verify_87 | 130224 | 130224 | 113696 | api::verify_87 113696 > encode::sig_decode::<..> 16512 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verify_internal_44 | 61376 | 61376 | 51968 | api::verify_internal_44 51968 > encode::sig_decode::<..> 9392 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verify_internal_65 | 88032 | 88032 | 76064 | api::verify_internal_65 76064 > encode::sig_decode::<..> 11952 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verify_internal_87 | 129968 | 129968 | 113440 | api::verify_internal_87 113440 > encode::sig_decode::<..> 16512 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verifying_key_44 | 49296 | 49296 | 44128 | api::verifying_key_44 44128 > encode::pk_decode::<..> 5152 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verifying_key_65 | 73872 | 73872 | 66656 | api::verifying_key_65 66656 > encode::pk_decode::<..> 7200 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| verifying_key_87 | 102560 | 102560 | 101472 | api::verifying_key_87 101472 > verify::scale_vec_by_2d::<..> 1072 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:keygen_44 | 63088 | 63088 | 50704 | stk_keygen_44 50704 > keygen::vec_power2round::<..> 12368 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:keygen_65 | 96144 | 96144 | 79664 | stk_keygen_65 79664 > keygen::vec_power2round::<..> 16464 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:keygen_87 | 141488 | 141488 | 120912 | stk_keygen_87 120912 > keygen::vec_power2round::<..> 20560 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:pk_from_sk_44 | 59968 | 59968 | 47584 | stk_pk_from_sk_44 47584 > keygen::vec_power2round::<..> 12368 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:pk_from_sk_65 | 91328 | 91328 | 74848 | stk_pk_from_sk_65 74848 > keygen::vec_power2round::<..> 16464 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:pk_from_sk_87 | 137024 | 137024 | 116448 | stk_pk_from_sk_87 116448 > keygen::vec_power2round::<..> 20560 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:sign_44 | 86800 | 86800 | 31744 | stk_sign_44 31744 > sign::sign_prepared_internal::<..> 52896 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:sign_65 | 126640 | 126640 | 52096 | stk_sign_65 52096 > sign::sign_prepared_internal::<..> 72384 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:sign_87 | 190048 | 190048 | 86176 | stk_sign_87 86176 > sign::sign_prepared_internal::<..> 103232 > sampling::sample_in_ball 272 > <..> 48 > keccak::keccak_f1600 320 |
| wrapper:sign_internal_44 | 86288 | 86288 | 31232 | stk_sign_internal_44 31232 > sign::sign_prepared_internal::<..> 52896 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:sign_internal_65 | 126128 | 126128 | 51584 | stk_sign_internal_65 51584 > sign::sign_prepared_internal::<..> 72384 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:sign_internal_87 | 189536 | 189536 | 85664 | stk_sign_internal_87 85664 > sign::sign_prepared_internal::<..> 103232 > sampling::sample_in_ball 272 > <..> 48 > keccak::keccak_f1600 320 |
| wrapper:sign_internal_prepared_44 | 59936 | 59936 | 4880 | stk_sign_internal_prepared_44 4880 > sign::sign_prepared_internal::<..> 52896 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:sign_internal_prepared_65 | 81200 | 81200 | 6656 | stk_sign_internal_prepared_65 6656 > sign::sign_prepared_internal::<..> 72384 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:sign_internal_prepared_87 | 113168 | 113168 | 9296 | stk_sign_internal_prepared_87 9296 > sign::sign_prepared_internal::<..> 103232 > sampling::sample_in_ball 272 > <..> 48 > keccak::keccak_f1600 320 |
| wrapper:sign_prepared_44 | 60464 | 60464 | 5408 | stk_sign_prepared_44 5408 > sign::sign_prepared_internal::<..> 52896 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:sign_prepared_65 | 81728 | 81728 | 7184 | stk_sign_prepared_65 7184 > sign::sign_prepared_internal::<..> 72384 > ntt::matrix_vector_ntt_into::<..> 2144 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:sign_prepared_87 | 113696 | 113696 | 9824 | stk_sign_prepared_87 9824 > sign::sign_prepared_internal::<..> 103232 > sampling::sample_in_ball 272 > <..> 48 > keccak::keccak_f1600 320 |
| wrapper:signing_key_44 | 59328 | 59328 | 28784 | stk_signing_key_44 28784 > sign::prepare_sk_into::<..> 28864 > sampling::expand_a::<..> 1360 > keccak::keccak_f1600 320 |
| wrapper:signing_key_65 | 98256 | 98256 | 48240 | stk_signing_key_65 48240 > sign::prepare_sk_into::<..> 48336 > sampling::expand_a::<..> 1360 > keccak::keccak_f1600 320 |
| wrapper:signing_key_87 | 163776 | 163776 | 81008 | stk_signing_key_87 81008 > sign::prepare_sk_into::<..> 81088 > sampling::expand_a::<..> 1360 > keccak::keccak_f1600 320 |
| wrapper:sk_is_well_formed_44 | 2128 | 2128 | 16 | stk_sk_is_well_formed_44 16 > encode::sk_is_well_formed::<..> 2112 > memset 0 |
| wrapper:sk_is_well_formed_65 | 2144 | 2144 | 16 | stk_sk_is_well_formed_65 16 > encode::sk_is_well_formed::<..> 2128 > memset 0 |
| wrapper:sk_is_well_formed_87 | 2160 | 2160 | 16 | stk_sk_is_well_formed_87 16 > encode::sk_is_well_formed::<..> 2144 > memset 0 |
| wrapper:verify_internal_prepared_44 | 29760 | 29760 | 20352 | stk_verify_internal_prepared_44 20352 > encode::sig_decode::<..> 9392 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:verify_internal_prepared_65 | 36960 | 36960 | 24992 | stk_verify_internal_prepared_65 24992 > encode::sig_decode::<..> 11952 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:verify_internal_prepared_87 | 48176 | 48176 | 31648 | stk_verify_internal_prepared_87 31648 > encode::sig_decode::<..> 16512 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:verify_prepared_44 | 30016 | 30016 | 20608 | stk_verify_prepared_44 20608 > encode::sig_decode::<..> 9392 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:verify_prepared_65 | 37216 | 37216 | 25248 | stk_verify_prepared_65 25248 > encode::sig_decode::<..> 11952 > memcpy 0 > compiler_builtins::mem::memcpy 16 |
| wrapper:verify_prepared_87 | 48464 | 48464 | 31936 | stk_verify_prepared_87 31936 > encode::sig_decode::<..> 16512 > memcpy 0 > compiler_builtins::mem::memcpy 16 |

Frames of at least 1024 bytes among functions reachable from the api roots:

| function | frame (bytes) |
|---|---|
| stk_keygen_87 | 120912 |
| stk_pk_from_sk_87 | 116448 |
| ml_dsa_lean::api::verify_87 | 113696 |
| ml_dsa_lean::api::verify_internal_87 | 113440 |
| ml_dsa_lean::sign::sign_prepared_internal::<8, 7> | 103232 |
| ml_dsa_lean::api::verifying_key_87 | 101472 |
| stk_sign_87 | 86176 |
| stk_sign_internal_87 | 85664 |
| ml_dsa_lean::sign::prepare_sk_into::<8, 7> | 81088 |
| stk_signing_key_87 | 81008 |
| stk_keygen_65 | 79664 |
| ml_dsa_lean::api::verify_65 | 76320 |
| ml_dsa_lean::api::verify_internal_65 | 76064 |
| stk_pk_from_sk_65 | 74848 |
| ml_dsa_lean::sign::sign_prepared_internal::<6, 5> | 72384 |
| ml_dsa_lean::api::verifying_key_65 | 66656 |
| ml_dsa_lean::sign::sign_prepared_internal::<4, 4> | 52896 |
| ml_dsa_lean::api::verify_44 | 52224 |
| stk_sign_65 | 52096 |
| ml_dsa_lean::api::verify_internal_44 | 51968 |
| stk_sign_internal_65 | 51584 |
| stk_keygen_44 | 50704 |
| ml_dsa_lean::sign::prepare_sk_into::<6, 5> | 48336 |
| stk_signing_key_65 | 48240 |
| stk_pk_from_sk_44 | 47584 |
| ml_dsa_lean::api::verifying_key_44 | 44128 |
| stk_verify_prepared_87 | 31936 |
| stk_sign_44 | 31744 |
| stk_verify_internal_prepared_87 | 31648 |
| stk_sign_internal_44 | 31232 |
| ml_dsa_lean::sign::prepare_sk_into::<4, 4> | 28864 |
| stk_signing_key_44 | 28784 |
| stk_verify_prepared_65 | 25248 |
| stk_verify_internal_prepared_65 | 24992 |
| stk_verify_prepared_44 | 20608 |
| ml_dsa_lean::keygen::vec_power2round::<8> | 20560 |
| stk_verify_internal_prepared_44 | 20352 |
| ml_dsa_lean::encode::sig_decode::<8, 7> | 16512 |
| ml_dsa_lean::keygen::vec_power2round::<6> | 16464 |
| ml_dsa_lean::keygen::vec_power2round::<4> | 12368 |
| ml_dsa_lean::encode::sig_decode::<6, 5> | 11952 |
| ml_dsa_lean::keygen::compute_t::<8, 7> | 11360 |
| stk_sign_prepared_87 | 9824 |
| ml_dsa_lean::encode::sig_decode::<4, 4> | 9392 |
| stk_sign_internal_prepared_87 | 9296 |
| ml_dsa_lean::keygen::compute_t::<6, 5> | 9264 |
| ml_dsa_lean::keygen::compute_t::<4, 4> | 7216 |
| ml_dsa_lean::encode::pk_decode::<6> | 7200 |
| stk_sign_prepared_65 | 7184 |
| stk_sign_internal_prepared_65 | 6656 |
| stk_sign_prepared_44 | 5408 |
| ml_dsa_lean::encode::pk_decode::<4> | 5152 |
| stk_sign_internal_prepared_44 | 4880 |
| ml_dsa_lean::encode::sk_is_well_formed::<8, 7> | 2144 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<6, 5> | 2144 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<4, 4> | 2144 |
| ml_dsa_lean::encode::sk_is_well_formed::<6, 5> | 2128 |
| ml_dsa_lean::encode::sk_is_well_formed::<4, 4> | 2112 |
| ml_dsa_lean::sampling::expand_a::<8, 7> | 1360 |
| ml_dsa_lean::sampling::expand_a::<6, 5> | 1360 |
| ml_dsa_lean::sampling::expand_a::<4, 4> | 1360 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<6> | 1088 |
| ml_dsa_lean::encode::sk_decode_into::<8, 7> | 1088 |
| ml_dsa_lean::encode::sk_decode_into::<6, 5> | 1088 |
| ml_dsa_lean::encode::sk_decode_into::<4, 4> | 1088 |
| ml_dsa_lean::verify::scale_vec_by_2d::<8> | 1072 |
| ml_dsa_lean::verify::scale_vec_by_2d::<6> | 1072 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<4> | 1072 |

Reachable functions with no recorded frame size (counted as 0 plus call overhead): 0
Reachable functions containing indirect calls: 0
Reachable functions that call themselves directly: 0
Call-graph cycles found: 0
Functions reachable from the api roots: 90
