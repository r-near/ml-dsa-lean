| root | worst case (bytes) | without panic paths (bytes) | own frame | chain (frame sizes, outermost first) |
|---|---|---|---|---|
| verify_44 | 60960 | 60960 | 51616 | api::verify_44 51616 > encode::sig_decode::<..> 9344 |
| verify_65 | 87584 | 87584 | 75680 | api::verify_65 75680 > encode::sig_decode::<..> 11904 |
| verify_87 | 129504 | 129504 | 113056 | api::verify_87 113056 > encode::sig_decode::<..> 16448 |
| verify_internal_44 | 60672 | 60672 | 51328 | api::verify_internal_44 51328 > encode::sig_decode::<..> 9344 |
| verify_internal_65 | 87296 | 87296 | 75392 | api::verify_internal_65 75392 > encode::sig_decode::<..> 11904 |
| verify_internal_87 | 129216 | 129216 | 112768 | api::verify_internal_87 112768 > encode::sig_decode::<..> 16448 |
| verifying_key_44 | 48608 | 48608 | 43488 | api::verifying_key_44 43488 > encode::pk_decode::<..> 5120 |
| verifying_key_65 | 73184 | 73184 | 66016 | api::verifying_key_65 66016 > encode::pk_decode::<..> 7168 |
| verifying_key_87 | 101664 | 101664 | 100640 | api::verifying_key_87 100640 > verify::scale_vec_by_2d::<..> 1024 |
| wrapper:keygen_44 | 54944 | 54944 | 42656 | stk_keygen_44 42656 > keygen::vec_power2round::<..> 12288 |
| wrapper:keygen_65 | 92624 | 92624 | 81360 | stk_keygen_65 81360 > keygen::compute_t::<..> 9216 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:keygen_87 | 144304 | 144304 | 133040 | stk_keygen_87 133040 > keygen::compute_t::<..> 11264 > ntt::ntt_inverse_body_mut 0 |
| wrapper:pk_from_sk_44 | 55776 | 55776 | 43488 | stk_pk_from_sk_44 43488 > keygen::vec_power2round::<..> 12288 |
| wrapper:pk_from_sk_65 | 94240 | 94240 | 82976 | stk_pk_from_sk_65 82976 > keygen::compute_t::<..> 9216 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:pk_from_sk_87 | 137904 | 137904 | 126640 | stk_pk_from_sk_87 126640 > keygen::compute_t::<..> 11264 > ntt::ntt_inverse_body_mut 0 |
| wrapper:sign_44 | 86448 | 86448 | 31728 | stk_sign_44 31728 > sign::sign_prepared_internal::<..> 52672 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:sign_65 | 126176 | 126176 | 52064 | stk_sign_65 52064 > sign::sign_prepared_internal::<..> 72064 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:sign_87 | 188144 | 188144 | 86160 | stk_sign_87 86160 > sign::sign_prepared_internal::<..> 101760 > sampling::sample_in_ball 224 > <..> 0 > keccak::load_lane 0 |
| wrapper:sign_internal_44 | 85920 | 85920 | 31200 | stk_sign_internal_44 31200 > sign::sign_prepared_internal::<..> 52672 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:sign_internal_65 | 125664 | 125664 | 51552 | stk_sign_internal_65 51552 > sign::sign_prepared_internal::<..> 72064 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:sign_internal_87 | 187616 | 187616 | 85632 | stk_sign_internal_87 85632 > sign::sign_prepared_internal::<..> 101760 > sampling::sample_in_ball 224 > <..> 0 > keccak::load_lane 0 |
| wrapper:sign_internal_prepared_44 | 59584 | 59584 | 4864 | stk_sign_internal_prepared_44 4864 > sign::sign_prepared_internal::<..> 52672 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:sign_internal_prepared_65 | 80752 | 80752 | 6640 | stk_sign_internal_prepared_65 6640 > sign::sign_prepared_internal::<..> 72064 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:sign_internal_prepared_87 | 111248 | 111248 | 9264 | stk_sign_internal_prepared_87 9264 > sign::sign_prepared_internal::<..> 101760 > sampling::sample_in_ball 224 > <..> 0 > keccak::load_lane 0 |
| wrapper:sign_prepared_44 | 60096 | 60096 | 5376 | stk_sign_prepared_44 5376 > sign::sign_prepared_internal::<..> 52672 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:sign_prepared_65 | 81264 | 81264 | 7152 | stk_sign_prepared_65 7152 > sign::sign_prepared_internal::<..> 72064 > ntt::matrix_vector_ntt_into::<..> 2048 |
| wrapper:sign_prepared_87 | 111776 | 111776 | 9792 | stk_sign_prepared_87 9792 > sign::sign_prepared_internal::<..> 101760 > sampling::sample_in_ball 224 > <..> 0 > keccak::load_lane 0 |
| wrapper:signing_key_44 | 58848 | 58848 | 28768 | stk_signing_key_44 28768 > sign::prepare_sk_into::<..> 28800 > sampling::expand_a::<..> 1280 > keccak::load_lane 0 |
| wrapper:signing_key_65 | 97760 | 97760 | 48224 | stk_signing_key_65 48224 > sign::prepare_sk_into::<..> 48256 > sampling::expand_a::<..> 1280 > keccak::load_lane 0 |
| wrapper:signing_key_87 | 163312 | 163312 | 81008 | stk_signing_key_87 81008 > sign::prepare_sk_into::<..> 81024 > sampling::expand_a::<..> 1280 > keccak::load_lane 0 |
| wrapper:sk_is_well_formed_44 | 2064 | 2064 | 16 | stk_sk_is_well_formed_44 16 > encode::sk_is_well_formed::<..> 2048 |
| wrapper:sk_is_well_formed_65 | 2064 | 2064 | 16 | stk_sk_is_well_formed_65 16 > encode::sk_is_well_formed::<..> 2048 |
| wrapper:sk_is_well_formed_87 | 2064 | 2064 | 16 | stk_sk_is_well_formed_87 16 > encode::sk_is_well_formed::<..> 2048 |
| wrapper:verify_internal_prepared_44 | 29472 | 29472 | 20128 | stk_verify_internal_prepared_44 20128 > encode::sig_decode::<..> 9344 |
| wrapper:verify_internal_prepared_65 | 36640 | 36640 | 24736 | stk_verify_internal_prepared_65 24736 > encode::sig_decode::<..> 11904 |
| wrapper:verify_internal_prepared_87 | 47840 | 47840 | 31392 | stk_verify_internal_prepared_87 31392 > encode::sig_decode::<..> 16448 |
| wrapper:verify_prepared_44 | 29728 | 29728 | 20384 | stk_verify_prepared_44 20384 > encode::sig_decode::<..> 9344 |
| wrapper:verify_prepared_65 | 36896 | 36896 | 24992 | stk_verify_prepared_65 24992 > encode::sig_decode::<..> 11904 |
| wrapper:verify_prepared_87 | 48096 | 48096 | 31648 | stk_verify_prepared_87 31648 > encode::sig_decode::<..> 16448 |

Frames of at least 1024 bytes among functions reachable from the api roots:

| function | frame (bytes) |
|---|---|
| stk_keygen_87 | 133040 |
| stk_pk_from_sk_87 | 126640 |
| ml_dsa_lean::api::verify_87 | 113056 |
| ml_dsa_lean::api::verify_internal_87 | 112768 |
| ml_dsa_lean::sign::sign_prepared_internal::<8, 7> | 101760 |
| ml_dsa_lean::api::verifying_key_87 | 100640 |
| stk_sign_87 | 86160 |
| stk_sign_internal_87 | 85632 |
| stk_pk_from_sk_65 | 82976 |
| stk_keygen_65 | 81360 |
| ml_dsa_lean::sign::prepare_sk_into::<8, 7> | 81024 |
| stk_signing_key_87 | 81008 |
| ml_dsa_lean::api::verify_65 | 75680 |
| ml_dsa_lean::api::verify_internal_65 | 75392 |
| ml_dsa_lean::sign::sign_prepared_internal::<6, 5> | 72064 |
| ml_dsa_lean::api::verifying_key_65 | 66016 |
| ml_dsa_lean::sign::sign_prepared_internal::<4, 4> | 52672 |
| stk_sign_65 | 52064 |
| ml_dsa_lean::api::verify_44 | 51616 |
| stk_sign_internal_65 | 51552 |
| ml_dsa_lean::api::verify_internal_44 | 51328 |
| ml_dsa_lean::sign::prepare_sk_into::<6, 5> | 48256 |
| stk_signing_key_65 | 48224 |
| ml_dsa_lean::api::verifying_key_44 | 43488 |
| stk_pk_from_sk_44 | 43488 |
| stk_keygen_44 | 42656 |
| stk_sign_44 | 31728 |
| stk_verify_prepared_87 | 31648 |
| stk_verify_internal_prepared_87 | 31392 |
| stk_sign_internal_44 | 31200 |
| ml_dsa_lean::sign::prepare_sk_into::<4, 4> | 28800 |
| stk_signing_key_44 | 28768 |
| stk_verify_prepared_65 | 24992 |
| stk_verify_internal_prepared_65 | 24736 |
| stk_verify_prepared_44 | 20384 |
| stk_verify_internal_prepared_44 | 20128 |
| ml_dsa_lean::encode::sig_decode::<8, 7> | 16448 |
| ml_dsa_lean::keygen::vec_power2round::<4> | 12288 |
| ml_dsa_lean::encode::sig_decode::<6, 5> | 11904 |
| ml_dsa_lean::keygen::compute_t::<8, 7> | 11264 |
| stk_sign_prepared_87 | 9792 |
| ml_dsa_lean::encode::sig_decode::<4, 4> | 9344 |
| stk_sign_internal_prepared_87 | 9264 |
| ml_dsa_lean::keygen::compute_t::<6, 5> | 9216 |
| ml_dsa_lean::encode::pk_decode::<6> | 7168 |
| ml_dsa_lean::keygen::compute_t::<4, 4> | 7168 |
| stk_sign_prepared_65 | 7152 |
| stk_sign_internal_prepared_65 | 6640 |
| stk_sign_prepared_44 | 5376 |
| ml_dsa_lean::encode::pk_decode::<4> | 5120 |
| stk_sign_internal_prepared_44 | 4864 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<6, 5> | 2048 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<4, 4> | 2048 |
| ml_dsa_lean::encode::sk_is_well_formed::<8, 7> | 2048 |
| ml_dsa_lean::encode::sk_is_well_formed::<6, 5> | 2048 |
| ml_dsa_lean::encode::sk_is_well_formed::<4, 4> | 2048 |
| ml_dsa_lean::sampling::expand_a::<8, 7> | 1280 |
| ml_dsa_lean::sampling::expand_a::<6, 5> | 1280 |
| ml_dsa_lean::sampling::expand_a::<4, 4> | 1280 |
| ml_dsa_lean::verify::scale_vec_by_2d::<8> | 1024 |
| ml_dsa_lean::verify::scale_vec_by_2d::<6> | 1024 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<6> | 1024 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<4> | 1024 |
| ml_dsa_lean::encode::sk_decode_into::<8, 7> | 1024 |
| ml_dsa_lean::encode::sk_decode_into::<6, 5> | 1024 |
| ml_dsa_lean::encode::sk_decode_into::<4, 4> | 1024 |

Reachable functions with no recorded frame size (counted as 0 plus call overhead): 0
Reachable functions containing indirect calls: 0
Reachable functions that call themselves directly: 0
Call-graph cycles found: 0
Functions reachable from the api roots: 86
