| root | worst case (bytes) | without panic paths (bytes) | own frame | chain (frame sizes, outermost first) |
|---|---|---|---|---|
| verify_44 | 61980 | 61980 | 52512 | api::verify_44 52512 > encode::sig_decode::<..> 9400 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| verify_65 | 88628 | 88628 | 76576 | api::verify_65 76576 > encode::sig_decode::<..> 11984 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| verify_87 | 130484 | 130484 | 113824 | api::verify_87 113824 > encode::sig_decode::<..> 16592 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| verify_internal_44 | 61724 | 61724 | 52256 | api::verify_internal_44 52256 > encode::sig_decode::<..> 9400 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| verify_internal_65 | 88372 | 88372 | 76320 | api::verify_internal_65 76320 > encode::sig_decode::<..> 11984 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| verify_internal_87 | 130228 | 130228 | 113568 | api::verify_internal_87 113568 > encode::sig_decode::<..> 16592 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| verifying_key_44 | 49660 | 49660 | 44416 | api::verifying_key_44 44416 > encode::pk_decode::<..> 5176 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| verifying_key_65 | 74236 | 74236 | 66944 | api::verifying_key_65 66944 > encode::pk_decode::<..> 7224 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| verifying_key_87 | 110812 | 110812 | 101472 | api::verifying_key_87 101472 > encode::pk_decode::<..> 9272 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:keygen_44 | 55140 | 55140 | 42688 | stk_keygen_44 42688 > keygen::vec_power2round::<..> 12384 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:keygen_65 | 96164 | 96164 | 79616 | stk_keygen_65 79616 > keygen::vec_power2round::<..> 16480 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:keygen_87 | 144552 | 144552 | 133112 | stk_keygen_87 133112 > keygen::compute_t::<..> 11360 > ntt::ntt_inverse_body_mut 80 |
| wrapper:pk_from_sk_44 | 56012 | 56012 | 43560 | stk_pk_from_sk_44 43560 > keygen::vec_power2round::<..> 12384 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:pk_from_sk_65 | 86356 | 86356 | 69808 | stk_pk_from_sk_65 69808 > keygen::vec_power2round::<..> 16480 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:pk_from_sk_87 | 138160 | 138160 | 126720 | stk_pk_from_sk_87 126720 > keygen::compute_t::<..> 11360 > ntt::ntt_inverse_body_mut 80 |
| wrapper:sign_44 | 86852 | 86852 | 31760 | stk_sign_44 31760 > sign::sign_prepared_internal::<..> 52896 > ntt::matrix_vector_ntt_into::<..> 2128 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:sign_65 | 126652 | 126652 | 52112 | stk_sign_65 52112 > sign::sign_prepared_internal::<..> 72336 > ntt::matrix_vector_ntt_into::<..> 2136 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:sign_87 | 181800 | 181800 | 86200 | stk_sign_87 86200 > sign::sign_prepared_internal::<..> 94880 > sampling::sample_in_ball 264 > <..> 40 > keccak::keccak_f1600 416 |
| wrapper:sign_internal_44 | 86332 | 86332 | 31240 | stk_sign_internal_44 31240 > sign::sign_prepared_internal::<..> 52896 > ntt::matrix_vector_ntt_into::<..> 2128 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:sign_internal_65 | 126124 | 126124 | 51584 | stk_sign_internal_65 51584 > sign::sign_prepared_internal::<..> 72336 > ntt::matrix_vector_ntt_into::<..> 2136 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:sign_internal_87 | 181272 | 181272 | 85672 | stk_sign_internal_87 85672 > sign::sign_prepared_internal::<..> 94880 > sampling::sample_in_ball 264 > <..> 40 > keccak::keccak_f1600 416 |
| wrapper:sign_internal_prepared_44 | 59988 | 59988 | 4896 | stk_sign_internal_prepared_44 4896 > sign::sign_prepared_internal::<..> 52896 > ntt::matrix_vector_ntt_into::<..> 2128 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:sign_internal_prepared_65 | 81212 | 81212 | 6672 | stk_sign_internal_prepared_65 6672 > sign::sign_prepared_internal::<..> 72336 > ntt::matrix_vector_ntt_into::<..> 2136 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:sign_internal_prepared_87 | 104904 | 104904 | 9304 | stk_sign_internal_prepared_87 9304 > sign::sign_prepared_internal::<..> 94880 > sampling::sample_in_ball 264 > <..> 40 > keccak::keccak_f1600 416 |
| wrapper:sign_prepared_44 | 60508 | 60508 | 5416 | stk_sign_prepared_44 5416 > sign::sign_prepared_internal::<..> 52896 > ntt::matrix_vector_ntt_into::<..> 2128 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:sign_prepared_65 | 81740 | 81740 | 7200 | stk_sign_prepared_65 7200 > sign::sign_prepared_internal::<..> 72336 > ntt::matrix_vector_ntt_into::<..> 2136 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:sign_prepared_87 | 105432 | 105432 | 9832 | stk_sign_prepared_87 9832 > sign::sign_prepared_internal::<..> 94880 > sampling::sample_in_ball 264 > <..> 40 > keccak::keccak_f1600 416 |
| wrapper:signing_key_44 | 81492 | 81492 | 57560 | stk_signing_key_44 57560 > sign::prepare_sk_into::<..> 13480 > sampling::expand_a_hat_into::<..> 10384 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:signing_key_65 | 125548 | 125548 | 96472 | stk_signing_key_65 96472 > sign::prepare_sk_into::<..> 18600 > sampling::expand_a_hat_into::<..> 10408 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:signing_key_87 | 197236 | 197236 | 162016 | stk_signing_key_87 162016 > sign::prepare_sk_into::<..> 24744 > sampling::expand_a_hat_into::<..> 10408 > __aeabi_memcpy4 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:sk_is_well_formed_44 | 2128 | 2120 | 2112 | stk_sk_is_well_formed_44 2112 > __aeabi_memclr4 8 |
| wrapper:sk_is_well_formed_65 | 2120 | 2112 | 2104 | stk_sk_is_well_formed_65 2104 > __aeabi_memclr4 8 |
| wrapper:sk_is_well_formed_87 | 2128 | 2120 | 2112 | stk_sk_is_well_formed_87 2112 > __aeabi_memclr4 8 |
| wrapper:verify_internal_prepared_44 | 29724 | 29724 | 20256 | stk_verify_internal_prepared_44 20256 > encode::sig_decode::<..> 9400 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:verify_internal_prepared_65 | 36916 | 36916 | 24864 | stk_verify_internal_prepared_65 24864 > encode::sig_decode::<..> 11984 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:verify_internal_prepared_87 | 48180 | 48180 | 31520 | stk_verify_internal_prepared_87 31520 > encode::sig_decode::<..> 16592 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:verify_prepared_44 | 29980 | 29980 | 20512 | stk_verify_prepared_44 20512 > encode::sig_decode::<..> 9400 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:verify_prepared_65 | 37172 | 37172 | 25120 | stk_verify_prepared_65 25120 > encode::sig_decode::<..> 11984 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |
| wrapper:verify_prepared_87 | 48436 | 48436 | 31776 | stk_verify_prepared_87 31776 > encode::sig_decode::<..> 16592 > __aeabi_memcpy 8 > compiler_builtins::mem::memcpy 60 |

Frames of at least 1024 bytes among functions reachable from the api roots:

| function | frame (bytes) |
|---|---|
| stk_signing_key_87 | 162016 |
| stk_keygen_87 | 133112 |
| stk_pk_from_sk_87 | 126720 |
| ml_dsa_lean::api::verify_87 | 113824 |
| ml_dsa_lean::api::verify_internal_87 | 113568 |
| ml_dsa_lean::api::verifying_key_87 | 101472 |
| stk_signing_key_65 | 96472 |
| ml_dsa_lean::sign::sign_prepared_internal::<8, 7> | 94880 |
| stk_sign_87 | 86200 |
| stk_sign_internal_87 | 85672 |
| stk_keygen_65 | 79616 |
| ml_dsa_lean::api::verify_65 | 76576 |
| ml_dsa_lean::api::verify_internal_65 | 76320 |
| ml_dsa_lean::sign::sign_prepared_internal::<6, 5> | 72336 |
| stk_pk_from_sk_65 | 69808 |
| ml_dsa_lean::api::verifying_key_65 | 66944 |
| stk_signing_key_44 | 57560 |
| ml_dsa_lean::sign::sign_prepared_internal::<4, 4> | 52896 |
| ml_dsa_lean::api::verify_44 | 52512 |
| ml_dsa_lean::api::verify_internal_44 | 52256 |
| stk_sign_65 | 52112 |
| stk_sign_internal_65 | 51584 |
| ml_dsa_lean::api::verifying_key_44 | 44416 |
| stk_pk_from_sk_44 | 43560 |
| stk_keygen_44 | 42688 |
| stk_verify_prepared_87 | 31776 |
| stk_sign_44 | 31760 |
| stk_verify_internal_prepared_87 | 31520 |
| stk_sign_internal_44 | 31240 |
| stk_verify_prepared_65 | 25120 |
| stk_verify_internal_prepared_65 | 24864 |
| ml_dsa_lean::sign::prepare_sk_into::<8, 7> | 24744 |
| stk_verify_prepared_44 | 20512 |
| stk_verify_internal_prepared_44 | 20256 |
| ml_dsa_lean::sign::prepare_sk_into::<6, 5> | 18600 |
| ml_dsa_lean::encode::sig_decode::<8, 7> | 16592 |
| ml_dsa_lean::keygen::vec_power2round::<6> | 16480 |
| ml_dsa_lean::sign::prepare_sk_into::<4, 4> | 13480 |
| ml_dsa_lean::keygen::vec_power2round::<4> | 12384 |
| ml_dsa_lean::encode::sig_decode::<6, 5> | 11984 |
| ml_dsa_lean::keygen::compute_t::<8, 7> | 11360 |
| ml_dsa_lean::sampling::expand_a_hat_into::<8, 7> | 10408 |
| ml_dsa_lean::sampling::expand_a_hat_into::<6, 5> | 10408 |
| ml_dsa_lean::sampling::expand_a_hat_into::<4, 4> | 10384 |
| stk_sign_prepared_87 | 9832 |
| ml_dsa_lean::encode::sig_decode::<4, 4> | 9400 |
| stk_sign_internal_prepared_87 | 9304 |
| ml_dsa_lean::keygen::compute_t::<6, 5> | 9296 |
| ml_dsa_lean::encode::pk_decode::<8> | 9272 |
| ml_dsa_lean::keygen::compute_t::<4, 4> | 7240 |
| ml_dsa_lean::encode::pk_decode::<6> | 7224 |
| stk_sign_prepared_65 | 7200 |
| stk_sign_internal_prepared_65 | 6672 |
| stk_sign_prepared_44 | 5416 |
| ml_dsa_lean::encode::pk_decode::<4> | 5176 |
| stk_sign_internal_prepared_44 | 4896 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<6, 5> | 2136 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<4, 4> | 2128 |
| stk_sk_is_well_formed_87 | 2112 |
| stk_sk_is_well_formed_44 | 2112 |
| stk_sk_is_well_formed_65 | 2104 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<6> | 1096 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<4> | 1096 |
| ml_dsa_lean::encode::sk_decode_into::<8, 7> | 1088 |
| ml_dsa_lean::verify::scale_vec_by_2d::<8> | 1080 |
| ml_dsa_lean::encode::sk_decode_into::<6, 5> | 1080 |
| ml_dsa_lean::encode::sk_decode_into::<4, 4> | 1080 |

Reachable functions with no recorded frame size (counted as 0 plus call overhead): 0
Reachable functions containing indirect calls: 0
Reachable functions that call themselves directly: 0
Call-graph cycles found: 0
Functions reachable from the api roots: 91
