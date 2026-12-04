| root | worst case (bytes) | without panic paths (bytes) | own frame | chain (frame sizes, outermost first) |
|---|---|---|---|---|
| keygen_44 | 62040 | 62040 | 3912 | api::keygen_44 3912 > keygen::keygen_internal::<..> 45600 > keygen::compute_t::<..> 10312 > ntt::matrix_vector_ntt_into::<..> 2128 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| keygen_65 | 95912 | 95912 | 6024 | api::keygen_65 6024 > keygen::keygen_internal::<..> 73248 > keygen::compute_t::<..> 14416 > ntt::matrix_vector_ntt_into::<..> 2136 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| keygen_87 | 144576 | 144576 | 7528 | api::keygen_87 7528 > keygen::keygen_internal::<..> 116296 > keygen::compute_t::<..> 18512 > ntt::matrix_vector_ntt_into::<..> 2152 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| pk_from_sk_44 | 59400 | 59400 | 1344 | api::pk_from_sk_44 1344 > keygen::pk_from_sk::<..> 45528 > keygen::compute_t::<..> 10312 > ntt::matrix_vector_ntt_into::<..> 2128 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| pk_from_sk_65 | 91808 | 91808 | 1984 | api::pk_from_sk_65 1984 > keygen::pk_from_sk::<..> 73184 > keygen::compute_t::<..> 14416 > ntt::matrix_vector_ntt_into::<..> 2136 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| pk_from_sk_87 | 147496 | 147496 | 2624 | api::pk_from_sk_87 2624 > keygen::pk_from_sk::<..> 124120 > keygen::compute_t::<..> 18512 > ntt::matrix_vector_ntt_into::<..> 2152 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| sign_44 | 96436 | 96436 | 3000 | api::sign_44 3000 > sign::sign_internal::<..> 42272 > sign::sign_prepared_internal::<..> 48776 > sampling::expand_mask::<..> 1944 > <..> 32 > keccak::keccak_f1600 412 |
| sign_65 | 139300 | 139300 | 3896 | api::sign_65 3896 > sign::sign_internal::<..> 66848 > sign::sign_prepared_internal::<..> 66160 > sampling::expand_mask::<..> 1952 > <..> 32 > keccak::keccak_f1600 412 |
| sign_87 | 201092 | 201092 | 5216 | api::sign_87 5216 > sign::sign_internal::<..> 105760 > sign::sign_prepared_internal::<..> 87720 > sampling::expand_mask::<..> 1952 > <..> 32 > keccak::keccak_f1600 412 |
| sign_internal_44 | 95916 | 95916 | 2480 | api::sign_internal_44 2480 > sign::sign_internal::<..> 42272 > sign::sign_prepared_internal::<..> 48776 > sampling::expand_mask::<..> 1944 > <..> 32 > keccak::keccak_f1600 412 |
| sign_internal_65 | 138772 | 138772 | 3368 | api::sign_internal_65 3368 > sign::sign_internal::<..> 66848 > sign::sign_prepared_internal::<..> 66160 > sampling::expand_mask::<..> 1952 > <..> 32 > keccak::keccak_f1600 412 |
| sign_internal_87 | 200564 | 200564 | 4688 | api::sign_internal_87 4688 > sign::sign_internal::<..> 105760 > sign::sign_prepared_internal::<..> 87720 > sampling::expand_mask::<..> 1952 > <..> 32 > keccak::keccak_f1600 412 |
| sign_internal_prepared_44 | 53636 | 53636 | 2472 | api::sign_internal_prepared_44 2472 > sign::sign_prepared_internal::<..> 48776 > sampling::expand_mask::<..> 1944 > <..> 32 > keccak::keccak_f1600 412 |
| sign_internal_prepared_65 | 71924 | 71924 | 3368 | api::sign_internal_prepared_65 3368 > sign::sign_prepared_internal::<..> 66160 > sampling::expand_mask::<..> 1952 > <..> 32 > keccak::keccak_f1600 412 |
| sign_internal_prepared_87 | 94804 | 94804 | 4688 | api::sign_internal_prepared_87 4688 > sign::sign_prepared_internal::<..> 87720 > sampling::expand_mask::<..> 1952 > <..> 32 > keccak::keccak_f1600 412 |
| sign_prepared_44 | 54164 | 54164 | 3000 | api::sign_prepared_44 3000 > sign::sign_prepared_internal::<..> 48776 > sampling::expand_mask::<..> 1944 > <..> 32 > keccak::keccak_f1600 412 |
| sign_prepared_65 | 72444 | 72444 | 3888 | api::sign_prepared_65 3888 > sign::sign_prepared_internal::<..> 66160 > sampling::expand_mask::<..> 1952 > <..> 32 > keccak::keccak_f1600 412 |
| sign_prepared_87 | 95324 | 95324 | 5208 | api::sign_prepared_87 5208 > sign::sign_prepared_internal::<..> 87720 > sampling::expand_mask::<..> 1952 > <..> 32 > keccak::keccak_f1600 412 |
| signing_key_44 | 52752 | 52752 | 28792 | api::signing_key_44 28792 > sign::prepare_sk_into::<..> 13488 > sampling::expand_a_hat_into::<..> 10384 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| signing_key_65 | 77352 | 77352 | 48248 | api::signing_key_65 48248 > sign::prepare_sk_into::<..> 18608 > sampling::expand_a_hat_into::<..> 10408 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| signing_key_87 | 116272 | 116272 | 81024 | api::signing_key_87 81024 > sign::prepare_sk_into::<..> 24752 > sampling::expand_a_hat_into::<..> 10408 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| sk_is_well_formed_44 | 2224 | 2160 | 8 | api::sk_is_well_formed_44 8 > encode::sk_is_well_formed::<..> 2144 > __aeabi_memclr4 8 |
| sk_is_well_formed_65 | 2224 | 2160 | 8 | api::sk_is_well_formed_65 8 > encode::sk_is_well_formed::<..> 2144 > __aeabi_memclr4 8 |
| sk_is_well_formed_87 | 2224 | 2160 | 8 | api::sk_is_well_formed_87 8 > encode::sk_is_well_formed::<..> 2144 > __aeabi_memclr4 8 |
| verify_44 | 62984 | 62920 | 52416 | api::verify_44 52416 > encode::sig_decode::<..> 9408 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_65 | 89616 | 89552 | 76480 | api::verify_65 76480 > encode::sig_decode::<..> 11976 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_87 | 131568 | 131504 | 113824 | api::verify_87 113824 > encode::sig_decode::<..> 16584 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_internal_44 | 62728 | 62664 | 52160 | api::verify_internal_44 52160 > encode::sig_decode::<..> 9408 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_internal_65 | 89360 | 89296 | 76224 | api::verify_internal_65 76224 > encode::sig_decode::<..> 11976 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_internal_87 | 131312 | 131248 | 113568 | api::verify_internal_87 113568 > encode::sig_decode::<..> 16584 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_internal_prepared_44 | 30824 | 30760 | 20256 | api::verify_internal_prepared_44 20256 > encode::sig_decode::<..> 9408 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_internal_prepared_65 | 38000 | 37936 | 24864 | api::verify_internal_prepared_65 24864 > encode::sig_decode::<..> 11976 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_internal_prepared_87 | 49264 | 49200 | 31520 | api::verify_internal_prepared_87 31520 > encode::sig_decode::<..> 16584 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_prepared_44 | 31080 | 31016 | 20512 | api::verify_prepared_44 20512 > encode::sig_decode::<..> 9408 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_prepared_65 | 38256 | 38192 | 25120 | api::verify_prepared_65 25120 > encode::sig_decode::<..> 11976 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verify_prepared_87 | 49520 | 49456 | 31776 | api::verify_prepared_87 31776 > encode::sig_decode::<..> 16584 > encode::unpack_signed 1088 > __aeabi_memclr4 8 |
| verifying_key_44 | 49680 | 49680 | 44288 | api::verifying_key_44 44288 > encode::pk_decode::<..> 5304 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| verifying_key_65 | 74304 | 74304 | 66848 | api::verifying_key_65 66848 > encode::pk_decode::<..> 7368 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |
| verifying_key_87 | 110984 | 110984 | 101472 | api::verifying_key_87 101472 > encode::pk_decode::<..> 9424 > __aeabi_memcpy4 16 > compiler_builtins::mem::memcpy 72 |

Frames of at least 1024 bytes among functions reachable from the api roots:

| function | frame (bytes) |
|---|---|
| ml_dsa_lean::keygen::pk_from_sk::<8, 7> | 124120 |
| ml_dsa_lean::keygen::keygen_internal::<8, 7> | 116296 |
| ml_dsa_lean::api::verify_87 | 113824 |
| ml_dsa_lean::api::verify_internal_87 | 113568 |
| ml_dsa_lean::sign::sign_internal::<8, 7> | 105760 |
| ml_dsa_lean::api::verifying_key_87 | 101472 |
| ml_dsa_lean::sign::sign_prepared_internal::<8, 7> | 87720 |
| ml_dsa_lean::api::signing_key_87 | 81024 |
| ml_dsa_lean::api::verify_65 | 76480 |
| ml_dsa_lean::api::verify_internal_65 | 76224 |
| ml_dsa_lean::keygen::keygen_internal::<6, 5> | 73248 |
| ml_dsa_lean::keygen::pk_from_sk::<6, 5> | 73184 |
| ml_dsa_lean::sign::sign_internal::<6, 5> | 66848 |
| ml_dsa_lean::api::verifying_key_65 | 66848 |
| ml_dsa_lean::sign::sign_prepared_internal::<6, 5> | 66160 |
| ml_dsa_lean::api::verify_44 | 52416 |
| ml_dsa_lean::api::verify_internal_44 | 52160 |
| ml_dsa_lean::sign::sign_prepared_internal::<4, 4> | 48776 |
| ml_dsa_lean::api::signing_key_65 | 48248 |
| ml_dsa_lean::keygen::keygen_internal::<4, 4> | 45600 |
| ml_dsa_lean::keygen::pk_from_sk::<4, 4> | 45528 |
| ml_dsa_lean::api::verifying_key_44 | 44288 |
| ml_dsa_lean::sign::sign_internal::<4, 4> | 42272 |
| ml_dsa_lean::api::verify_prepared_87 | 31776 |
| ml_dsa_lean::api::verify_internal_prepared_87 | 31520 |
| ml_dsa_lean::api::signing_key_44 | 28792 |
| ml_dsa_lean::api::verify_prepared_65 | 25120 |
| ml_dsa_lean::api::verify_internal_prepared_65 | 24864 |
| ml_dsa_lean::sign::prepare_sk_into::<8, 7> | 24752 |
| ml_dsa_lean::api::verify_prepared_44 | 20512 |
| ml_dsa_lean::api::verify_internal_prepared_44 | 20256 |
| ml_dsa_lean::sign::prepare_sk_into::<6, 5> | 18608 |
| ml_dsa_lean::keygen::compute_t::<8, 7> | 18512 |
| ml_dsa_lean::encode::sig_decode::<8, 7> | 16584 |
| ml_dsa_lean::sampling::expand_s::<8, 7> | 16488 |
| ml_dsa_lean::keygen::vec_power2round::<6> | 16480 |
| ml_dsa_lean::keygen::compute_t::<6, 5> | 14416 |
| ml_dsa_lean::sign::prepare_sk_into::<4, 4> | 13488 |
| ml_dsa_lean::sampling::expand_s::<6, 5> | 12392 |
| ml_dsa_lean::keygen::vec_power2round::<4> | 12384 |
| ml_dsa_lean::encode::sig_decode::<6, 5> | 11976 |
| ml_dsa_lean::sampling::expand_a_hat_into::<8, 7> | 10408 |
| ml_dsa_lean::sampling::expand_a_hat_into::<6, 5> | 10408 |
| ml_dsa_lean::sampling::expand_a_hat_into::<4, 4> | 10384 |
| ml_dsa_lean::keygen::compute_t::<4, 4> | 10312 |
| ml_dsa_lean::encode::pk_decode::<8> | 9424 |
| ml_dsa_lean::encode::sig_decode::<4, 4> | 9408 |
| ml_dsa_lean::sampling::expand_s::<4, 4> | 9320 |
| ml_dsa_lean::api::keygen_87 | 7528 |
| ml_dsa_lean::encode::pk_decode::<6> | 7368 |
| ml_dsa_lean::api::keygen_65 | 6024 |
| ml_dsa_lean::encode::pk_decode::<4> | 5304 |
| ml_dsa_lean::api::sign_87 | 5216 |
| ml_dsa_lean::api::sign_prepared_87 | 5208 |
| ml_dsa_lean::api::sign_internal_prepared_87 | 4688 |
| ml_dsa_lean::api::sign_internal_87 | 4688 |
| ml_dsa_lean::api::keygen_44 | 3912 |
| ml_dsa_lean::api::sign_65 | 3896 |
| ml_dsa_lean::api::sign_prepared_65 | 3888 |
| ml_dsa_lean::api::sign_internal_prepared_65 | 3368 |
| ml_dsa_lean::api::sign_internal_65 | 3368 |
| ml_dsa_lean::api::sign_44 | 3000 |
| ml_dsa_lean::api::sign_prepared_44 | 3000 |
| ml_dsa_lean::api::pk_from_sk_87 | 2624 |
| ml_dsa_lean::api::sign_internal_44 | 2480 |
| ml_dsa_lean::api::sign_internal_prepared_44 | 2472 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<8, 7> | 2152 |
| ml_dsa_lean::encode::sk_is_well_formed::<8, 7> | 2144 |
| ml_dsa_lean::encode::sk_is_well_formed::<6, 5> | 2144 |
| ml_dsa_lean::encode::sk_is_well_formed::<4, 4> | 2144 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<6, 5> | 2136 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<4, 4> | 2128 |
| ml_dsa_lean::api::pk_from_sk_65 | 1984 |
| ml_dsa_lean::sampling::expand_mask::<7> | 1952 |
| ml_dsa_lean::sampling::expand_mask::<5> | 1952 |
| ml_dsa_lean::sampling::expand_mask::<4> | 1944 |
| ml_dsa_lean::api::pk_from_sk_44 | 1344 |
| ml_dsa_lean::encode::sk_encode::<6, 5> | 1120 |
| ml_dsa_lean::encode::sk_decode_into::<8, 7> | 1120 |
| ml_dsa_lean::encode::sk_decode_into::<6, 5> | 1112 |
| ml_dsa_lean::encode::sk_decode_into::<4, 4> | 1112 |
| ml_dsa_lean::encode::sk_encode::<8, 7> | 1104 |
| ml_dsa_lean::encode::sig_encode::<6, 5> | 1104 |
| ml_dsa_lean::encode::sig_encode::<4, 4> | 1104 |
| ml_dsa_lean::encode::sk_encode::<4, 4> | 1096 |
| ml_dsa_lean::encode::sig_encode::<8, 7> | 1096 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<8> | 1096 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<7> | 1096 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<5> | 1096 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<4> | 1096 |
| ml_dsa_lean::encode::unpack_signed | 1088 |
| ml_dsa_lean::verify::scale_vec_by_2d::<6> | 1088 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<6> | 1088 |
| ml_dsa_lean::verify::scale_vec_by_2d::<8> | 1080 |

Reachable functions with no recorded frame size (counted as 0 plus call overhead): 0
Reachable functions containing indirect calls: 0
Reachable functions that call themselves directly: 0
Call-graph cycles found: 0
Functions reachable from the api roots: 125
