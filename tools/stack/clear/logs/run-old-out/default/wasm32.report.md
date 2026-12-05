| root | worst case (bytes) | without panic paths (bytes) | own frame | chain (frame sizes, outermost first) |
|---|---|---|---|---|
| keygen_44 | 63888 | 63888 | 3872 | api::keygen_44 3872 > keygen::keygen_internal::<..> 47728 > keygen::compute_t::<..> 10240 > ntt::matrix_vector_ntt_into::<..> 2048 |
| keygen_65 | 97728 | 97728 | 5984 | api::keygen_65 5984 > keygen::keygen_internal::<..> 75360 > keygen::compute_t::<..> 14336 > ntt::matrix_vector_ntt_into::<..> 2048 |
| keygen_87 | 142320 | 142320 | 7488 | api::keygen_87 7488 > keygen::keygen_internal::<..> 114352 > keygen::vec_power2round::<..> 20480 |
| pk_from_sk_44 | 64928 | 64928 | 1312 | api::pk_from_sk_44 1312 > keygen::pk_from_sk::<..> 51328 > keygen::compute_t::<..> 10240 > ntt::matrix_vector_ntt_into::<..> 2048 |
| pk_from_sk_65 | 99360 | 99360 | 1952 | api::pk_from_sk_65 1952 > keygen::pk_from_sk::<..> 81024 > keygen::compute_t::<..> 14336 > ntt::matrix_vector_ntt_into::<..> 2048 |
| pk_from_sk_87 | 137136 | 137136 | 2592 | api::pk_from_sk_87 2592 > keygen::pk_from_sk::<..> 114064 > keygen::vec_power2round::<..> 20480 |
| sign_44 | 98784 | 98784 | 2944 | api::sign_44 2944 > sign::sign_internal::<..> 42208 > sign::sign_prepared_internal::<..> 51584 > ntt::matrix_vector_ntt_into::<..> 2048 |
| sign_65 | 139600 | 139600 | 3824 | api::sign_65 3824 > sign::sign_internal::<..> 66784 > sign::sign_prepared_internal::<..> 66944 > ntt::matrix_vector_ntt_into::<..> 2048 |
| sign_87 | 207376 | 207312 | 5152 | api::sign_87 5152 > sign::sign_internal::<..> 105696 > sign::sign_prepared_internal::<..> 94592 > sampling::expand_mask::<..> 1872 > <..> 0 > keccak::keccak_f1600 0 |
| sign_internal_44 | 98272 | 98272 | 2432 | api::sign_internal_44 2432 > sign::sign_internal::<..> 42208 > sign::sign_prepared_internal::<..> 51584 > ntt::matrix_vector_ntt_into::<..> 2048 |
| sign_internal_65 | 139088 | 139088 | 3312 | api::sign_internal_65 3312 > sign::sign_internal::<..> 66784 > sign::sign_prepared_internal::<..> 66944 > ntt::matrix_vector_ntt_into::<..> 2048 |
| sign_internal_87 | 206864 | 206800 | 4640 | api::sign_internal_87 4640 > sign::sign_internal::<..> 105696 > sign::sign_prepared_internal::<..> 94592 > sampling::expand_mask::<..> 1872 > <..> 0 > keccak::keccak_f1600 0 |
| sign_internal_prepared_44 | 56064 | 56064 | 2432 | api::sign_internal_prepared_44 2432 > sign::sign_prepared_internal::<..> 51584 > ntt::matrix_vector_ntt_into::<..> 2048 |
| sign_internal_prepared_65 | 72304 | 72304 | 3312 | api::sign_internal_prepared_65 3312 > sign::sign_prepared_internal::<..> 66944 > ntt::matrix_vector_ntt_into::<..> 2048 |
| sign_internal_prepared_87 | 101168 | 101104 | 4640 | api::sign_internal_prepared_87 4640 > sign::sign_prepared_internal::<..> 94592 > sampling::expand_mask::<..> 1872 > <..> 0 > keccak::keccak_f1600 0 |
| sign_prepared_44 | 56576 | 56576 | 2944 | api::sign_prepared_44 2944 > sign::sign_prepared_internal::<..> 51584 > ntt::matrix_vector_ntt_into::<..> 2048 |
| sign_prepared_65 | 72816 | 72816 | 3824 | api::sign_prepared_65 3824 > sign::sign_prepared_internal::<..> 66944 > ntt::matrix_vector_ntt_into::<..> 2048 |
| sign_prepared_87 | 101680 | 101616 | 5152 | api::sign_prepared_87 5152 > sign::sign_prepared_internal::<..> 94592 > sampling::expand_mask::<..> 1872 > <..> 0 > keccak::keccak_f1600 0 |
| signing_key_44 | 58912 | 58848 | 28768 | api::signing_key_44 28768 > sign::prepare_sk_into::<..> 28800 > sampling::expand_a::<..> 1280 > keccak::keccak_f1600 0 |
| signing_key_65 | 97824 | 97760 | 48224 | api::signing_key_65 48224 > sign::prepare_sk_into::<..> 48256 > sampling::expand_a::<..> 1280 > keccak::keccak_f1600 0 |
| signing_key_87 | 163360 | 163296 | 80992 | api::signing_key_87 80992 > sign::prepare_sk_into::<..> 81024 > sampling::expand_a::<..> 1280 > keccak::keccak_f1600 0 |
| sk_is_well_formed_44 | 2112 | 2048 | 0 | api::sk_is_well_formed_44 0 > encode::sk_is_well_formed::<..> 0 > encode::eta_block_bad 2048 |
| sk_is_well_formed_65 | 2112 | 2048 | 0 | api::sk_is_well_formed_65 0 > encode::sk_is_well_formed::<..> 0 > encode::eta_block_bad 2048 |
| sk_is_well_formed_87 | 2112 | 2048 | 0 | api::sk_is_well_formed_87 0 > encode::sk_is_well_formed::<..> 0 > encode::eta_block_bad 2048 |
| verify_44 | 62048 | 61984 | 51616 | api::verify_44 51616 > encode::sig_decode::<..> 9344 > encode::unpack_signed 1024 |
| verify_65 | 88672 | 88608 | 75680 | api::verify_65 75680 > encode::sig_decode::<..> 11904 > encode::unpack_signed 1024 |
| verify_87 | 130656 | 130592 | 113056 | api::verify_87 113056 > encode::sig_decode::<..> 16512 > encode::unpack_signed 1024 |
| verify_internal_44 | 61760 | 61696 | 51328 | api::verify_internal_44 51328 > encode::sig_decode::<..> 9344 > encode::unpack_signed 1024 |
| verify_internal_65 | 88384 | 88320 | 75392 | api::verify_internal_65 75392 > encode::sig_decode::<..> 11904 > encode::unpack_signed 1024 |
| verify_internal_87 | 130368 | 130304 | 112768 | api::verify_internal_87 112768 > encode::sig_decode::<..> 16512 > encode::unpack_signed 1024 |
| verify_internal_prepared_44 | 30528 | 30464 | 20096 | api::verify_internal_prepared_44 20096 > encode::sig_decode::<..> 9344 > encode::unpack_signed 1024 |
| verify_internal_prepared_65 | 37696 | 37632 | 24704 | api::verify_internal_prepared_65 24704 > encode::sig_decode::<..> 11904 > encode::unpack_signed 1024 |
| verify_internal_prepared_87 | 48960 | 48896 | 31360 | api::verify_internal_prepared_87 31360 > encode::sig_decode::<..> 16512 > encode::unpack_signed 1024 |
| verify_prepared_44 | 30816 | 30752 | 20384 | api::verify_prepared_44 20384 > encode::sig_decode::<..> 9344 > encode::unpack_signed 1024 |
| verify_prepared_65 | 37984 | 37920 | 24992 | api::verify_prepared_65 24992 > encode::sig_decode::<..> 11904 > encode::unpack_signed 1024 |
| verify_prepared_87 | 49248 | 49184 | 31648 | api::verify_prepared_87 31648 > encode::sig_decode::<..> 16512 > encode::unpack_signed 1024 |
| verifying_key_44 | 48672 | 48608 | 43488 | api::verifying_key_44 43488 > encode::pk_decode::<..> 5120 |
| verifying_key_65 | 73248 | 73184 | 66016 | api::verifying_key_65 66016 > encode::pk_decode::<..> 7168 |
| verifying_key_87 | 109952 | 109888 | 100672 | api::verifying_key_87 100672 > encode::pk_decode::<..> 9216 |

Frames of at least 1024 bytes among functions reachable from the api roots:

| function | frame (bytes) |
|---|---|
| ml_dsa_lean::keygen::keygen_internal::<8, 7> | 114352 |
| ml_dsa_lean::keygen::pk_from_sk::<8, 7> | 114064 |
| ml_dsa_lean::api::verify_87 | 113056 |
| ml_dsa_lean::api::verify_internal_87 | 112768 |
| ml_dsa_lean::sign::sign_internal::<8, 7> | 105696 |
| ml_dsa_lean::api::verifying_key_87 | 100672 |
| ml_dsa_lean::sign::sign_prepared_internal::<8, 7> | 94592 |
| ml_dsa_lean::keygen::pk_from_sk::<6, 5> | 81024 |
| ml_dsa_lean::sign::prepare_sk_into::<8, 7> | 81024 |
| ml_dsa_lean::api::signing_key_87 | 80992 |
| ml_dsa_lean::api::verify_65 | 75680 |
| ml_dsa_lean::api::verify_internal_65 | 75392 |
| ml_dsa_lean::keygen::keygen_internal::<6, 5> | 75360 |
| ml_dsa_lean::sign::sign_prepared_internal::<6, 5> | 66944 |
| ml_dsa_lean::sign::sign_internal::<6, 5> | 66784 |
| ml_dsa_lean::api::verifying_key_65 | 66016 |
| ml_dsa_lean::api::verify_44 | 51616 |
| ml_dsa_lean::sign::sign_prepared_internal::<4, 4> | 51584 |
| ml_dsa_lean::keygen::pk_from_sk::<4, 4> | 51328 |
| ml_dsa_lean::api::verify_internal_44 | 51328 |
| ml_dsa_lean::sign::prepare_sk_into::<6, 5> | 48256 |
| ml_dsa_lean::api::signing_key_65 | 48224 |
| ml_dsa_lean::keygen::keygen_internal::<4, 4> | 47728 |
| ml_dsa_lean::api::verifying_key_44 | 43488 |
| ml_dsa_lean::sign::sign_internal::<4, 4> | 42208 |
| ml_dsa_lean::api::verify_prepared_87 | 31648 |
| ml_dsa_lean::api::verify_internal_prepared_87 | 31360 |
| ml_dsa_lean::sign::prepare_sk_into::<4, 4> | 28800 |
| ml_dsa_lean::api::signing_key_44 | 28768 |
| ml_dsa_lean::api::verify_prepared_65 | 24992 |
| ml_dsa_lean::api::verify_internal_prepared_65 | 24704 |
| ml_dsa_lean::keygen::vec_power2round::<8> | 20480 |
| ml_dsa_lean::api::verify_prepared_44 | 20384 |
| ml_dsa_lean::api::verify_internal_prepared_44 | 20096 |
| ml_dsa_lean::encode::sig_decode::<8, 7> | 16512 |
| ml_dsa_lean::sampling::expand_s::<8, 7> | 16464 |
| ml_dsa_lean::keygen::compute_t::<6, 5> | 14336 |
| ml_dsa_lean::sampling::expand_s::<6, 5> | 12368 |
| ml_dsa_lean::encode::sig_decode::<6, 5> | 11904 |
| ml_dsa_lean::keygen::compute_t::<8, 7> | 11264 |
| ml_dsa_lean::keygen::compute_t::<4, 4> | 10240 |
| ml_dsa_lean::encode::sig_decode::<4, 4> | 9344 |
| ml_dsa_lean::sampling::expand_s::<4, 4> | 9296 |
| ml_dsa_lean::encode::pk_decode::<8> | 9216 |
| ml_dsa_lean::api::keygen_87 | 7488 |
| ml_dsa_lean::encode::pk_decode::<6> | 7168 |
| ml_dsa_lean::api::keygen_65 | 5984 |
| ml_dsa_lean::api::sign_87 | 5152 |
| ml_dsa_lean::api::sign_prepared_87 | 5152 |
| ml_dsa_lean::encode::pk_decode::<4> | 5120 |
| ml_dsa_lean::api::sign_internal_prepared_87 | 4640 |
| ml_dsa_lean::api::sign_internal_87 | 4640 |
| ml_dsa_lean::api::keygen_44 | 3872 |
| ml_dsa_lean::api::sign_65 | 3824 |
| ml_dsa_lean::api::sign_prepared_65 | 3824 |
| ml_dsa_lean::api::sign_internal_prepared_65 | 3312 |
| ml_dsa_lean::api::sign_internal_65 | 3312 |
| ml_dsa_lean::api::sign_44 | 2944 |
| ml_dsa_lean::api::sign_prepared_44 | 2944 |
| ml_dsa_lean::api::pk_from_sk_87 | 2592 |
| ml_dsa_lean::api::sign_internal_prepared_44 | 2432 |
| ml_dsa_lean::api::sign_internal_44 | 2432 |
| ml_dsa_lean::encode::eta_block_bad | 2048 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<6, 5> | 2048 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<4, 4> | 2048 |
| ml_dsa_lean::api::pk_from_sk_65 | 1952 |
| ml_dsa_lean::sampling::expand_mask::<7> | 1872 |
| ml_dsa_lean::sampling::expand_mask::<5> | 1872 |
| ml_dsa_lean::sampling::expand_mask::<4> | 1872 |
| ml_dsa_lean::api::pk_from_sk_44 | 1312 |
| ml_dsa_lean::sampling::expand_a::<8, 7> | 1280 |
| ml_dsa_lean::sampling::expand_a::<6, 5> | 1280 |
| ml_dsa_lean::sampling::expand_a::<4, 4> | 1280 |
| ml_dsa_lean::encode::sk_encode::<8, 7> | 1024 |
| ml_dsa_lean::encode::sk_encode::<6, 5> | 1024 |
| ml_dsa_lean::encode::sk_encode::<4, 4> | 1024 |
| ml_dsa_lean::encode::sk_decode_into::<8, 7> | 1024 |
| ml_dsa_lean::encode::sk_decode_into::<6, 5> | 1024 |
| ml_dsa_lean::encode::sk_decode_into::<4, 4> | 1024 |
| ml_dsa_lean::encode::sig_encode::<8, 7> | 1024 |
| ml_dsa_lean::encode::sig_encode::<6, 5> | 1024 |
| ml_dsa_lean::encode::sig_encode::<4, 4> | 1024 |
| ml_dsa_lean::encode::unpack_signed | 1024 |
| ml_dsa_lean::verify::scale_vec_by_2d::<8> | 1024 |
| ml_dsa_lean::verify::scale_vec_by_2d::<6> | 1024 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<8> | 1024 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<7> | 1024 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<6> | 1024 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<5> | 1024 |
| ml_dsa_lean::ntt::scalar_vector_ntt_inverse_into::<4> | 1024 |

Reachable functions with no recorded frame size (counted as 0 plus call overhead): 0
Reachable functions containing indirect calls: 0
Reachable functions that call themselves directly: 0
Call-graph cycles found: 0
Functions reachable from the api roots: 117
