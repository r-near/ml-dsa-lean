| root | worst case (bytes) | without panic paths (bytes) | own frame | chain (frame sizes, outermost first) |
|---|---|---|---|---|
| keygen_44 | 55088 | 55088 | 42736 | api::keygen_44 42728 > keygen::vec_power2round::<..> 12344 |
| keygen_65 | 96112 | 96112 | 79664 | api::keygen_65 79656 > keygen::vec_power2round::<..> 16440 |
| keygen_87 | 144896 | 144520 | 133136 | api::keygen_87 133128 > keygen::compute_t::<..> 11368 > ntt::ntt_inverse_body_mut 0 |
| pk_from_sk_44 | 56240 | 56240 | 43888 | api::pk_from_sk_44 43880 > keygen::vec_power2round::<..> 12344 |
| pk_from_sk_65 | 86960 | 86960 | 70512 | api::pk_from_sk_65 70504 > keygen::vec_power2round::<..> 16440 |
| pk_from_sk_87 | 139216 | 138840 | 127456 | api::pk_from_sk_87 127448 > keygen::compute_t::<..> 11368 > ntt::ntt_inverse_body_mut 0 |
| verify_44 | 64224 | 62960 | 53568 | api::verify_44 53560 > encode::sig_decode::<..> 9384 |
| verify_65 | 90896 | 89632 | 77664 | api::verify_65 77656 > encode::sig_decode::<..> 11960 |
| verify_87 | 131856 | 130592 | 114016 | api::verify_87 114008 > encode::sig_decode::<..> 16568 |
| verify_internal_44 | 63936 | 62672 | 53280 | api::verify_internal_44 53272 > encode::sig_decode::<..> 9384 |
| verify_internal_65 | 90608 | 89344 | 77376 | api::verify_internal_65 77368 > encode::sig_decode::<..> 11960 |
| verify_internal_87 | 131568 | 130304 | 113728 | api::verify_internal_87 113720 > encode::sig_decode::<..> 16568 |
| verify_internal_prepared_44 | 30848 | 29584 | 20192 | api::verify_internal_prepared_44 20184 > encode::sig_decode::<..> 9384 |
| verify_internal_prepared_65 | 38032 | 36768 | 24800 | api::verify_internal_prepared_65 24792 > encode::sig_decode::<..> 11960 |
| verify_internal_prepared_87 | 49296 | 48032 | 31456 | api::verify_internal_prepared_87 31448 > encode::sig_decode::<..> 16568 |
| verify_prepared_44 | 31136 | 29872 | 20480 | api::verify_prepared_44 20472 > encode::sig_decode::<..> 9384 |
| verify_prepared_65 | 38320 | 37056 | 25088 | api::verify_prepared_65 25080 > encode::sig_decode::<..> 11960 |
| verify_prepared_87 | 49584 | 48320 | 31744 | api::verify_prepared_87 31736 > encode::sig_decode::<..> 16568 |
| verifying_key_44 | 49552 | 49552 | 44384 | api::verifying_key_44 44376 > encode::pk_decode::<..> 5160 |
| verifying_key_65 | 74128 | 74128 | 66912 | api::verifying_key_65 66904 > encode::pk_decode::<..> 7208 |
| verifying_key_87 | 102816 | 101728 | 101536 | api::verifying_key_87 101528 > verify::scale_vec_by_2d::<..> 184 |

Frames of at least 1024 bytes among functions reachable from the api roots:

| function | frame (bytes) |
|---|---|
| ml_dsa_lean::api::keygen_87 | 133128 |
| ml_dsa_lean::api::pk_from_sk_87 | 127448 |
| ml_dsa_lean::api::verify_87 | 114008 |
| ml_dsa_lean::api::verify_internal_87 | 113720 |
| ml_dsa_lean::api::verifying_key_87 | 101528 |
| ml_dsa_lean::api::keygen_65 | 79656 |
| ml_dsa_lean::api::verify_65 | 77656 |
| ml_dsa_lean::api::verify_internal_65 | 77368 |
| ml_dsa_lean::api::pk_from_sk_65 | 70504 |
| ml_dsa_lean::api::verifying_key_65 | 66904 |
| ml_dsa_lean::api::verify_44 | 53560 |
| ml_dsa_lean::api::verify_internal_44 | 53272 |
| ml_dsa_lean::api::verifying_key_44 | 44376 |
| ml_dsa_lean::api::pk_from_sk_44 | 43880 |
| ml_dsa_lean::api::keygen_44 | 42728 |
| ml_dsa_lean::api::verify_prepared_87 | 31736 |
| ml_dsa_lean::api::verify_internal_prepared_87 | 31448 |
| ml_dsa_lean::api::verify_prepared_65 | 25080 |
| ml_dsa_lean::api::verify_internal_prepared_65 | 24792 |
| ml_dsa_lean::api::verify_prepared_44 | 20472 |
| ml_dsa_lean::api::verify_internal_prepared_44 | 20184 |
| ml_dsa_lean::encode::sig_decode::<8, 7> | 16568 |
| ml_dsa_lean::keygen::vec_power2round::<6> | 16440 |
| ml_dsa_lean::keygen::vec_power2round::<4> | 12344 |
| ml_dsa_lean::encode::sig_decode::<6, 5> | 11960 |
| ml_dsa_lean::keygen::compute_t::<8, 7> | 11368 |
| ml_dsa_lean::sampling::expand_a_hat_into::<6, 5> | 10504 |
| ml_dsa_lean::sampling::expand_a_hat_into::<8, 7> | 10488 |
| ml_dsa_lean::sampling::expand_a_hat_into::<4, 4> | 10456 |
| ml_dsa_lean::encode::sig_decode::<4, 4> | 9384 |
| ml_dsa_lean::keygen::compute_t::<6, 5> | 9288 |
| ml_dsa_lean::keygen::compute_t::<4, 4> | 7240 |
| ml_dsa_lean::encode::pk_decode::<6> | 7208 |
| ml_dsa_lean::encode::pk_decode::<4> | 5160 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<6, 5> | 2120 |
| ml_dsa_lean::ntt::matrix_vector_ntt_into::<4, 4> | 2120 |
| ml_dsa_lean::encode::sk_decode_into::<8, 7> | 1080 |
| ml_dsa_lean::encode::sk_decode_into::<6, 5> | 1048 |
| ml_dsa_lean::encode::sk_decode_into::<4, 4> | 1048 |

Reachable functions with no recorded frame size (counted as 0 plus call overhead): 2
  .plt
  _Unwind_Resume@plt
Reachable functions containing indirect calls: 41
  <std::sys::stdio::unix::Stderr as core::io::write::Write>::write_fmt
  <std::sys::sync::mutex::futex::Mutex>::lock_contended
  <std::sys::sync::rwlock::futex::RwLock>::read_contended
  core::fmt::write
  ml_dsa_lean::api::keygen_44
  ... (36 more)
Reachable functions that call themselves directly: 0
Call-graph cycles found: 4
  core::panicking::panic_nounwind_fmt
  __rustc::rust_begin_unwind
  std::panic::get_backtrace_style
  core::panicking::panic_fmt
Functions reachable from the api roots: 91
