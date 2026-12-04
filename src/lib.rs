//! Proof-first ML-DSA (FIPS 204).
//!
//! Every function named `alg_NN_*` or documented "Algorithm NN" follows the numbered algorithm of
//! FIPS 204 step for step. The core uses plain `u32` coefficient arrays, `while` loops (no `for`/ranges) and
//! free functions only: no iterator adapters, closures, operator-trait impls, `hybrid-array` or
//! `module-lattice`. Parameter sets are a `Params` value plus `K`/`L` const generics.
#![no_std]
// The crate has no `unsafe` and detects nothing at run time. A build that wants AVX2 code says so at compile time
// (`-C target-feature=+avx2`, `-C target-cpu=x86-64-v3`); the Cargo feature `avx2` is a deprecated no-op.
#![forbid(unsafe_code)]
#![allow(clippy::many_single_char_names, clippy::needless_range_loop)]

// Only `api` is public. The other modules hold panicking internals (`sign::sign_internal` and
// `keygen::keygen_internal` index slices of the wrong length, `verify::verify_internal` indexes by K/L), so
// they are crate-private unless the `internals` feature (tests, fuzzing) is on.
//
// With the `zeroize` feature, `api` is `api_cleared.rs` instead: the same items, with each of the 24 functions that
// handle secret data wrapped so that the stack region the call used is cleared after it returns, and `api.rs` is the
// private module `api_raw` behind it. The default build sees only `pub mod api` = `api.rs`.
#[cfg(not(feature = "zeroize"))]
pub mod api;
#[cfg(feature = "zeroize")]
#[path = "api.rs"]
// The key types' docs in api.rs link to the functions by name, which here resolve to the private originals.
#[allow(rustdoc::private_intra_doc_links)]
mod api_raw;
#[cfg(feature = "zeroize")]
#[path = "api_cleared.rs"]
pub mod api;

// The wipes of the `zeroize` feature (an extracted assignment of zeros, then zeroize's volatile writes outside the extraction).
#[cfg(feature = "zeroize")]
mod wipe;

#[cfg(feature = "internals")]
pub mod encode;
#[cfg(not(feature = "internals"))]
mod encode;
#[cfg(feature = "internals")]
pub mod field;
#[cfg(not(feature = "internals"))]
mod field;
#[cfg(feature = "internals")]
pub mod keccak;
#[cfg(not(feature = "internals"))]
mod keccak;
#[cfg(feature = "internals")]
pub mod keccak4;
#[cfg(not(feature = "internals"))]
mod keccak4;
#[cfg(feature = "internals")]
pub mod keygen;
#[cfg(not(feature = "internals"))]
mod keygen;
#[cfg(feature = "internals")]
pub mod ntt;
#[cfg(not(feature = "internals"))]
mod ntt;
#[cfg(feature = "internals")]
pub mod params;
// `params::sk_len` is used only by tests and fuzzing; no other dead code is silenced.
#[cfg_attr(not(feature = "internals"), allow(dead_code))]
#[cfg(not(feature = "internals"))]
mod params;
#[cfg(feature = "internals")]
pub mod rounding;
#[cfg(not(feature = "internals"))]
mod rounding;
#[cfg(feature = "internals")]
pub mod sampling;
#[cfg(not(feature = "internals"))]
mod sampling;
#[cfg(feature = "internals")]
pub mod sign;
#[cfg(not(feature = "internals"))]
mod sign;
#[cfg(feature = "internals")]
pub mod verify;
#[cfg(feature = "internals")]
pub mod verify_arith;
#[cfg(not(feature = "internals"))]
mod verify_arith;
#[cfg(not(feature = "internals"))]
mod verify;
