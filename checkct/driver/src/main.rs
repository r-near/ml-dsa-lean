// SPDX-License-Identifier: Apache-2.0 OR MIT
// Copyright (c) 2024-2026 RustCrypto Developers
// Adapted from the constant-time harness in RustCrypto's ml-dsa crate (github.com/RustCrypto/signatures, ml-dsa/checkct,
// rev a3690c4, licensed Apache-2.0 OR MIT): the driver crate layout and the `#[path]` inclusion of the production
// modules, with this crate's modules and probes in place of upstream's.

#![no_std]
#![no_main]

// Compile the production modules directly (no public testing API needed). Same approach as the
// RustCrypto ml-dsa checkct driver.
#[allow(dead_code)]
#[path = "../../../src/params.rs"]
mod params;
#[allow(dead_code)]
#[path = "../../../src/field.rs"]
mod field;
#[allow(dead_code)]
#[path = "../../../src/rounding.rs"]
mod rounding;
#[allow(dead_code)]
#[path = "../../../src/ntt.rs"]
mod ntt;
#[allow(dead_code)]
#[path = "../../../src/keccak.rs"]
mod keccak;
// The 4-way Keccak of the fast verify (plain Rust, no `unsafe`; the AVX2 code of a `+avx2` build is the compiler's output).
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../../src/keccak4.rs"]
mod keccak4;
#[allow(dead_code)]
#[path = "../../../src/encode.rs"]
mod encode;
#[allow(dead_code)]
#[path = "../../../src/sampling.rs"]
mod sampling;
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../../src/sign.rs"]
mod sign;
#[cfg(not(feature = "zeroize"))]
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../../src/keygen.rs"]
mod keygen;
// ZEROIZE=1 builds only: the same file, copied by build.rs with its `//!` lines made plain comments (`include!` takes no
// inner attributes), so that the probes of the `zeroize`-only `_into` functions can be a child module and call them.
#[cfg(feature = "zeroize")]
#[allow(dead_code, unexpected_cfgs)]
mod keygen {
    include!(concat!(env!("OUT_DIR"), "/keygen.rs"));
    mod zeroize_probes;
}
// The verify-only arithmetic that `verify.rs` calls (public data only; the probes never reach it).
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../../src/verify_arith.rs"]
mod verify_arith;
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../../src/verify.rs"]
mod verify;
// The public API, so that the probes enter through the same functions callers use.
#[cfg(not(feature = "zeroize"))]
#[allow(dead_code)]
#[path = "../../../src/api.rs"]
mod api;
// ZEROIZE=1 builds only: the modules as src/lib.rs declares them with the feature. `api` is then src/api_cleared.rs (each
// of the 24 secret-handling functions an `#[inline(always)]` wrapper that calls src/api.rs's function, here `api_raw`, through
// an `#[inline(never)]` shim and then `zeroize::zeroize_stack`), so the probes that enter through `api::` analyze the
// stack-clearing wrapper the crate ships; and `wipe` holds the wipes the other modules call.
#[cfg(feature = "zeroize")]
#[allow(dead_code)]
#[path = "../../../src/api.rs"]
mod api_raw;
#[cfg(feature = "zeroize")]
#[allow(dead_code)]
#[path = "../../../src/api_cleared.rs"]
mod api;
#[cfg(feature = "zeroize")]
#[allow(dead_code)]
#[path = "../../../src/wipe.rs"]
mod wipe;

mod extra;
#[cfg(feature = "experiments")]
mod experiments;
mod prepared;
mod probes;
mod rng;
mod signing;
mod split;
#[cfg(feature = "zeroize")]
mod zeroize_probes;

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    panic!()
}

#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    __checkct_panic()
}

/// The analysis of a path stops when it reaches this function.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn __checkct_panic() -> ! {
    loop {}
}
