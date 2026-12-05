//! C entry points of the vendored mldsa-native v2.1.0 builds (build.rs, csrc/xb_wrap.inc). Every call takes the level
//! (44, 65 or 87) and returns 0 on success. `keypair_internal` is FIPS 204 Algorithm 6 from a 32-byte seed; `signature`
//! and `verify` are the external interface (with ctx), and `signature` reads its 32 random bytes from `rnd`.
use std::os::raw::c_int;

macro_rules! externs {
    ($m:ident, $kp:ident, $sg:ident, $vf:ident) => {
        pub mod $m {
            use super::c_int;
            unsafe extern "C" {
                pub fn $kp(lvl: c_int, pk: *mut u8, sk: *mut u8, seed: *const u8) -> c_int;
                pub fn $sg(
                    lvl: c_int,
                    sig: *mut u8,
                    m: *const u8,
                    mlen: usize,
                    ctx: *const u8,
                    ctxlen: usize,
                    rnd: *const u8,
                    sk: *const u8,
                ) -> c_int;
                pub fn $vf(lvl: c_int, sig: *const u8, m: *const u8, mlen: usize, ctx: *const u8, ctxlen: usize, pk: *const u8) -> c_int;
            }
            pub fn keygen(lvl: c_int, pk: &mut [u8], sk: &mut [u8], seed: &[u8; 32]) -> c_int {
                unsafe { $kp(lvl, pk.as_mut_ptr(), sk.as_mut_ptr(), seed.as_ptr()) }
            }
            pub fn sign(lvl: c_int, sig: &mut [u8], m: &[u8], ctx: &[u8], rnd: &[u8; 32], sk: &[u8]) -> c_int {
                unsafe { $sg(lvl, sig.as_mut_ptr(), m.as_ptr(), m.len(), ctx.as_ptr(), ctx.len(), rnd.as_ptr(), sk.as_ptr()) }
            }
            pub fn verify(lvl: c_int, sig: &[u8], m: &[u8], ctx: &[u8], pk: &[u8]) -> c_int {
                unsafe { $vf(lvl, sig.as_ptr(), m.as_ptr(), m.len(), ctx.as_ptr(), ctx.len(), pk.as_ptr()) }
            }
        }
    };
}
externs!(portable, xb_p_keypair_internal, xb_p_signature, xb_p_verify);
#[cfg(xb_mn_avx2)]
externs!(avx2, xb_a_keypair_internal, xb_a_signature, xb_a_verify);
#[cfg(xb_mn_neon)]
externs!(neon, xb_n_keypair_internal, xb_n_signature, xb_n_verify);
