//! `ZEROIZE=1` only: probes of the `zeroize`-only sampling code (`sampling::expand_s_into`, the wipes of
//! `sampling::sample_in_ball`), of the wipe primitives those functions call (`Shake::wipe`, `Zeroize` on a byte array),
//! and of the whole KeyGen. The KeyGen `_into` functions are probed in `keygen::zeroize_probes`, where they are visible.
//!
//! The sampler probes enter with the input secret, as in KeyGen and Sign. Both samplers then branch on secret-derived
//! bytes (rejection sampling), and BINSEC stops a path at a secret-dependent branch, so these probes are expected to end
//! `insecure` before they reach the wipes at the end of each function. The direct probes of the wipe primitives below are
//! what gives the wipes a verdict; the results README says which of them the samplers call out of line.
use crate::rng::{PrivateRng, PublicRng};
use crate::{api, keccak, params, sampling};
use checkct_macros::checkct;
use core::hint::black_box;
use params::Params;
use zeroize::Zeroize;

type Vecn<const N: usize> = [[u32; 256]; N];

macro_rules! probe {
    ($name:ident, $body:expr) => {
        #[checkct]
        pub fn $name() {
            // Generated BINSEC scripts reference both RNG hooks.
            black_box(PublicRng.next_u32());
            black_box($body);
        }
    };
}

fn secret_bytes<const N: usize>() -> [u8; N] {
    let mut b = [0u8; N];
    PrivateRng.fill_bytes(&mut b);
    b
}

// ---------------------------------------------------------------------------------------------
// ExpandS as the zeroize build of KeyGen calls it, rho' secret. Expected insecure at the rejection branches of
// `rej_bounded_poly` (the `coeff_from_half_byte` tests, as for `extra.rs` `rej_bounded_poly_*`), before the wipe of the
// seed and of the sponge.
// ---------------------------------------------------------------------------------------------
fn expand_s_into_fn<const K: usize, const L: usize>(p: &Params) -> (Vecn<L>, Vecn<K>) {
    let rho = secret_bytes::<64>();
    let mut s1 = [[0u32; 256]; L];
    let mut s2 = [[0u32; 256]; K];
    sampling::expand_s_into::<K, L>(p, &rho, &mut s1, &mut s2);
    (s1, s2)
}
probe!(expand_s_into_44, expand_s_into_fn::<4, 4>(&params::ML_DSA_44));
probe!(expand_s_into_65, expand_s_into_fn::<6, 5>(&params::ML_DSA_65));
probe!(expand_s_into_87, expand_s_into_fn::<8, 7>(&params::ML_DSA_87));

// ---------------------------------------------------------------------------------------------
// SampleInBall with rho = c-tilde secret: in Sign, c-tilde is a function of the secret y and is public only once the attempt
// is accepted and the signature is released; a rejected attempt's c-tilde is never published. So the input is secret here,
// for the c-tilde length of each parameter set. Expected insecure: the accept test of the rejection loop
// (`while j > i`) branches on SHAKE output; the leak list is the record (the swap `c[i] = c[jj]; c[jj] = ...` indexes
// memory by that output too, if BINSEC gets that far).
// ---------------------------------------------------------------------------------------------
fn sample_in_ball_fn(p: &Params) -> [u32; 256] {
    let rho = secret_bytes::<64>();
    sampling::sample_in_ball(p, &rho[..p.c_tilde_len])
}
probe!(sample_in_ball_44, sample_in_ball_fn(&params::ML_DSA_44));
probe!(sample_in_ball_65, sample_in_ball_fn(&params::ML_DSA_65));
probe!(sample_in_ball_87, sample_in_ball_fn(&params::ML_DSA_87));

// ---------------------------------------------------------------------------------------------
// The wipe primitives on secret data: `Shake::wipe` on a SHAKE256 sponge that absorbed a secret seed and was squeezed
// (what `sample_in_ball` and `rej_bounded_poly` do after their loops), and `Zeroize` on the byte arrays those functions
// wipe (`[u8; 8]`, the sign bits of `sample_in_ball`; `[u8; 66]`, the seed of `expand_s_into`). Expected secure.
// ---------------------------------------------------------------------------------------------
fn shake_wipe_fn() -> (keccak::Shake, [u8; 8]) {
    let seed = secret_bytes::<66>();
    let mut h = keccak::Shake::shake256();
    h.absorb(&seed);
    h.finalize();
    let mut out = [0u8; 8];
    h.squeeze(&mut out);
    h.wipe();
    (h, out)
}
probe!(shake_wipe, shake_wipe_fn());

fn wipe_bytes<const N: usize>() -> [u8; N] {
    let mut b = secret_bytes::<N>();
    b.zeroize();
    b
}
probe!(zeroize_u8_8, wipe_bytes::<8>());
probe!(zeroize_u8_66, wipe_bytes::<66>());

// ---------------------------------------------------------------------------------------------
// Whole KeyGen for ML-DSA-44 (zeroize build), xi secret. Not part of a cell run (`whole_`; EXCLUDE='census_sign|whole_').
// rho, rho' and K are all derived from xi inside `keygen_internal`, so rho is secret to BINSEC although it is public by
// design (it is in pk): this is expected to end insecure at the first rejection test of ExpandA, long before the
// zeroize-only steps (ExpandS, `compute_t_into`, `vec_power2round_into`). It records where the analysis stops.
// ---------------------------------------------------------------------------------------------
probe!(whole_keygen_44, api::keygen_44(&secret_bytes::<32>()));
