//! `ZEROIZE=1` only: probes of the `zeroize`-only KeyGen functions of `src/keygen.rs` (`compute_t_into`,
//! `vec_power2round_into`) and of the whole `pk_from_sk`. This module is a child of the driver's `keygen` module, which in
//! a zeroize build is src/keygen.rs itself (copied by build.rs, see main.rs), so the probes call the private functions
//! that `keygen_internal` and `pk_check` call, not copies of them (`extra.rs` `compute_t` and `vec_power2round` are copies
//! of the default-build functions). Every input is secret unless a comment says it is public, as in `extra.rs`: A-hat is
//! public (derived from the public rho), s1, s2 and t are secret.
use super::{compute_t_into, pk_from_sk, vec_power2round_into};
use crate::probes::secret_vec;
use crate::rng::{PrivateRng, PublicRng};
use crate::{encode, field, params};
use checkct_macros::checkct;
use core::hint::black_box;
use params::Params;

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

/// A public NTT-domain polynomial (a coefficient of A-hat). The same as `extra.rs` `public_poly` (private there).
fn public_poly() -> [u32; 256] {
    let mut p = [0u32; 256];
    let mut i = 0;
    while i < 256 {
        p[i] = PublicRng.next_u32() % field::Q;
        i += 1;
    }
    p
}

fn public_matrix<const K: usize, const L: usize>() -> [[[u32; 256]; L]; K] {
    let mut a = [[[0u32; 256]; L]; K];
    let mut r = 0;
    while r < K {
        let mut s = 0;
        while s < L {
            a[r][s] = public_poly();
            s += 1;
        }
        r += 1;
    }
    a
}

// ---------------------------------------------------------------------------------------------
// Step 5 of Algorithm 6 as the zeroize build computes it: t = NTT^-1(A-hat o NTT(s1)) + s2 into `t`, with the wipes of
// NTT(s1) and A-hat o NTT(s1). The same inputs as `extra.rs` `compute_t_*`, except that s1 goes in before the NTT
// (`compute_t_into` does the NTT itself; `compute_t` takes NTT(s1)).
// ---------------------------------------------------------------------------------------------
fn compute_t_into_fn<const K: usize, const L: usize>() -> Vecn<K> {
    let a_hat = public_matrix::<K, L>();
    let s1: Vecn<L> = secret_vec();
    let s2: Vecn<K> = secret_vec();
    let mut t = [[0u32; 256]; K];
    compute_t_into::<K, L>(&a_hat, &s1, &s2, &mut t);
    t
}
probe!(compute_t_into_1x1, compute_t_into_fn::<1, 1>());
probe!(compute_t_into_44, compute_t_into_fn::<4, 4>());
probe!(compute_t_into_65, compute_t_into_fn::<6, 5>());
probe!(compute_t_into_87, compute_t_into_fn::<8, 7>());

// Step 6: Power2Round on every entry of a secret t, written into t1 and t0.
fn vec_power2round_into_fn<const K: usize>() -> (Vecn<K>, Vecn<K>) {
    let t: Vecn<K> = secret_vec();
    let mut t1 = [[0u32; 256]; K];
    let mut t0 = [[0u32; 256]; K];
    vec_power2round_into::<K>(&t, &mut t1, &mut t0);
    (t1, t0)
}
probe!(vec_power2round_into_44, vec_power2round_into_fn::<4>());
probe!(vec_power2round_into_65, vec_power2round_into_fn::<6>());
probe!(vec_power2round_into_87, vec_power2round_into_fn::<8>());

// ---------------------------------------------------------------------------------------------
// Whole-function probes of `keygen::pk_from_sk` (zeroize build: `sk_decode_into`, `compute_t_into`,
// `vec_power2round_into`, the wipes of `pk_check` and `wipe_decoded`). Not part of a cell run: it runs alone in its own
// container (`whole_` in the name; leave it out of a parallel run with EXCLUDE='census_sign|whole_').
//
// The key: rho (0..32) and tr (64..128) are fixed public constants (`black_box`ed, as in `prepared.rs`, so ExpandA is a
// concrete computation and is not folded away at build time); K (32..64), s1, s2 and t0 are secret. s1 and s2 are packed
// from secret values in [0, 2 eta], which is exactly the set `sk_is_well_formed` accepts (the packed value is eta - s for
// a coefficient s in [-eta, eta]), so the range check is true for every secret value and its early return is not taken.
// Arbitrary secret bytes would make that return a secret-dependent branch (its outcome is the caller's to see, but
// BINSEC would stop there). t0 is arbitrary secret bytes: every 13-bit value decodes. The key is not consistent (t0 and tr
// are not those of s1, s2), so the result is false, but the analysis covers every secret value and so both outcomes of
// the comparisons. `keygen::pk_from_sk` is called rather than `api::pk_from_sk_44`, whose `if` on the result is one
// more branch on a secret-derived bit whose outcome is public by design. Expected: secure, unless the compiler turns
// `t0_same && tr_same` (keygen.rs, end of `pk_check`) into a branch, which is such a public-outcome branch.
// ---------------------------------------------------------------------------------------------
fn well_formed_sk<const K: usize, const L: usize, const N: usize>(p: &Params) -> [u8; N] {
    let mut sk = [0u8; N];
    let mut i = 0;
    while i < 32 {
        sk[i] = black_box(0x42u8 ^ (i as u8)); // rho
        i += 1;
    }
    PrivateRng.fill_bytes(&mut sk[32..64]); // K
    let mut i = 64;
    while i < 128 {
        sk[i] = black_box(0x9du8 ^ (i as u8)); // tr
        i += 1;
    }
    let n = 32 * p.eta_bits;
    let mut o = 128;
    let mut r = 0;
    while r < L + K {
        let mut b = [0u8; 256];
        PrivateRng.fill_bytes(&mut b);
        let mut w = [0u32; 256];
        let mut j = 0;
        while j < 256 {
            // (b * (2 eta + 1)) >> 8 for a secret byte b: a value in [0, 2 eta], no branch, no overflow (at most 255 * 9)
            w[j] = ((b[j] as u32) * (2 * p.eta + 1)) >> 8;
            j += 1;
        }
        encode::bit_pack(&w, p.eta_bits, &mut sk[o..o + n]);
        o += n;
        r += 1;
    }
    PrivateRng.fill_bytes(&mut sk[o..]); // t0
    sk
}

fn whole_pk_from_sk_fn<const K: usize, const L: usize, const N: usize, const PK: usize>(p: &Params) -> (bool, [u8; PK]) {
    let sk = well_formed_sk::<K, L, N>(p);
    let mut pk = [0u8; PK];
    let ok = pk_from_sk::<K, L>(p, &sk, &mut pk);
    (ok, pk)
}
probe!(whole_pk_from_sk_44, whole_pk_from_sk_fn::<4, 4, 2560, 1312>(&params::ML_DSA_44));
probe!(whole_pk_from_sk_65, whole_pk_from_sk_fn::<6, 5, 4032, 1952>(&params::ML_DSA_65));
probe!(whole_pk_from_sk_87, whole_pk_from_sk_fn::<8, 7, 4896, 2592>(&params::ML_DSA_87));
