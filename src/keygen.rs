//! Algorithm 6 ML-DSA.KeyGen_internal(ξ). Step numbers refer to FIPS 204.

use crate::encode::{SecretKey, pk_encode, sk_decode_into, sk_encode, sk_is_well_formed};
use crate::keccak::Shake;
use crate::ntt::{add_poly, matrix_vector_ntt, ntt_inverse};
#[cfg(not(feature = "zeroize"))]
use crate::ntt::ntt_vec;
#[cfg(feature = "zeroize")]
use crate::ntt::{matrix_vector_ntt_into, ntt_inverse_in_place, ntt_vec_into};
use crate::params::Params;
use crate::rounding::poly_power2round;
use crate::sampling::expand_a_hat_into;
#[cfg(not(feature = "zeroize"))]
use crate::sampling::expand_s;
#[cfg(feature = "zeroize")]
use crate::sampling::expand_s_into;
use crate::verify::prefix_eq;
#[cfg(feature = "zeroize")]
use crate::wipe::{wipe_bytes, wipe_poly, wipe_vec};

/// Power2Round applied to every entry of t: returns (t1, t0). With the `zeroize` feature the callers use
/// `vec_power2round_into` instead, so that t0 is never returned by value.
#[allow(clippy::type_complexity)]
#[cfg_attr(feature = "zeroize", allow(dead_code))]
fn vec_power2round<const K: usize>(t: &[[u32; 256]; K]) -> ([[u32; 256]; K], [[u32; 256]; K]) {
    let mut t1 = [[0u32; 256]; K];
    let mut t0 = [[0u32; 256]; K];
    let mut i = 0;
    while i < K {
        let (a, b) = poly_power2round(&t[i]);
        t1[i] = a;
        t0[i] = b;
        i += 1;
    }
    (t1, t0)
}

/// `vec_power2round` writing into `t1` and `t0` (zeroed first, then every entry is overwritten, so their previous
/// contents do not matter). Only compiled with the `zeroize` feature: each row goes through `poly_power2round_into`, so no
/// row of t0 is a by-value result. The same steps as `vec_power2round` (`lean/ProofsZ/Into.lean` proves the two equal).
#[cfg(feature = "zeroize")]
fn vec_power2round_into<const K: usize>(t: &[[u32; 256]; K], t1: &mut [[u32; 256]; K], t0: &mut [[u32; 256]; K]) {
    *t1 = [[0u32; 256]; K];
    *t0 = [[0u32; 256]; K];
    let mut i = 0;
    while i < K {
        crate::rounding::poly_power2round_into(&t[i], &mut t1[i], &mut t0[i]);
        i += 1;
    }
}

/// t ← NTT⁻¹(Â ∘ ŝ1) + s2, entry-wise. With the `zeroize` feature the callers use `compute_t_into` instead.
#[cfg_attr(feature = "zeroize", allow(dead_code))]
fn compute_t<const K: usize, const L: usize>(
    a_hat: &[[[u32; 256]; L]; K],
    s1_hat: &[[u32; 256]; L],
    s2: &[[u32; 256]; K],
) -> [[u32; 256]; K] {
    let prod = matrix_vector_ntt::<K, L>(a_hat, s1_hat);
    let mut t = [[0u32; 256]; K];
    let mut i = 0;
    while i < K {
        t[i] = add_poly(&ntt_inverse(&prod[i]), &s2[i]);
        i += 1;
    }
    t
}

/// t ← NTT⁻¹(Â ∘ NTT(s1)) + s2 written into `t` (zeroed first, then every entry is overwritten), for the `zeroize` build.
/// The same computation as `compute_t` on `NTT(s1)` (`lean/ProofsZ/Into.lean` proves the two equal), but no secret
/// intermediate is a by-value result: NTT(s1) and Â ∘ NTT(s1) are built in locals of this frame by the `_into` variants,
/// NTT⁻¹ runs in place on a local copy of each row, the sum is written into `t` (`add_poly_into`), and the locals are
/// wiped. Â ∘ NTT(s1) left on a dead stack gives s1 to anyone with the public Â, so this matters.
#[cfg(feature = "zeroize")]
fn compute_t_into<const K: usize, const L: usize>(
    a_hat: &[[[u32; 256]; L]; K],
    s1: &[[u32; 256]; L],
    s2: &[[u32; 256]; K],
    t: &mut [[u32; 256]; K],
) {
    let mut s1_hat = [[0u32; 256]; L];
    ntt_vec_into::<L>(s1, &mut s1_hat);
    let mut prod = [[0u32; 256]; K];
    matrix_vector_ntt_into::<K, L>(a_hat, &s1_hat, &mut prod);
    wipe_vec(&mut s1_hat);
    *t = [[0u32; 256]; K];
    let mut i = 0;
    while i < K {
        let mut r = prod[i];
        ntt_inverse_in_place(&mut r);
        add_poly_into(&r, &s2[i], &mut t[i]);
        wipe_poly(&mut r);
        i += 1;
    }
    wipe_vec(&mut prod);
}

/// Zeroizes the secret temporaries of `keygen_internal`: the SHAKE output holding ρ′ and K, ρ′, K, s1, s2
/// t0 and t. Only compiled with the `zeroize` feature. The zeroize build differs from the default one by the call to this
/// function, which runs after pk and sk are written, by `Shake::wipe` on the sponge that absorbed ξ, by the wipes inside
/// `sk_encode`, and by computing s1, s2, t, t1 and t0 with `expand_s_into`, `compute_t_into` and `vec_power2round_into`
/// (the same arithmetic, with no secret by-value result); `lean/ProofsZ` proves the two builds' functions equal. Not wiped:
/// one copy of K and other copies the compiler makes (`tests/zeroize.rs` finds K; the secret-key array returned by
/// `api::keygen_*` is the caller's).
#[cfg(feature = "zeroize")]
fn wipe_keygen<const K: usize, const L: usize>(
    expanded: &mut [u8; 128],
    rho_prime: &mut [u8; 64],
    key: &mut [u8; 32],
    s1: &mut [[u32; 256]; L],
    s2: &mut [[u32; 256]; K],
    t0: &mut [[u32; 256]; K],
    t: &mut [[u32; 256]; K],
) {
    wipe_bytes(expanded);
    wipe_bytes(rho_prime);
    wipe_bytes(key);
    wipe_vec(s1);
    wipe_vec(s2);
    wipe_vec(t0);
    wipe_vec(t);
}

/// `ntt::add_poly` written into `out` (zeroed first, then every coefficient is overwritten): out ← a + b entry-wise.
/// Only compiled with the `zeroize` feature, for `compute_t_into`, so that the sum (a row of t) is not a by-value result.
#[cfg(feature = "zeroize")]
fn add_poly_into(a: &[u32; 256], b: &[u32; 256], out: &mut [u32; 256]) {
    *out = [0u32; 256];
    let mut i = 0;
    while i < 256 {
        out[i] = crate::field::add(a[i], b[i]);
        i += 1;
    }
}

/// Algorithm 6 ML-DSA.KeyGen_internal(ξ). Writes pk (32 + 320·K bytes) and sk (`sk_len(p)` bytes).
pub fn keygen_internal<const K: usize, const L: usize>(p: &Params, xi: &[u8; 32], pk: &mut [u8], sk: &mut [u8]) {
    // 1: (ρ, ρ′, K) ← H(ξ ‖ IntegerToBytes(k, 1) ‖ IntegerToBytes(ℓ, 1), 128)
    let kl = [K as u8, L as u8];
    let mut h = Shake::shake256();
    h.absorb(xi);
    h.absorb(&kl);
    h.finalize();
    let mut expanded = [0u8; 128];
    h.squeeze(&mut expanded);
    // The sponge absorbed ξ and holds (ρ, ρ′, K).
    #[cfg(feature = "zeroize")]
    h.wipe();
    let mut rho = [0u8; 32];
    let mut rho_prime = [0u8; 64];
    let mut key = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        rho[i] = expanded[i];
        key[i] = expanded[96 + i];
        i += 1;
    }
    let mut i = 0;
    while i < 64 {
        rho_prime[i] = expanded[32 + i];
        i += 1;
    }
    // 3: Â ← ExpandA(ρ), four entries per pass of the 4-way Keccak (`expand_a_hat_into`, proved equal to `expand_a`),
    // written into `a_hat` (a by-value result would be a second Â-sized temporary on this frame)
    let mut a_hat = [[[0u32; 256]; L]; K];
    expand_a_hat_into::<K, L>(&rho, &mut a_hat);
    // 4: (s1, s2) ← ExpandS(ρ′)
    #[cfg(not(feature = "zeroize"))]
    let (s1, s2) = expand_s::<K, L>(p, &rho_prime);
    #[cfg(feature = "zeroize")]
    let mut s1 = [[0u32; 256]; L];
    #[cfg(feature = "zeroize")]
    let mut s2 = [[0u32; 256]; K];
    #[cfg(feature = "zeroize")]
    expand_s_into::<K, L>(p, &rho_prime, &mut s1, &mut s2);
    // 5: t ← NTT⁻¹(Â ∘ NTT(s1)) + s2
    #[cfg(not(feature = "zeroize"))]
    let t = compute_t::<K, L>(&a_hat, &ntt_vec::<L>(&s1), &s2);
    #[cfg(feature = "zeroize")]
    let mut t = [[0u32; 256]; K];
    #[cfg(feature = "zeroize")]
    compute_t_into::<K, L>(&a_hat, &s1, &s2, &mut t);
    // 6: (t1, t0) ← Power2Round(t)
    #[cfg(not(feature = "zeroize"))]
    let (t1, t0) = vec_power2round::<K>(&t);
    #[cfg(feature = "zeroize")]
    let mut t1 = [[0u32; 256]; K];
    #[cfg(feature = "zeroize")]
    let mut t0 = [[0u32; 256]; K];
    #[cfg(feature = "zeroize")]
    vec_power2round_into::<K>(&t, &mut t1, &mut t0);
    // 8: pk ← pkEncode(ρ, t1)
    pk_encode::<K>(&rho, &t1, pk);
    // 9: tr ← H(pk, 64)
    let mut tr = [0u8; 64];
    let mut h = Shake::shake256();
    h.absorb(&pk[..32 + 320 * K]);
    h.finalize();
    h.squeeze(&mut tr);
    // 10: sk ← skEncode(ρ, K, tr, s1, s2, t0)
    sk_encode::<K, L>(p, &rho, &key, &tr, &s1, &s2, &t0, sk);
    #[cfg(feature = "zeroize")]
    wipe_keygen::<K, L>(&mut expanded, &mut rho_prime, &mut key, &mut s1, &mut s2, &mut t0, &mut t);
}

/// OR of `a[i] ^ b[i]` over the 256 coefficients: zero iff the polynomials are equal. No data-dependent branch.
fn poly_diff(a: &[u32; 256], b: &[u32; 256]) -> u32 {
    let mut diff = 0u32;
    let mut i = 0;
    while i < 256 {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    diff
}

/// OR of `poly_diff` over the K entries: zero iff the vectors are equal. No data-dependent branch.
fn vec_diff<const K: usize>(a: &[[u32; 256]; K], b: &[[u32; 256]; K]) -> u32 {
    let mut diff = 0u32;
    let mut i = 0;
    while i < K {
        diff |= poly_diff(&a[i], &b[i]);
        i += 1;
    }
    diff
}

/// Zeroizes the secret temporaries of `pk_from_sk`: the decoded K, s1, s2 and t0. Only compiled with the
/// `zeroize` feature.
#[cfg(feature = "zeroize")]
fn wipe_decoded<const K: usize, const L: usize>(dec: &mut SecretKey<K, L>) {
    wipe_bytes(&mut dec.key);
    wipe_vec(&mut dec.s1);
    wipe_vec(&mut dec.s2);
    wipe_vec(&mut dec.t0);
}

/// Steps 5–9 of KeyGen_internal from the decoded key `dec` and Â = ExpandA(ρ), then the comparison with the stored
/// t0 and tr. Writes the recomputed pk into `pk` (32 + 320·K bytes) and returns true iff the recomputed t0 equals
/// `dec.t0` and the recomputed tr equals `dec.tr`. Both comparisons run to the end (no early exit).
/// The caller has checked (`sk_is_well_formed`) that s1 and s2 lie within [−η, η], which keeps the NTT inputs small.
fn pk_check<const K: usize, const L: usize>(
    a_hat: &[[[u32; 256]; L]; K],
    dec: &SecretKey<K, L>,
    pk: &mut [u8],
) -> bool {
    // 5: t ← NTT⁻¹(Â ∘ NTT(s1)) + s2
    #[cfg(not(feature = "zeroize"))]
    let t = compute_t::<K, L>(a_hat, &ntt_vec::<L>(&dec.s1), &dec.s2);
    #[cfg(feature = "zeroize")]
    let mut t = [[0u32; 256]; K];
    #[cfg(feature = "zeroize")]
    compute_t_into::<K, L>(a_hat, &dec.s1, &dec.s2, &mut t);
    // 6: (t1, t0) ← Power2Round(t)
    #[cfg(not(feature = "zeroize"))]
    let (t1, t0_new) = vec_power2round::<K>(&t);
    #[cfg(feature = "zeroize")]
    let mut t1 = [[0u32; 256]; K];
    #[cfg(feature = "zeroize")]
    let mut t0_new = [[0u32; 256]; K];
    #[cfg(feature = "zeroize")]
    vec_power2round_into::<K>(&t, &mut t1, &mut t0_new);
    // 8: pk ← pkEncode(ρ, t1)
    pk_encode::<K>(&dec.rho, &t1, pk);
    // 9: tr ← H(pk, 64)
    let mut tr = [0u8; 64];
    let mut h = Shake::shake256();
    h.absorb(&pk[..32 + 320 * K]);
    h.finalize();
    h.squeeze(&mut tr);
    // Compare with the stored t0 and tr.
    let t0_same = vec_diff::<K>(&t0_new, &dec.t0) == 0;
    let tr_same = prefix_eq(&tr, &dec.tr, 64);
    #[cfg(feature = "zeroize")]
    {
        wipe_vec(&mut t0_new);
        wipe_vec(&mut t);
    }
    t0_same && tr_same
}

/// Key-consistency check (not a FIPS 204 step): recomputes the public key from the secret key and compares.
/// `sk` has `sk_len(p)` bytes and `pk` has `pk_len(p)` bytes (panics otherwise, like `keygen_internal`).
///
/// Returns false if any coefficient of s1 or s2 lies outside [−η, η] (`sk_is_well_formed`). Otherwise it decodes
/// sk (Algorithm 25) and redoes KeyGen_internal steps 5–9 from (ρ, s1, s2):
/// t ← NTT⁻¹(Â ∘ NTT(s1)) + s2 with Â ← ExpandA(ρ); (t1, t0) ← Power2Round(t); pk ← pkEncode(ρ, t1);
/// tr ← H(pk, 64). It returns true iff the recomputed t0 equals the stored t0 and the recomputed tr equals the
/// stored tr, and then `pk` holds the public key. When it returns false, `pk` holds the recomputed (unconfirmed)
/// bytes, or is untouched if the range check failed. The key K is not checked: it is a free seed.
///
/// The t0 and tr comparisons OR the differences together (no early exit, as in `prefix_eq`).
pub fn pk_from_sk<const K: usize, const L: usize>(p: &Params, sk: &[u8], pk: &mut [u8]) -> bool {
    // Range check on s1 and s2 (what sk_is_well_formed decides).
    if !sk_is_well_formed::<K, L>(p, sk) {
        return false;
    }
    // 1: (ρ, K, tr, s1, s2, t0) ← skDecode(sk)
    #[cfg_attr(not(feature = "zeroize"), allow(unused_mut))]
    let mut dec = SecretKey {
        rho: [0; 32],
        key: [0; 32],
        tr: [0; 64],
        s1: [[0; 256]; L],
        s2: [[0; 256]; K],
        t0: [[0; 256]; K],
    };
    sk_decode_into::<K, L>(p, sk, &mut dec);
    // 3: Â ← ExpandA(ρ) (the 4-way `expand_a_hat_into`, as in `keygen_internal`)
    let mut a_hat = [[[0u32; 256]; L]; K];
    expand_a_hat_into::<K, L>(&dec.rho, &mut a_hat);
    let ok = pk_check::<K, L>(&a_hat, &dec, pk);
    #[cfg(feature = "zeroize")]
    wipe_decoded::<K, L>(&mut dec);
    ok
}
