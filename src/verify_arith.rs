//! Verify-only arithmetic on public data: the fused multiply-accumulate row for `Â ∘ NTT(z) − NTT(c) ∘ NTT(t1 · 2^d)`
//! and the lazy-reduction NTT. Each is proved to compute exactly what the shared constant-time functions of `ntt.rs`
//! compute, except that the row comes out times 2^-32 and the NTT⁻¹ that verify runs on it multiplies by 2^32, so the
//! pair is exactly NTT⁻¹ of the row (`Proofs/VerifyArith.lean`, `Proofs/NTTPub.lean`). Only verify calls them;
//! signing and key generation keep the shared functions. They are plain integer code: no intrinsics, no `unsafe`.
//! LLVM vectorizes them with the target features of the build (SSE2 by default, 256-bit code with
//! `-C target-feature=+avx2`); nothing at run time chooses, and the compiled code computes the proved source either way.

use crate::field::{mont_reduce, mul_shoup, small_reduce, Q};
use crate::ntt::{ZETAS, ZETAS_NEG_SHOUP, ZETAS_SHOUP};

/// q².
const QQ: u64 = (Q as u64) * (Q as u64);
/// 2^24 mod q, which is 256⁻¹ · 2^32 mod q: NTT⁻¹'s final factor 256⁻¹ times the 2^32 that `mac_row_mont_pub` leaves out.
const F_MONT: u32 = 16_382;
/// floor(F_MONT · 2^32 / q), the Shoup companion of `F_MONT`.
const F_MONT_SHOUP: u32 = 8_395_782;

/// `(Σ_l a_l ∘ z_l − c ∘ t) · 2^-32` for one row, coefficient by coefficient (`a_l` and `z_l` are the row of Â and the
/// entries of NTT(z)), canonical. The products are summed before the one Montgomery reduction: `q² − c·t` stands for
/// `−c·t`, every product is below q², so the sum `s` of the `L + 1` terms is below `(L + 1)·q²`, which is below
/// `2^32·q` (the input range of `field::mont_reduce`) for `L ≤ 511` and below `2^64` with it; for the parameter sets
/// (`L ≤ 7`) `s < 8·q² < 2^50`. `mont_reduce(s)` is below `2q` and congruent to `s · 2^-32`, and `small_reduce` makes it
/// canonical. The factor `2^-32` is not cancelled here (as the second reduction of `field::mul_mont` would):
/// `ntt_inverse_mont_pub` multiplies it back in with its final scaling.
#[inline(always)]
pub fn mac_row_mont_pub<const L: usize>(a: &[[u32; 256]; L], z: &[[u32; 256]; L], c: &[u32; 256], t: &[u32; 256]) -> [u32; 256] {
    let mut out = [0u32; 256];
    let mut j = 0;
    while j < 256 {
        let mut s = QQ.wrapping_sub((c[j] as u64).wrapping_mul(t[j] as u64));
        let mut l = 0;
        while l < L {
            s = s.wrapping_add((a[l][j] as u64).wrapping_mul(z[l][j] as u64));
            l += 1;
        }
        out[j] = small_reduce(mont_reduce(s));
        j += 1;
    }
    out
}

/// `z · x − floor(x · zp / 2^32) · q` for `zp = floor(z · 2^32 / q)`, `z < q` and any `x`: congruent to `z · x` mod q and
/// in `[0, 2q)` (the value `mul_shoup` reduces once more).
#[inline(always)]
fn shoup_lazy(z: u32, zp: u32, x: u32) -> u32 {
    let hi = (((x as u64) * (zp as u64)) >> 32) as u32;
    z.wrapping_mul(x).wrapping_sub(hi.wrapping_mul(Q))
}

/// One NTT layer without reduction: entries grow by at most 2q per layer.
#[inline(always)]
fn ntt_lazy_layer<const LEN: usize, const ITERATIONS: usize>(w: &mut [u32; 256], m: &mut usize) {
    let mut i = 0;
    while i < ITERATIONS {
        let start = i * 2 * LEN;
        *m += 1;
        let z = ZETAS[*m];
        let zp = ZETAS_SHOUP[*m];
        let mut j = start;
        while j < (start + LEN) {
            let t = shoup_lazy(z, zp, w[j + LEN]);
            let a = w[j];
            w[j + LEN] = a.wrapping_add(2 * Q).wrapping_sub(t);
            w[j] = a.wrapping_add(t);
            j += 1;
        }
        i += 1;
    }
}

/// `x mod q` for `x < 2^28`: `x − (x >> 23) · q` is in `[0, 2q)`.
#[inline(always)]
fn reduce_lazy(x: u32) -> u32 {
    small_reduce(x.wrapping_sub((x >> 23).wrapping_mul(Q)))
}

/// Algorithm 41 NTT(w) for canonical `w`, in place, with one reduction at the end instead of one per butterfly.
#[inline(always)]
pub fn ntt_pub_in_place(w: &mut [u32; 256]) {
    let mut m = 0;
    ntt_lazy_layer::<128, 1>(w, &mut m);
    ntt_lazy_layer::<64, 2>(w, &mut m);
    ntt_lazy_layer::<32, 4>(w, &mut m);
    ntt_lazy_layer::<16, 8>(w, &mut m);
    ntt_lazy_layer::<8, 16>(w, &mut m);
    ntt_lazy_layer::<4, 32>(w, &mut m);
    ntt_lazy_layer::<2, 64>(w, &mut m);
    ntt_lazy_layer::<1, 128>(w, &mut m);
    let mut j = 0;
    while j < 256 {
        w[j] = reduce_lazy(w[j]);
        j += 1;
    }
}

/// Algorithm 41 NTT(w) for canonical `w`.
#[inline(always)]
pub fn ntt_pub(w: &[u32; 256]) -> [u32; 256] {
    let mut o = *w;
    ntt_pub_in_place(&mut o);
    o
}

/// `ntt_pub` on every entry of a vector.
#[inline(always)]
pub fn ntt_vec_pub<const N: usize>(v: &[[u32; 256]; N]) -> [[u32; 256]; N] {
    let mut out = [[0u32; 256]; N];
    let mut i = 0;
    while i < N {
        out[i] = ntt_pub(&v[i]);
        i += 1;
    }
    out
}

/// One NTT⁻¹ layer without reduction; `b` bounds every entry of `w` on entry (`b ≥ q`), so `t + b − u` does not
/// underflow, and the entries on exit are below `2b`.
#[inline(always)]
fn ntt_inverse_lazy_layer<const LEN: usize, const ITERATIONS: usize>(w: &mut [u32; 256], m: &mut usize, b: u32) {
    let mut i = 0;
    while i < ITERATIONS {
        let start = i * 2 * LEN;
        *m -= 1;
        let z = Q.wrapping_sub(ZETAS[*m]);
        let zp = ZETAS_NEG_SHOUP[*m];
        let mut j = start;
        while j < (start + LEN) {
            let t = w[j];
            let u = w[j + LEN];
            w[j] = t.wrapping_add(u);
            w[j + LEN] = shoup_lazy(z, zp, t.wrapping_add(b).wrapping_sub(u));
            j += 1;
        }
        i += 1;
    }
}

/// `NTT⁻¹(ŵ) · 2^32` (Algorithm 42, times 2^32 mod q) for canonical `ŵ`, in place: lazy layers, then the final scaling by
/// `F_MONT = 256⁻¹ · 2^32 mod q` instead of 256⁻¹ as the only reduction. After the eight layers every entry is below
/// `256q < 2^32` (each layer at most doubles the bound `b`), and `mul_shoup` takes any `x`. On `mac_row_mont_pub`'s
/// output, which is `2^-32` times the row, the result is NTT⁻¹ of the row.
#[inline(always)]
pub fn ntt_inverse_mont_pub_in_place(w: &mut [u32; 256]) {
    let mut m = 256;
    ntt_inverse_lazy_layer::<1, 128>(w, &mut m, Q);
    ntt_inverse_lazy_layer::<2, 64>(w, &mut m, 2 * Q);
    ntt_inverse_lazy_layer::<4, 32>(w, &mut m, 4 * Q);
    ntt_inverse_lazy_layer::<8, 16>(w, &mut m, 8 * Q);
    ntt_inverse_lazy_layer::<16, 8>(w, &mut m, 16 * Q);
    ntt_inverse_lazy_layer::<32, 4>(w, &mut m, 32 * Q);
    ntt_inverse_lazy_layer::<64, 2>(w, &mut m, 64 * Q);
    ntt_inverse_lazy_layer::<128, 1>(w, &mut m, 128 * Q);
    let mut j = 0;
    while j < 256 {
        w[j] = mul_shoup(F_MONT, F_MONT_SHOUP, w[j]);
        j += 1;
    }
}

/// `NTT⁻¹(ŵ) · 2^32` for canonical `ŵ`.
#[inline(always)]
pub fn ntt_inverse_mont_pub(w_hat: &[u32; 256]) -> [u32; 256] {
    let mut o = *w_hat;
    ntt_inverse_mont_pub_in_place(&mut o);
    o
}
