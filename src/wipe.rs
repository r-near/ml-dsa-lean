//! The wipes of the `zeroize` feature. Only compiled with that feature.
//!
//! Each function assigns zeros to its whole buffer, which is extracted (`lean/ImplZ`) and proved to leave the buffer all
//! zero (`lean/ProofsZ/Wipe.lean`). Then, outside the extraction (`cfg(not(miri))`; the extraction runs with `--cfg miri`),
//! it runs `zeroize::optimization_barrier` and then `zeroize::Zeroize::zeroize` over the same buffer. The volatile writes are
//! what the optimizer must not remove as dead stores, and they write zeros over a buffer that is already zero, so they change
//! no value: the value the proved model computes is the value the shipped code computes.
//!
//! The barrier (an empty `asm!` that takes the buffer's address and may read it) separates the plain assignment from the
//! volatile writes. Without it, LLVM 22.1.2 (rustc 1.95.0, nearcore's toolchain) deletes the volatile writes of
//! `wipe_bytes::<8>` (the sign bits of `sample_in_ball`) together with the assignment before them: its dead-store elimination
//! merges a later, overlapping constant store into an earlier one without checking that the later one is volatile. LLVM 23
//! keeps them, and the barrier keeps them on both (checkct/results/zeroize-stack-b53758e/README.md, section 3).

/// Writes zeros over every byte of `x`.
pub(crate) fn wipe_bytes<const N: usize>(x: &mut [u8; N]) {
    *x = [0u8; N];
    #[cfg(not(miri))]
    {
        zeroize::optimization_barrier(x);
        zeroize::Zeroize::zeroize(x);
    }
}

/// Writes zeros over every coefficient of the polynomial `x`.
pub(crate) fn wipe_poly(x: &mut [u32; 256]) {
    *x = [0u32; 256];
    #[cfg(not(miri))]
    {
        zeroize::optimization_barrier(x);
        zeroize::Zeroize::zeroize(x);
    }
}

/// Writes zeros over every coefficient of the K polynomials of `x`.
pub(crate) fn wipe_vec<const K: usize>(x: &mut [[u32; 256]; K]) {
    *x = [[0u32; 256]; K];
    #[cfg(not(miri))]
    {
        zeroize::optimization_barrier(x);
        zeroize::Zeroize::zeroize(x);
    }
}

/// Writes `false` over every entry of the K hint vectors of `x`.
pub(crate) fn wipe_hint<const K: usize>(x: &mut [[bool; 256]; K]) {
    *x = [[false; 256]; K];
    #[cfg(not(miri))]
    {
        zeroize::optimization_barrier(x);
        zeroize::Zeroize::zeroize(x);
    }
}
