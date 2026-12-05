//! The upper-state guard: which register state components the CPU reports as in use (XINUSE, `xgetbv` with ECX = 1).
//!
//! When AVX code returns without `vzeroupper`, the upper halves of ymm0-15 stay "in use" (XINUSE bit 2; bit 6 for the
//! upper halves of zmm0-15; `xtable.py` treats either as dirty). From then on every legacy-SSE (non-VEX) instruction that
//! writes an xmm register merges with the old upper bits, which on Zen 4 makes independent instructions into one
//! dependency chain: a build with no target features (all legacy SSE) runs about 1.4 times slower
//! (bench/results/2026-12-05-build-flags/). VEX code is immune.
//!
//! xbench records the state at the start and the end of every timed cell (ROW columns `xinuse_start`, `xinuse_end`), and
//! `xtable.py check` rejects a non-VEX build's pass in which a cell started with the state dirty when no earlier cell of
//! the same implementation had dirtied it, i.e. when setup or another library's code did.
//!
//! This module is the bench harness only; the crate has no `unsafe` and no `asm!`.

#[cfg(target_arch = "x86_64")]
fn supported() -> bool {
    use std::arch::x86_64::__cpuid_count;
    use std::sync::OnceLock;
    static S: OnceLock<bool> = OnceLock::new();
    *S.get_or_init(|| {
        // OSXSAVE (CPUID.1:ECX[27]) for xgetbv at all; CPUID.(EAX=0DH,ECX=1):EAX[2] for xgetbv with ECX = 1.
        #[allow(unused_unsafe)]
        let (c1, d1) = unsafe { (__cpuid_count(1, 0), __cpuid_count(0xd, 1)) };
        c1.ecx & (1 << 27) != 0 && d1.eax & (1 << 2) != 0
    })
}

/// The XINUSE bitmap, or None where the CPU or architecture cannot report it.
#[cfg(target_arch = "x86_64")]
pub fn xinuse() -> Option<u64> {
    if !supported() {
        return None;
    }
    let (lo, hi): (u32, u32);
    // SAFETY: xgetbv with ECX = 1 is valid when the CPUID bits checked in `supported` are set; it reads a register and
    // touches neither memory nor the vector state.
    unsafe {
        std::arch::asm!("xgetbv", in("ecx") 1u32, out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags));
    }
    Some(((hi as u64) << 32) | lo as u64)
}

#[cfg(not(target_arch = "x86_64"))]
pub fn xinuse() -> Option<u64> {
    None
}

/// As a TSV field: hex, or NA.
pub fn field(x: Option<u64>) -> String {
    x.map(|v| format!("{v:#x}")).unwrap_or_else(|| "NA".into())
}

/// Whether this binary's Rust code is VEX-encoded (any AVX target feature at compile time), so immune to the slow state.
pub fn vex_build() -> bool {
    cfg!(target_feature = "avx")
}
