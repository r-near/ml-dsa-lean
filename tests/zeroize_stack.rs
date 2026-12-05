//! Needle-free residue scan of the stack-clearing wrappers of the `zeroize` feature, for all 24 of them.
//!
//! For each wrapped function f, from one frame that holds the result (so the result is the caller's, above the window):
//!
//!  1. Paint the 1 MiB below the frame with 0xA5, call the uncleared shim `api::uncleared::f` (the exact call the wrapper
//!     makes), and read the window back. The lowest byte that is neither the paint nor zero gives the depth d of the call.
//!     The region of the call is d plus 128 bytes (the x86_64 red zone below the deepest stack pointer; counted on aarch64
//!     too).
//!  2. Paint the window with zeros, call the wrapper `api::f`, and read the window back. Every nonzero byte is something the
//!     call left behind; no list of secrets is needed. The row FAILS if any byte of the region below its top 64 bytes is
//!     nonzero. The top 64 bytes are excluded: they hold the clearing call's return address and the callee-saved registers
//!     it pushes, which are the caller's live values (docs/assurance.md). Nonzero bytes deeper than the region (frames of
//!     the clearing call's own callees, such as memset at opt-level 0) are reported, not failed.
//!  3. The row also FAILS if the slack N - (d + 128 + 64) is below `MARGIN`: the clearing still covers the call, but the
//!     build is deeper than the measured envelope the table was derived from (tools/stack/clear/derive-bounds.py), so the
//!     table needs new measurements.
//!
//! Each row prints one `ZSTACK-ROW` line (tools/stack/clear/cgu-sweep.sh and derive-bounds.py read them); scripts/ci.sh
//! requires 24 rows with `OK`. Run with `--nocapture` to see them.
//!
//! The scan reads memory the abstract machine considers uninitialized, with volatile loads, as tests/zeroize.rs does: it
//! tests what the machine code leaves behind, not anything the language specifies.
#![cfg(all(feature = "zeroize", feature = "internals"))]

use ml_dsa_lean::api;
use ml_dsa_lean::api::{stack_clear_bytes as nb, uncleared as raw};
use std::hint::black_box;
use std::mem::MaybeUninit;

/// Bytes painted and read back: more than the deepest clearing frame (`signing_key_87`, about 438 KB).
const SCAN: usize = 1 << 20;
/// Bytes at the bottom of the window that `scan`'s own frame may use on some builds (its `Vec` header at opt-level 1).
const SKIP: usize = 64;
const RED_ZONE: usize = 128;
const TOP: usize = 64;

#[inline(never)]
fn paint(byte: u8) {
    // 64 KiB more than the window, so that the window is painted whatever the layouts of this frame and `scan`'s.
    let mut buf = [byte; SCAN + (64 << 10)];
    black_box(&mut buf);
}

/// The window `paint` covered, lowest address first.
#[inline(never)]
fn scan() -> Vec<u8> {
    let buf = MaybeUninit::<[u8; SCAN]>::uninit();
    let p = buf.as_ptr() as *const u8;
    let mut snap = Vec::with_capacity(SCAN);
    for i in 0..SCAN {
        // SAFETY: in bounds of `buf`. The byte may be uninitialized; a volatile load of a u8 tolerates that in practice.
        snap.push(unsafe { std::ptr::read_volatile(p.add(i)) });
    }
    black_box(&buf);
    snap
}

/// Depth of the call from the window top: the lowest byte that is neither the paint nor zero. Zero is skipped because
/// `scan`'s own stack probes can store a zero word per page into the window (aarch64 `str xzr, [sp]`); the deepest frame
/// of a call holds at least a return address or a saved register, which is nonzero.
fn depth(snap: &[u8]) -> usize {
    SCAN - SKIP - snap[SKIP..].iter().position(|&b| b != 0xA5 && b != 0).unwrap_or(SCAN - SKIP)
}

/// (nonzero bytes in the region below its top 64 bytes, nonzero bytes in the top 64, nonzero bytes below the region).
fn residue(snap: &[u8], region: usize) -> (usize, usize, usize) {
    let (mut deep, mut top, mut out) = (0, 0, 0);
    for (i, &b) in snap.iter().enumerate().skip(SKIP) {
        if b == 0 {
            continue;
        }
        let d = SCAN - i; // depth of this byte below the window top
        if d > region {
            out += 1;
        } else if d > TOP {
            deep += 1;
        } else {
            top += 1;
        }
    }
    (deep, top, out)
}

/// Checks one function and prints its row; returns false on residue or on slack below MARGIN.
fn row(set: &str, op: &str, n: usize, painted: Vec<u8>, cleared: Vec<u8>) -> bool {
    let d = depth(&painted);
    let region = d + RED_ZONE;
    let (deep, top, out) = residue(&cleared, region);
    let slack = n as isize - (region + TOP) as isize;
    let ok = deep == 0 && slack >= api::MARGIN as isize;
    println!(
        "ZSTACK-ROW {}-{} {op}_{set} depth {d} clear {n} slack {slack} residue {deep} top64 {top} below {out} {}",
        std::env::consts::ARCH,
        std::env::consts::OS,
        if ok { "OK" } else if deep > 0 { "FAIL-RESIDUE" } else { "FAIL-ENVELOPE" }
    );
    ok
}

/// Runs `f` on a thread with a 32 MiB stack (the default 2 MiB of a test thread is less than the window).
fn big_stack(f: impl FnOnce() -> usize + Send + 'static) -> usize {
    std::thread::Builder::new().stack_size(32 << 20).spawn(f).unwrap().join().unwrap()
}

macro_rules! measure {
    // $call(args) is evaluated once with the shim and once with the wrapper, each from a never-inlined frame that paints,
    // calls and scans at the same stack pointer, and keeps the result until after the scan.
    ($name:ident, ($($arg:ident: $t:ty),*)) => {{
        #[inline(never)]
        fn shim(b: u8, $($arg: $t),*) -> Vec<u8> {
            paint(b);
            let r = black_box(raw::$name($($arg),*));
            let s = scan();
            black_box(&r);
            s
        }
        #[inline(never)]
        fn wrapped(b: u8, $($arg: $t),*) -> Vec<u8> {
            paint(b);
            let r = black_box(api::$name($($arg),*));
            let s = scan();
            black_box(&r);
            s
        }
        (shim, wrapped)
    }};
}

macro_rules! set_test {
    ($test:ident, $set:literal, $skl:literal, $keygen:ident, $sign:ident, $sign_i:ident, $skey:ident, $sprep:ident,
     $sprep_i:ident, $wf:ident, $pfs:ident, $SK:ty) => {
        #[test]
        fn $test() {
            let fails = big_stack(|| {
                let mut fails = 0;
                let xi = [7u8; 32];
                let (_pk, sk) = api::$keygen(&xi);
                let sk: [u8; $skl] = sk;
                let ssk: Box<$SK> = Box::new(api::$skey(&sk));
                let m = b"zeroize-stack residue scan";
                let ctx = b"ctx";
                let rnd = [9u8; 32];

                let (s, w) = measure!($keygen, (x: &[u8; 32]));
                fails += !row($set, "keygen", nb::$keygen, s(0xA5, &xi), w(0, &xi)) as usize;
                let (s, w) = measure!($sign, (k: &[u8; $skl], m: &[u8], c: &[u8], r: &[u8; 32]));
                fails += !row($set, "sign", nb::$sign, s(0xA5, &sk, m, ctx, &rnd), w(0, &sk, m, ctx, &rnd)) as usize;
                let (s, w) = measure!($sign_i, (k: &[u8; $skl], m: &[u8], r: &[u8; 32]));
                fails += !row($set, "sign_internal", nb::$sign_i, s(0xA5, &sk, m, &rnd), w(0, &sk, m, &rnd)) as usize;
                let (s, w) = measure!($skey, (k: &[u8; $skl]));
                fails += !row($set, "signing_key", nb::$skey, s(0xA5, &sk), w(0, &sk)) as usize;
                let (s, w) = measure!($sprep, (k: &$SK, m: &[u8], c: &[u8], r: &[u8; 32]));
                fails += !row($set, "sign_prepared", nb::$sprep, s(0xA5, &ssk, m, ctx, &rnd), w(0, &ssk, m, ctx, &rnd)) as usize;
                let (s, w) = measure!($sprep_i, (k: &$SK, m: &[u8], r: &[u8; 32]));
                fails += !row($set, "sign_internal_prepared", nb::$sprep_i, s(0xA5, &ssk, m, &rnd), w(0, &ssk, m, &rnd)) as usize;
                let (s, w) = measure!($wf, (k: &[u8; $skl]));
                fails += !row($set, "sk_is_well_formed", nb::$wf, s(0xA5, &sk), w(0, &sk)) as usize;
                let (s, w) = measure!($pfs, (k: &[u8; $skl]));
                fails += !row($set, "pk_from_sk", nb::$pfs, s(0xA5, &sk), w(0, &sk)) as usize;
                fails
            });
            assert_eq!(fails, 0, "{fails} of the 8 ML-DSA-{} wrappers left residue or exceeded the envelope (ZSTACK-ROW lines)", $set);
        }
    };
}

set_test!(scan_44, "44", 2560, keygen_44, sign_44, sign_internal_44, signing_key_44, sign_prepared_44, sign_internal_prepared_44,
          sk_is_well_formed_44, pk_from_sk_44, api::SigningKey44);
set_test!(scan_65, "65", 4032, keygen_65, sign_65, sign_internal_65, signing_key_65, sign_prepared_65, sign_internal_prepared_65,
          sk_is_well_formed_65, pk_from_sk_65, api::SigningKey65);
set_test!(scan_87, "87", 4896, keygen_87, sign_87, sign_internal_87, signing_key_87, sign_prepared_87, sign_internal_prepared_87,
          sk_is_well_formed_87, pk_from_sk_87, api::SigningKey87);

/// The results are those of the default build's functions: each wrapper returns what its shim returns.
#[test]
fn wrappers_return_what_the_shims_return() {
    big_stack(|| {
        let xi = [3u8; 32];
        assert_eq!(api::keygen_65(&xi), raw::keygen_65(&xi));
        let (pk, sk) = api::keygen_65(&xi);
        let rnd = [1u8; 32];
        assert_eq!(api::sign_65(&sk, b"m", b"c", &rnd), raw::sign_65(&sk, b"m", b"c", &rnd));
        assert_eq!(api::sign_internal_65(&sk, b"m", &rnd), raw::sign_internal_65(&sk, b"m", &rnd));
        let a = Box::new(api::signing_key_65(&sk));
        assert_eq!(api::sign_prepared_65(&a, b"m", b"c", &rnd), raw::sign_65(&sk, b"m", b"c", &rnd));
        assert_eq!(api::sign_internal_prepared_65(&a, b"m", &rnd), raw::sign_internal_65(&sk, b"m", &rnd));
        assert_eq!(api::sk_is_well_formed_65(&sk), raw::sk_is_well_formed_65(&sk));
        assert_eq!(api::pk_from_sk_65(&sk), Some(pk));
        let sig = api::sign_65(&sk, b"m", b"c", &rnd).unwrap();
        assert!(api::verify_65(&pk, b"m", b"c", &sig));
        0
    });
}

/// Informational, never fails: through a function pointer the `#[inline(always)]` wrapper is not inlined, so it is a frame
/// of its own that holds the result while `zeroize_stack` runs, and that copy stays in its dead frame. Prints the nonzero
/// bytes left in the region (`ZSTACK-FNPTR`); docs/limitations.md cites it.
#[test]
fn through_a_function_pointer_the_wrapper_frame_keeps_the_result() {
    big_stack(|| {
        let (_pk, sk) = api::keygen_87(&[5u8; 32]);
        #[inline(never)]
        fn shim(b: u8, k: &[u8; 4896]) -> Vec<u8> {
            paint(b);
            let r = black_box(raw::signing_key_87(k));
            let s = scan();
            black_box(&r);
            s
        }
        #[inline(never)]
        fn via_pointer(b: u8, k: &[u8; 4896]) -> Vec<u8> {
            let f: fn(&[u8; 4896]) -> api::SigningKey87 = black_box(api::signing_key_87);
            paint(b);
            let r = black_box(f(k));
            let s = scan();
            black_box(&r);
            s
        }
        let d = depth(&shim(0xA5, &sk));
        let (deep, _, _) = residue(&via_pointer(0, &sk), d + RED_ZONE);
        println!(
            "ZSTACK-FNPTR {}-{} signing_key_87 through a function pointer: {deep} nonzero bytes left in the region (depth {d})",
            std::env::consts::ARCH,
            std::env::consts::OS
        );
        0
    });
}
