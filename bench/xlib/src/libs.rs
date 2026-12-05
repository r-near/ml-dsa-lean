//! Every library's keygen, sign and verify for one parameter set, the interop gate, the timed cells and the stack cells.
//!
//! The one-shot form is "bytes in, bytes out" for every library: keygen takes the 32-byte seed (or the library's own RNG) and
//! produces the encoded public key and the encoded (expanded, FIPS 204 skEncode) secret key; sign takes the encoded secret key,
//! verify the encoded public key and signature. Where a library keeps a decoded key object, building it is part of the call.
//! Libraries whose key types are plain byte wrappers (libcrux, pqcrypto) build the wrapper inside the call; that only copies
//! bytes and parses nothing.
#![allow(deprecated)]

use crate::oqsrng;
use crate::common::{tag, Rng};
use ml_dsa_lean::api;

pub const NMSG: usize = 256;
pub const NSEED: usize = 64;
pub const MSG_LEN: usize = 64;
/// The timed cells use the empty context: aws-lc-rs has no context parameter. The interop gate also uses non-empty ones.
pub const CTX: &[u8] = b"";
pub const ZERO: [u8; 32] = [0u8; 32];

pub struct Cell<'a> {
    pub imp: String,
    pub op: &'static str,
    /// Output of this cell is compared, entry for entry, with ours (the first cell of the op). False for cells that use an
    /// internal RNG or return no comparable bytes.
    pub compare: bool,
    pub n: usize,
    pub f: Box<dyn FnMut(usize) -> u64 + 'a>,
}

fn cell<'a>(cells: &mut Vec<Cell<'a>>, imp: &str, op: &'static str, compare: bool, n: usize, f: impl FnMut(usize) -> u64 + 'a) {
    cells.push(Cell { imp: imp.to_string(), op, compare, n, f: Box::new(f) });
}

/// Inputs for one parameter set (the same splitmix64 stream for every library).
pub struct SetData {
    pub seeds: Vec<[u8; 32]>,
    pub msgs: Vec<Vec<u8>>,
    pub rnd_h: Vec<[u8; 32]>,
    pub pk: Vec<u8>,
    pub sk: Vec<u8>,
    pub sig_det: Vec<Vec<u8>>,
}

/// Name of the backend libcrux's top-level functions pick on this machine.
pub fn libcrux_simd() -> &'static str {
    if cfg!(target_arch = "aarch64") {
        "libcrux-neon"
    } else if crate::common::avx2() {
        "libcrux-avx2"
    } else {
        "libcrux-portable-dispatched"
    }
}

/// Name of the implementation pqcrypto-mldsa's top-level functions pick on this machine.
pub fn pqcrypto_simd() -> &'static str {
    if cfg!(target_arch = "aarch64") {
        "pqcrypto-aarch64"
    } else if crate::common::avx2() {
        "pqcrypto-avx2"
    } else {
        "pqcrypto-clean-dispatched"
    }
}

/// liboqs (OQS_DIST_BUILD) runs the pq-crystals avx2 code when the CPU has AVX2 and POPCNT, else the ref code.
pub fn liboqs_name() -> &'static str {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx2") && std::is_x86_feature_detected!("popcnt") {
            return "liboqs-avx2";
        }
    }
    "liboqs-ref"
}

pub fn have_mldsa_native_avx2() -> bool {
    cfg!(xb_mn_avx2) && crate::common::avx2()
}

/// One mldsa-native backend's keygen, sign and verify on fixed-size arrays (module `crate::mn::$m`).
macro_rules! mn_backend {
    ($kg:ident, $sg:ident, $vf:ident, $m:ident, $lvl:expr, $PK:expr, $SK:expr, $SIG:expr) => {
        pub fn $kg(s: &[u8; 32]) -> (Pk, Sk) {
            let (mut pk, mut sk) = ([0u8; $PK], [0u8; $SK]);
            assert_eq!(crate::mn::$m::keygen($lvl, &mut pk, &mut sk, s), 0);
            (pk, sk)
        }
        pub fn $sg(sk: &Sk, m: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> Sig {
            let mut sig = [0u8; $SIG];
            assert_eq!(crate::mn::$m::sign($lvl, &mut sig, m, ctx, rnd, sk), 0);
            sig
        }
        pub fn $vf(pk: &Pk, m: &[u8], ctx: &[u8], sig: &Sig) -> bool {
            crate::mn::$m::verify($lvl, sig, m, ctx, pk) == 0
        }
    };
}

/// Interop failures panic with this prefix; the gate prints INTEROP OK only when every check passed.
#[track_caller]
pub fn check(ok: bool, what: impl FnOnce() -> String) {
    if !ok {
        panic!("INTEROP FAIL: {}", what());
    }
}

macro_rules! set {
    ($modname:ident, $lvl:literal, $PK:literal, $SK:literal, $SIG:literal,
     ours: ($kg:ident, $sg:ident, $vf:ident, $pfs:ident, $wf:ident, $vkf:ident, $vpf:ident, $skf:ident, $spf:ident),
     rc: $P:ty,
     lc: ($lc:ident, $LSK:ident, $LVK:ident, $LSIG:ident),
     f204: $f:ident,
     pq: ($pq:ident, $pqkp:ident, $pqsg:ident, $pqvf:ident),
     oqs: ($okp:ident, $osg:ident, $ovf:ident),
     aws: ($AV:path, $AS:path)) => {
        pub mod $modname {
            use super::*;
            use fips204::traits::{KeyGen as _, SerDes as _, Signer as _, Verifier as _};
            use libcrux_ml_dsa::$lc as lcm;
            use pqcrypto_mldsa::$pq as pqm;
            use pqcrypto_traits::sign::{DetachedSignature as _, PublicKey as _, SecretKey as _};

            pub type Pk = [u8; $PK];
            pub type Sk = [u8; $SK];
            pub type Sig = [u8; $SIG];

            // ---- ours -------------------------------------------------------------------------------------------------
            pub fn ours_keygen(s: &[u8; 32]) -> (Pk, Sk) {
                api::$kg(s)
            }
            pub fn ours_sign(sk: &Sk, m: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> Sig {
                api::$sg(sk, m, ctx, rnd).expect("ours: sign failed")
            }
            pub fn ours_verify(pk: &Pk, m: &[u8], ctx: &[u8], sig: &Sig) -> bool {
                api::$vf(pk, m, ctx, sig)
            }

            // ---- RustCrypto ml-dsa ------------------------------------------------------------------------------------
            type RcEsk = ml_dsa::ExpandedSigningKey<$P>;
            fn rc_esk(sk: &Sk) -> RcEsk {
                RcEsk::from_expanded(&ml_dsa::ExpandedSigningKeyBytes::<$P>::try_from(sk.as_slice()).unwrap())
            }
            fn rc_vk(pk: &Pk) -> ml_dsa::VerifyingKey<$P> {
                ml_dsa::VerifyingKey::<$P>::decode(&ml_dsa::EncodedVerifyingKey::<$P>::try_from(pk.as_slice()).unwrap())
            }
            /// FIPS 204 Algorithm 2 with the message given as M' = 0 || |ctx| || ctx || M (sign_internal takes the parts).
            fn rc_sign_with(e: &RcEsk, m: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> ml_dsa::EncodedSignature<$P> {
                e.sign_internal(&[&[0u8, ctx.len() as u8][..], ctx, m], &ml_dsa::B32::from(*rnd)).encode()
            }
            fn rc_verify_with(vk: &ml_dsa::VerifyingKey<$P>, m: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
                match ml_dsa::Signature::<$P>::try_from(sig) {
                    Ok(s) => vk.verify_with_context(m, ctx, &s),
                    Err(_) => false,
                }
            }
            /// The public key `from_seed` already built (with `alloc`, RustCrypto's default, `SigningKey` keeps it);
            /// `expanded_key().verifying_key()` would compute it a second time.
            fn rc_pk_of(k: &ml_dsa::SigningKey<$P>) -> &ml_dsa::VerifyingKey<$P> {
                AsRef::<ml_dsa::VerifyingKey<$P>>::as_ref(k)
            }
            pub fn rc_keygen(s: &[u8; 32]) -> (Pk, Sk) {
                let k = ml_dsa::SigningKey::<$P>::from_seed(&ml_dsa::Seed::from(*s));
                (rc_pk_of(&k).encode().as_slice().try_into().unwrap(), k.expanded_key().to_expanded().as_slice().try_into().unwrap())
            }
            pub fn rc_sign(sk: &Sk, m: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> Sig {
                rc_sign_with(&rc_esk(sk), m, ctx, rnd).as_slice().try_into().unwrap()
            }
            pub fn rc_verify(pk: &Pk, m: &[u8], ctx: &[u8], sig: &Sig) -> bool {
                rc_verify_with(&rc_vk(pk), m, ctx, sig)
            }

            // ---- libcrux-ml-dsa ---------------------------------------------------------------------------------------
            pub fn lcp_keygen(s: &[u8; 32]) -> (Pk, Sk) {
                let kp = lcm::portable::generate_key_pair(*s);
                (kp.verification_key.as_slice().try_into().unwrap(), kp.signing_key.as_slice().try_into().unwrap())
            }
            pub fn lcp_sign(sk: &Sk, m: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> Sig {
                lcm::portable::sign(&lcm::$LSK::new(*sk), m, ctx, *rnd).expect("libcrux: sign failed").as_slice().try_into().unwrap()
            }
            pub fn lcp_verify(pk: &Pk, m: &[u8], ctx: &[u8], sig: &Sig) -> bool {
                lcm::portable::verify(&lcm::$LVK::new(*pk), m, ctx, &lcm::$LSIG::new(*sig)).is_ok()
            }
            pub fn lcd_keygen(s: &[u8; 32]) -> (Pk, Sk) {
                let kp = lcm::generate_key_pair(*s);
                (kp.verification_key.as_slice().try_into().unwrap(), kp.signing_key.as_slice().try_into().unwrap())
            }
            pub fn lcd_sign(sk: &Sk, m: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> Sig {
                lcm::sign(&lcm::$LSK::new(*sk), m, ctx, *rnd).expect("libcrux: sign failed").as_slice().try_into().unwrap()
            }
            pub fn lcd_verify(pk: &Pk, m: &[u8], ctx: &[u8], sig: &Sig) -> bool {
                lcm::verify(&lcm::$LVK::new(*pk), m, ctx, &lcm::$LSIG::new(*sig)).is_ok()
            }

            // ---- fips204 ----------------------------------------------------------------------------------------------
            pub fn f204_keygen(s: &[u8; 32]) -> (Pk, Sk) {
                let (pk, sk) = fips204::$f::KG::keygen_from_seed(s);
                (pk.into_bytes(), sk.into_bytes())
            }
            pub fn f204_sign(sk: &Sk, m: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> Sig {
                fips204::$f::PrivateKey::try_from_bytes(*sk).expect("fips204: key").try_sign_with_seed(rnd, m, ctx).expect("fips204: sign")
            }
            pub fn f204_verify(pk: &Pk, m: &[u8], ctx: &[u8], sig: &Sig) -> bool {
                match fips204::$f::PublicKey::try_from_bytes(*pk) {
                    Ok(k) => k.verify(m, sig, ctx),
                    Err(_) => false,
                }
            }

            // ---- pqcrypto-mldsa (PQClean): keygen and signing draw from the OS RNG inside the library ----------------
            pub fn pqd_keygen() -> (Pk, Sk) {
                let (pk, sk) = pqm::keypair();
                (pk.as_bytes().try_into().unwrap(), sk.as_bytes().try_into().unwrap())
            }
            pub fn pqd_sign(sk: &Sk, m: &[u8], ctx: &[u8]) -> Sig {
                pqm::detached_sign_ctx(m, ctx, &pqm::SecretKey::from_bytes(sk).unwrap()).as_bytes().try_into().unwrap()
            }
            pub fn pqd_verify(pk: &Pk, m: &[u8], ctx: &[u8], sig: &Sig) -> bool {
                pqm::verify_detached_signature_ctx(
                    &pqm::DetachedSignature::from_bytes(sig).unwrap(),
                    m,
                    ctx,
                    &pqm::PublicKey::from_bytes(pk).unwrap(),
                )
                .is_ok()
            }
            pub fn pqc_keygen() -> (Pk, Sk) {
                let (mut pk, mut sk) = ([0u8; $PK], [0u8; $SK]);
                let rc = unsafe { pqcrypto_mldsa::ffi::$pqkp(pk.as_mut_ptr(), sk.as_mut_ptr()) };
                assert_eq!(rc, 0);
                (pk, sk)
            }
            pub fn pqc_sign(sk: &Sk, m: &[u8], ctx: &[u8]) -> Sig {
                let mut sig = [0u8; $SIG];
                let mut len = 0usize;
                let rc = unsafe {
                    pqcrypto_mldsa::ffi::$pqsg(sig.as_mut_ptr(), &mut len, m.as_ptr(), m.len(), ctx.as_ptr(), ctx.len(), sk.as_ptr())
                };
                assert!(rc == 0 && len == $SIG);
                sig
            }
            pub fn pqc_verify(pk: &Pk, m: &[u8], ctx: &[u8], sig: &Sig) -> bool {
                unsafe { pqcrypto_mldsa::ffi::$pqvf(sig.as_ptr(), sig.len(), m.as_ptr(), m.len(), ctx.as_ptr(), ctx.len(), pk.as_ptr()) == 0 }
            }

            // ---- liboqs: its randombytes is routed to oqsrng, which hands out exactly the seed / rnd armed for the call
            pub fn oqs_keygen(s: &[u8; 32]) -> (Pk, Sk) {
                let (mut pk, mut sk) = ([0u8; $PK], [0u8; $SK]);
                oqsrng::arm(s);
                let rc = unsafe { oqs_sys::sig::$okp(pk.as_mut_ptr(), sk.as_mut_ptr()) };
                assert!(oqsrng::ok(rc) && oqsrng::consumed());
                (pk, sk)
            }
            pub fn oqs_sign(sk: &Sk, m: &[u8], ctx: &[u8], rnd: &[u8; 32]) -> Sig {
                let mut sig = [0u8; $SIG];
                let mut len = 0usize;
                oqsrng::arm(rnd);
                let rc = unsafe { oqs_sys::sig::$osg(sig.as_mut_ptr(), &mut len, m.as_ptr(), m.len(), ctx.as_ptr(), ctx.len(), sk.as_ptr()) };
                assert!(oqsrng::ok(rc) && len == $SIG && oqsrng::consumed());
                sig
            }
            pub fn oqs_verify(pk: &Pk, m: &[u8], ctx: &[u8], sig: &Sig) -> bool {
                oqsrng::ok(unsafe { oqs_sys::sig::$ovf(m.as_ptr(), m.len(), sig.as_ptr(), sig.len(), ctx.as_ptr(), ctx.len(), pk.as_ptr()) })
            }

            // ---- mldsa-native v2.1.0 (vendored, build.rs): portable everywhere, AVX2 on x86_64 Linux, NEON on aarch64 -----
            mn_backend!(mnp_keygen, mnp_sign, mnp_verify, portable, $lvl, $PK, $SK, $SIG);
            #[cfg(xb_mn_avx2)]
            mn_backend!(mna_keygen, mna_sign, mna_verify, avx2, $lvl, $PK, $SK, $SIG);
            #[cfg(xb_mn_neon)]
            mn_backend!(mnn_keygen, mnn_sign, mnn_verify, neon, $lvl, $PK, $SK, $SIG);

            // ---- aws-lc-rs: no context parameter (empty context only); signing draws from its own RNG ----------------
            pub fn aws_keygen(s: &[u8; 32]) -> (Pk, Sk) {
                use aws_lc_rs::encoding::AsRawBytes;
                use aws_lc_rs::signature::{KeyPair, PqdsaKeyPair};
                let kp = PqdsaKeyPair::from_seed(&$AS, s).unwrap();
                let sk = kp.private_key().as_raw_bytes().unwrap();
                (kp.public_key().as_ref().try_into().unwrap(), sk.as_ref().try_into().unwrap())
            }
            pub fn aws_sign(sk: &Sk, m: &[u8]) -> Sig {
                let kp = aws_lc_rs::signature::PqdsaKeyPair::from_raw_private_key(&$AS, sk).unwrap();
                let mut sig = [0u8; $SIG];
                assert_eq!(kp.sign(m, &mut sig).unwrap(), $SIG);
                sig
            }
            pub fn aws_verify(pk: &Pk, m: &[u8], sig: &Sig) -> bool {
                aws_lc_rs::signature::UnparsedPublicKey::new(&$AV, pk).verify(m, sig).is_ok()
            }

            type Kg = fn(&[u8; 32]) -> (Pk, Sk);
            type Sg = fn(&Sk, &[u8], &[u8], &[u8; 32]) -> Sig;
            type Vf = fn(&Pk, &[u8], &[u8], &Sig) -> bool;

            /// The libraries that take the seed and the signing randomness from the caller (byte-identical outputs).
            #[allow(unused_mut)]
            pub fn seeded() -> Vec<(&'static str, Kg, Sg, Vf)> {
                let mut v: Vec<(&'static str, Kg, Sg, Vf)> = vec![
                    ("ours", ours_keygen, ours_sign, ours_verify),
                    ("rustcrypto", rc_keygen, rc_sign, rc_verify),
                    ("libcrux-portable", lcp_keygen, lcp_sign, lcp_verify),
                    (libcrux_simd(), lcd_keygen, lcd_sign, lcd_verify),
                    ("fips204", f204_keygen, f204_sign, f204_verify),
                    (liboqs_name(), oqs_keygen, oqs_sign, oqs_verify),
                    ("mldsa-native-portable", mnp_keygen, mnp_sign, mnp_verify),
                ];
                #[cfg(xb_mn_avx2)]
                if have_mldsa_native_avx2() {
                    v.push(("mldsa-native-avx2", mna_keygen, mna_sign, mna_verify));
                }
                #[cfg(xb_mn_neon)]
                v.push(("mldsa-native-neon", mnn_keygen, mnn_sign, mnn_verify));
                v
            }

            /// The interop gate for this set. Panics (INTEROP FAIL) on the first disagreement; returns the summary line.
            pub fn interop() -> String {
                let libs = seeded();
                let mut r = Rng::new("interop", $lvl);
                let mut nchecks = 0usize;
                // 1. Same seed, same keys: every seeded library's keygen equals ours byte for byte (aws-lc-rs too, from_seed).
                let seeds: Vec<[u8; 32]> = (0..8).map(|_| r.bytes()).collect();
                for s in &seeds {
                    let (pk, sk) = ours_keygen(s);
                    for (name, kg, _, _) in &libs[1..] {
                        let (p2, s2) = kg(s);
                        check(p2 == pk && s2 == sk, || format!("ML-DSA-{}: {name} keygen differs from ours", $lvl));
                        nchecks += 1;
                    }
                    let (p2, s2) = aws_keygen(s);
                    check(p2 == pk && s2 == sk, || format!("ML-DSA-{}: aws-lc-rs keygen differs from ours", $lvl));
                    nchecks += 1;
                }
                // 2. Libraries that only generate keys from their own RNG: their key pairs are consistent under ours
                //    (pk_from_sk gives back their pk, and the secret key is well formed).
                for (name, kg) in [(pqcrypto_simd(), pqd_keygen as fn() -> (Pk, Sk)), ("pqcrypto-clean", pqc_keygen)] {
                    for _ in 0..4 {
                        let (pk, sk) = kg();
                        check(api::$wf(&sk) && api::$pfs(&sk) == Some(pk), || format!("ML-DSA-{}: {name} key pair rejected by ours", $lvl));
                        nchecks += 1;
                        // their key, our signature, their verify; their signature, our verify
                        let m = r.bytes::<40>();
                        let ours_sig = ours_sign(&sk, &m, b"k", &r.bytes());
                        let theirs = if name == "pqcrypto-clean" { pqc_sign(&sk, &m, b"k") } else { pqd_sign(&sk, &m, b"k") };
                        let theirs_ok = if name == "pqcrypto-clean" { pqc_verify(&pk, &m, b"k", &ours_sig) } else { pqd_verify(&pk, &m, b"k", &ours_sig) };
                        check(theirs_ok && ours_verify(&pk, &m, b"k", &theirs), || format!("ML-DSA-{}: {name} keys do not round-trip with ours", $lvl));
                        nchecks += 1;
                    }
                }
                let (pk, sk) = ours_keygen(&seeds[0]);
                let mut ctx255 = [0u8; 255];
                r.fill(&mut ctx255);
                let msgs: Vec<Vec<u8>> = vec![vec![], vec![0x61], r.bytes::<64>().to_vec(), (0..1000).map(|i| i as u8).collect()];
                let ctxs: Vec<&[u8]> = vec![b"", b"c", &ctx255];
                let mut hedged_differ = [true; 3];
                for m in &msgs {
                    for ctx in &ctxs {
                        for rnd in [ZERO, r.bytes()] {
                            // 3. Same key, message, context and randomness, same signature: deterministic (rnd = 0) and
                            //    hedged with caller-given rnd.
                            let sig = ours_sign(&sk, m, ctx, &rnd);
                            for (name, _, sg, _) in &libs[1..] {
                                check(sg(&sk, m, ctx, &rnd) == sig, || format!("ML-DSA-{}: {name} signature differs from ours (|m|={}, |ctx|={})", $lvl, m.len(), ctx.len()));
                                nchecks += 1;
                            }
                            // 4. Everyone verifies ours; everyone rejects it with one bit flipped and under another context.
                            let mut bad = sig;
                            bad[$SIG / 2] ^= 0x10;
                            let other: &[u8] = if ctx.is_empty() { b"c" } else { b"" };
                            let mut verifiers: Vec<(&str, Box<dyn Fn(&[u8], &Sig) -> bool>)> = libs
                                .iter()
                                .map(|(n, _, _, vf)| {
                                    let vf = *vf;
                                    let pk = pk;
                                    let m = m.clone();
                                    (*n, Box::new(move |c: &[u8], s: &Sig| vf(&pk, &m, c, s)) as Box<dyn Fn(&[u8], &Sig) -> bool>)
                                })
                                .collect();
                            {
                                let m2 = m.clone();
                                verifiers.push((pqcrypto_simd(), Box::new(move |c: &[u8], s: &Sig| pqd_verify(&pk, &m2, c, s))));
                                let m3 = m.clone();
                                verifiers.push(("pqcrypto-clean", Box::new(move |c: &[u8], s: &Sig| pqc_verify(&pk, &m3, c, s))));
                            }
                            for (name, v) in &verifiers {
                                check(v(ctx, &sig), || format!("ML-DSA-{}: {name} rejects our signature", $lvl));
                                check(!v(ctx, &bad), || format!("ML-DSA-{}: {name} accepts a tampered signature", $lvl));
                                check(!v(other, &sig), || format!("ML-DSA-{}: {name} accepts our signature under another context", $lvl));
                                nchecks += 3;
                            }
                            if ctx.is_empty() {
                                check(aws_verify(&pk, m, &sig) && !aws_verify(&pk, m, &bad), || format!("ML-DSA-{}: aws-lc-rs verify disagrees", $lvl));
                                nchecks += 2;
                            }
                            // 5. Libraries that sign with their own RNG: ours (and the seeded libraries) verify their signatures.
                            let mut own: Vec<(&str, Sig)> = vec![(pqcrypto_simd(), pqd_sign(&sk, m, ctx)), ("pqcrypto-clean", pqc_sign(&sk, m, ctx))];
                            if ctx.is_empty() {
                                own.push(("aws-lc-rs", aws_sign(&sk, m)));
                            }
                            for (i, (name, s)) in own.iter().enumerate() {
                                for (vn, _, _, vf) in &libs {
                                    check(vf(&pk, m, ctx, s), || format!("ML-DSA-{}: {vn} rejects a {name} signature", $lvl));
                                    nchecks += 1;
                                }
                                // hedged: two signatures of the same input differ
                                let again = match i { 0 => pqd_sign(&sk, m, ctx), 1 => pqc_sign(&sk, m, ctx), _ => aws_sign(&sk, m) };
                                hedged_differ[i] &= again != *s;
                            }
                        }
                    }
                }
                check(hedged_differ.iter().all(|x| *x), || format!("ML-DSA-{}: an internal-RNG signer repeated a signature", $lvl));
                let names: Vec<&str> = libs.iter().map(|l| l.0).collect();
                format!(
                    "ML-DSA-{}: {nchecks} checks passed; byte-identical keygen and signatures (rnd = 0 and given rnd, |ctx| 0/1/255): {}, aws-lc-rs (keygen; empty ctx only); \
                     cross-verify incl. {} and pqcrypto-clean (keys and signatures from their own RNG) and aws-lc-rs (hedged, own RNG)",
                    $lvl,
                    names[1..].join(", "),
                    pqcrypto_simd()
                )
            }

            pub fn build() -> SetData {
                let mut r = Rng::new("inputs", $lvl);
                let seeds: Vec<[u8; 32]> = (0..NSEED).map(|_| r.bytes()).collect();
                let key_seed: [u8; 32] = r.bytes();
                let msgs: Vec<Vec<u8>> = (0..NMSG).map(|_| r.bytes::<MSG_LEN>().to_vec()).collect();
                let rnd_h: Vec<[u8; 32]> = (0..NMSG).map(|_| r.bytes()).collect();
                let (pk, sk) = ours_keygen(&key_seed);
                let sig_det = msgs.iter().map(|m| ours_sign(&sk, m, CTX, &ZERO).to_vec()).collect();
                SetData { seeds, msgs, rnd_h, pk: pk.to_vec(), sk: sk.to_vec(), sig_det }
            }

            /// The timed cells: the one-shot comparison (impl names without '+') and the extras (impl names with '+').
            /// Only the cells whose impl name `keep` accepts are built, so a process that times one implementation runs no
            /// other library's setup code (bench/xlib/README.md, "Upper register state"). aws-lc-rs's cached key pair is
            /// built on first use unless `eager` (the old behavior, kept as a diagnostic: its setup runs aws-lc's AVX2
            /// assembly, which returns without `vzeroupper`).
            pub fn cells<'a>(d: &'a SetData, keep: &dyn Fn(&str) -> bool, eager: bool) -> Vec<Cell<'a>> {
                let mut c: Vec<Cell<'a>> = vec![];
                let pk: &'a Pk = d.pk.as_slice().try_into().unwrap();
                let sk: &'a Sk = d.sk.as_slice().try_into().unwrap();
                let sig = |i: usize| -> &'a Sig { d.sig_det[i].as_slice().try_into().unwrap() };
                let kgtag = |(p, s): (Pk, Sk)| tag(&p) ^ tag(&s);

                // One-shot, bytes in and bytes out, for the libraries that take seed and rnd from the caller.
                for (name, kg, sg, vf) in seeded() {
                    if !keep(name) {
                        continue;
                    }
                    cell(&mut c, name, "keygen", true, NSEED, move |i| kgtag(kg(&d.seeds[i])));
                    cell(&mut c, name, "sign-det", true, NMSG, move |i| tag(&sg(sk, &d.msgs[i], CTX, &ZERO)));
                    cell(&mut c, name, "sign-hedged", true, NMSG, move |i| tag(&sg(sk, &d.msgs[i], CTX, &d.rnd_h[i])));
                    cell(&mut c, name, "verify", true, NMSG, move |i| vf(pk, &d.msgs[i], CTX, sig(i)) as u64);
                }
                // Signing with fresh randomness every call ("sign-rng"): ours with rnd from a PRNG (a few ns per call), to set
                // against the libraries that draw rnd from the OS inside the call. The number of attempts of the rejection loop
                // is then random, with the same distribution for every library; the fixed-input cells above instead run the
                // same attempts in every library.
                if keep("ours") {
                    let mut r = Rng::new("sign-rng", $lvl);
                    cell(&mut c, "ours", "sign-rng", false, NMSG, move |i| tag(&ours_sign(sk, &d.msgs[i], CTX, &r.bytes())));
                }
                // pqcrypto-mldsa: keygen and signing use the OS RNG inside the call (getrandom), so the outputs are not
                // comparable.
                let n = pqcrypto_simd();
                if keep(n) {
                    cell(&mut c, n, "keygen", false, NSEED, move |_| kgtag(pqd_keygen()));
                    cell(&mut c, n, "sign-rng", false, NMSG, move |i| tag(&pqd_sign(sk, &d.msgs[i], CTX)));
                    cell(&mut c, n, "verify", true, NMSG, move |i| pqd_verify(pk, &d.msgs[i], CTX, sig(i)) as u64);
                }
                if keep("pqcrypto-clean") {
                    cell(&mut c, "pqcrypto-clean", "keygen", false, NSEED, move |_| kgtag(pqc_keygen()));
                    cell(&mut c, "pqcrypto-clean", "sign-rng", false, NMSG, move |i| tag(&pqc_sign(sk, &d.msgs[i], CTX)));
                    cell(&mut c, "pqcrypto-clean", "verify", true, NMSG, move |i| pqc_verify(pk, &d.msgs[i], CTX, sig(i)) as u64);
                }
                // aws-lc-rs: keygen from the seed, exporting the expanded secret key like everyone else; hedged signing only.
                if keep("aws-lc-rs") {
                    cell(&mut c, "aws-lc-rs", "keygen", true, NSEED, move |i| kgtag(aws_keygen(&d.seeds[i])));
                    cell(&mut c, "aws-lc-rs", "sign-rng", false, NMSG, move |i| tag(&aws_sign(sk, &d.msgs[i])));
                    cell(&mut c, "aws-lc-rs", "verify", true, NMSG, move |i| aws_verify(pk, &d.msgs[i], sig(i)) as u64);
                }

                // ---- extras: decoded/prepared key objects built once, outside the timed call -------------------------
                if keep("ours+verifying-key") {
                    cell(&mut c, "ours+verifying-key", "build-vk", false, NMSG, move |_| {
                        std::hint::black_box(api::$vkf(std::hint::black_box(pk)));
                        1
                    });
                }
                if keep("ours+signing-key") {
                    cell(&mut c, "ours+signing-key", "build-sk", false, NMSG, move |_| {
                        std::hint::black_box(api::$skf(std::hint::black_box(sk)));
                        1
                    });
                }
                if keep("ours+prepared-vk") {
                    let vk = Box::new(api::$vkf(pk));
                    cell(&mut c, "ours+prepared-vk", "verify", true, NMSG, move |i| api::$vpf(&vk, &d.msgs[i], CTX, sig(i)) as u64);
                }
                if keep("ours+prepared-sk") {
                    let ssk = Box::new(api::$skf(sk));
                    let ssk2 = Box::new(api::$skf(sk));
                    cell(&mut c, "ours+prepared-sk", "sign-det", true, NMSG, move |i| tag(&api::$spf(&ssk, &d.msgs[i], CTX, &ZERO).unwrap()));
                    cell(&mut c, "ours+prepared-sk", "sign-hedged", true, NMSG, move |i| tag(&api::$spf(&ssk2, &d.msgs[i], CTX, &d.rnd_h[i]).unwrap()));
                    let ssk3 = Box::new(api::$skf(sk));
                    let mut r = Rng::new("sign-rng-prepared", $lvl);
                    cell(&mut c, "ours+prepared-sk", "sign-rng", false, NMSG, move |i| tag(&api::$spf(&ssk3, &d.msgs[i], CTX, &r.bytes()).unwrap()));
                }
                if keep("rustcrypto+cached-sk") {
                    let (e1, e2) = (rc_esk(sk), rc_esk(sk));
                    cell(&mut c, "rustcrypto+cached-sk", "sign-det", true, NMSG, move |i| tag(rc_sign_with(&e1, &d.msgs[i], CTX, &ZERO).as_slice()));
                    cell(&mut c, "rustcrypto+cached-sk", "sign-hedged", true, NMSG, move |i| tag(rc_sign_with(&e2, &d.msgs[i], CTX, &d.rnd_h[i]).as_slice()));
                }
                if keep("rustcrypto+cached-vk") {
                    let vk = rc_vk(pk);
                    cell(&mut c, "rustcrypto+cached-vk", "verify", true, NMSG, move |i| rc_verify_with(&vk, &d.msgs[i], CTX, sig(i)) as u64);
                }
                if keep("rustcrypto+seed-only") {
                    // the seed form RustCrypto recommends: keygen without encoding the expanded secret key
                    cell(&mut c, "rustcrypto+seed-only", "keygen", false, NSEED, move |i| {
                        let k = ml_dsa::SigningKey::<$P>::from_seed(&ml_dsa::Seed::from(d.seeds[i]));
                        tag(rc_pk_of(&k).encode().as_slice())
                    });
                }
                if keep("fips204+cached-sk") {
                    let k1 = fips204::$f::PrivateKey::try_from_bytes(*sk).unwrap();
                    let k2 = fips204::$f::PrivateKey::try_from_bytes(*sk).unwrap();
                    cell(&mut c, "fips204+cached-sk", "sign-det", true, NMSG, move |i| tag(&k1.try_sign_with_seed(&ZERO, &d.msgs[i], CTX).unwrap()));
                    cell(&mut c, "fips204+cached-sk", "sign-hedged", true, NMSG, move |i| tag(&k2.try_sign_with_seed(&d.rnd_h[i], &d.msgs[i], CTX).unwrap()));
                }
                if keep("fips204+cached-vk") {
                    let kv = fips204::$f::PublicKey::try_from_bytes(*pk).unwrap();
                    cell(&mut c, "fips204+cached-vk", "verify", true, NMSG, move |i| kv.verify(&d.msgs[i], sig(i), CTX) as u64);
                }
                if keep("aws-lc-rs+key-pair") {
                    // aws-lc-rs's one-shot sign builds the key pair from the raw secret key on every call, and that runs
                    // mldsa-native's pk_from_sk (recompute and check the public key); this cell times that step alone.
                    cell(&mut c, "aws-lc-rs+key-pair", "build-sk", false, NMSG, move |_| {
                        std::hint::black_box(aws_lc_rs::signature::PqdsaKeyPair::from_raw_private_key(&$AS, std::hint::black_box(sk)).unwrap());
                        1
                    });
                }
                if keep("aws-lc-rs+cached-sk") {
                    let new_kp = move || aws_lc_rs::signature::PqdsaKeyPair::from_raw_private_key(&$AS, sk).unwrap();
                    // built on the first (warm-up) call, not here: building it runs aws-lc's AVX2 assembly
                    let mut kp = if eager { Some(new_kp()) } else { None };
                    cell(&mut c, "aws-lc-rs+cached-sk", "sign-rng", false, NMSG, move |i| {
                        let kp = kp.get_or_insert_with(new_kp);
                        let mut s = [0u8; $SIG];
                        assert_eq!(kp.sign(&d.msgs[i], &mut s).unwrap(), $SIG);
                        tag(&s)
                    });
                }
                if keep("aws-lc-rs+no-sk-export") {
                    cell(&mut c, "aws-lc-rs+no-sk-export", "keygen", false, NSEED, move |i| {
                        use aws_lc_rs::signature::KeyPair;
                        let kp = aws_lc_rs::signature::PqdsaKeyPair::from_seed(&$AS, &d.seeds[i]).unwrap();
                        tag(kp.public_key().as_ref())
                    });
                }
                c
            }

            /// Stack cells: (impl, op, closure). Each closure runs the operation once on prepared inputs.
            pub fn stack_cells() -> Vec<(String, &'static str, Box<dyn FnMut() + Send>)> {
                let mut v: Vec<(String, &'static str, Box<dyn FnMut() + Send>)> = vec![];
                let seed = [0x42u8; 32];
                let (pk, sk) = ours_keygen(&seed);
                let m = b"stack measurement message".to_vec();
                let sig = ours_sign(&sk, &m, CTX, &ZERO);
                for (name, kg, sg, vf) in seeded() {
                    v.push((name.to_string(), "keygen", Box::new(move || { std::hint::black_box(kg(std::hint::black_box(&seed))); })));
                    let m2 = m.clone();
                    v.push((name.to_string(), "sign-det", Box::new(move || { std::hint::black_box(sg(std::hint::black_box(&sk), &m2, CTX, &ZERO)); })));
                    let m3 = m.clone();
                    v.push((name.to_string(), "verify", Box::new(move || { assert!(vf(std::hint::black_box(&pk), &m3, CTX, &sig)); })));
                }
                let n = pqcrypto_simd().to_string();
                v.push((n.clone(), "keygen", Box::new(|| { std::hint::black_box(pqd_keygen()); })));
                let m2 = m.clone();
                v.push((n.clone(), "sign-rng", Box::new(move || { std::hint::black_box(pqd_sign(std::hint::black_box(&sk), &m2, CTX)); })));
                let m3 = m.clone();
                v.push((n, "verify", Box::new(move || { assert!(pqd_verify(std::hint::black_box(&pk), &m3, CTX, &sig)); })));
                v.push(("pqcrypto-clean".into(), "keygen", Box::new(|| { std::hint::black_box(pqc_keygen()); })));
                let m2 = m.clone();
                v.push(("pqcrypto-clean".into(), "sign-rng", Box::new(move || { std::hint::black_box(pqc_sign(std::hint::black_box(&sk), &m2, CTX)); })));
                let m3 = m.clone();
                v.push(("pqcrypto-clean".into(), "verify", Box::new(move || { assert!(pqc_verify(std::hint::black_box(&pk), &m3, CTX, &sig)); })));
                v.push(("aws-lc-rs".into(), "keygen", Box::new(move || { std::hint::black_box(aws_keygen(std::hint::black_box(&seed))); })));
                let m2 = m.clone();
                v.push(("aws-lc-rs".into(), "sign-rng", Box::new(move || { std::hint::black_box(aws_sign(std::hint::black_box(&sk), &m2)); })));
                let m3 = m.clone();
                v.push(("aws-lc-rs".into(), "verify", Box::new(move || { assert!(aws_verify(std::hint::black_box(&pk), &m3, &sig)); })));
                // ours, prepared keys: building them and using them
                v.push(("ours+verifying-key".into(), "build-vk", Box::new(move || { std::hint::black_box(api::$vkf(std::hint::black_box(&pk))); })));
                v.push(("ours+signing-key".into(), "build-sk", Box::new(move || { std::hint::black_box(api::$skf(std::hint::black_box(&sk))); })));
                let vk = Box::new(api::$vkf(&pk));
                let m3 = m.clone();
                v.push(("ours+prepared-vk".into(), "verify", Box::new(move || { assert!(api::$vpf(std::hint::black_box(&vk), &m3, CTX, &sig)); })));
                let ssk = Box::new(api::$skf(&sk));
                let m2 = m.clone();
                v.push(("ours+prepared-sk".into(), "sign-det", Box::new(move || { std::hint::black_box(api::$spf(std::hint::black_box(&ssk), &m2, CTX, &ZERO)); })));
                v
            }
        }
    };
}

set!(s44, 44, 1312, 2560, 2420,
    ours: (keygen_44, sign_44, verify_44, pk_from_sk_44, sk_is_well_formed_44, verifying_key_44, verify_prepared_44, signing_key_44, sign_prepared_44),
    rc: ml_dsa::MlDsa44,
    lc: (ml_dsa_44, MLDSA44SigningKey, MLDSA44VerificationKey, MLDSA44Signature),
    f204: ml_dsa_44,
    pq: (mldsa44, PQCLEAN_MLDSA44_CLEAN_crypto_sign_keypair, PQCLEAN_MLDSA44_CLEAN_crypto_sign_signature_ctx, PQCLEAN_MLDSA44_CLEAN_crypto_sign_verify_ctx),
    oqs: (OQS_SIG_ml_dsa_44_keypair, OQS_SIG_ml_dsa_44_sign_with_ctx_str, OQS_SIG_ml_dsa_44_verify_with_ctx_str),
    aws: (aws_lc_rs::signature::ML_DSA_44, aws_lc_rs::signature::ML_DSA_44_SIGNING));
set!(s65, 65, 1952, 4032, 3309,
    ours: (keygen_65, sign_65, verify_65, pk_from_sk_65, sk_is_well_formed_65, verifying_key_65, verify_prepared_65, signing_key_65, sign_prepared_65),
    rc: ml_dsa::MlDsa65,
    lc: (ml_dsa_65, MLDSA65SigningKey, MLDSA65VerificationKey, MLDSA65Signature),
    f204: ml_dsa_65,
    pq: (mldsa65, PQCLEAN_MLDSA65_CLEAN_crypto_sign_keypair, PQCLEAN_MLDSA65_CLEAN_crypto_sign_signature_ctx, PQCLEAN_MLDSA65_CLEAN_crypto_sign_verify_ctx),
    oqs: (OQS_SIG_ml_dsa_65_keypair, OQS_SIG_ml_dsa_65_sign_with_ctx_str, OQS_SIG_ml_dsa_65_verify_with_ctx_str),
    aws: (aws_lc_rs::signature::ML_DSA_65, aws_lc_rs::signature::ML_DSA_65_SIGNING));
set!(s87, 87, 2592, 4896, 4627,
    ours: (keygen_87, sign_87, verify_87, pk_from_sk_87, sk_is_well_formed_87, verifying_key_87, verify_prepared_87, signing_key_87, sign_prepared_87),
    rc: ml_dsa::MlDsa87,
    lc: (ml_dsa_87, MLDSA87SigningKey, MLDSA87VerificationKey, MLDSA87Signature),
    f204: ml_dsa_87,
    pq: (mldsa87, PQCLEAN_MLDSA87_CLEAN_crypto_sign_keypair, PQCLEAN_MLDSA87_CLEAN_crypto_sign_signature_ctx, PQCLEAN_MLDSA87_CLEAN_crypto_sign_verify_ctx),
    oqs: (OQS_SIG_ml_dsa_87_keypair, OQS_SIG_ml_dsa_87_sign_with_ctx_str, OQS_SIG_ml_dsa_87_verify_with_ctx_str),
    aws: (aws_lc_rs::signature::ML_DSA_87, aws_lc_rs::signature::ML_DSA_87_SIGNING));
