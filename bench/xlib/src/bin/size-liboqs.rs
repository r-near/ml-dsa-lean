//! Binary-size probe (xb.sh size): ML-DSA-65 keygen, sign and verify through one library, inputs from the command line
//! so nothing is constant-folded. The size of this stripped binary minus size-none's is the library's contribution.

use oqs_sys::sig::*;
fn main() {
    let a: Vec<u8> = std::env::args().nth(1).unwrap_or_default().into_bytes();
    let mut seed = [0u8; 32];
    for (i, b) in a.iter().take(32).enumerate() {
        seed[i] = *b;
    }
    let m = a.as_slice();
    let (mut pk, mut sk, mut sig) = ([0u8; 1952], [0u8; 4032], [0u8; 3309]);
    let mut len = 0usize;
    unsafe {
        oqs_sys::common::OQS_init();
        OQS_SIG_ml_dsa_65_keypair(pk.as_mut_ptr(), sk.as_mut_ptr());
        OQS_SIG_ml_dsa_65_sign_with_ctx_str(sig.as_mut_ptr(), &mut len, m.as_ptr(), m.len(), b"".as_ptr(), 0, sk.as_ptr());
        let ok = OQS_SIG_ml_dsa_65_verify_with_ctx_str(m.as_ptr(), m.len(), sig.as_ptr(), len, b"".as_ptr(), 0, pk.as_ptr());
        println!("{} {}", ok == oqs_sys::common::OQS_STATUS::OQS_SUCCESS, seed[0]);
    }
}
