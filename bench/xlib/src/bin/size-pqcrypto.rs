//! Binary-size probe (xb.sh size): ML-DSA-65 keygen, sign and verify through one library, inputs from the command line
//! so nothing is constant-folded. The size of this stripped binary minus size-none's is the library's contribution.

use pqcrypto_mldsa::mldsa65 as p;
fn main() {
    let a: Vec<u8> = std::env::args().nth(1).unwrap_or_default().into_bytes();
    let mut seed = [0u8; 32];
    for (i, b) in a.iter().take(32).enumerate() {
        seed[i] = *b;
    }
    let m = a.as_slice();
    let (pk, sk) = p::keypair();
    let sig = p::detached_sign_ctx(m, b"", &sk);
    println!("{} {}", p::verify_detached_signature_ctx(&sig, m, b"", &pk).is_ok(), seed[0]);
}
