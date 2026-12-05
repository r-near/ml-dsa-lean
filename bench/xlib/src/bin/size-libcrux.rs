//! Binary-size probe (xb.sh size): ML-DSA-65 keygen, sign and verify through one library, inputs from the command line
//! so nothing is constant-folded. The size of this stripped binary minus size-none's is the library's contribution.

use libcrux_ml_dsa::ml_dsa_65 as l;
fn main() {
    let a: Vec<u8> = std::env::args().nth(1).unwrap_or_default().into_bytes();
    let mut seed = [0u8; 32];
    for (i, b) in a.iter().take(32).enumerate() {
        seed[i] = *b;
    }
    let m = a.as_slice();
    let kp = l::generate_key_pair(seed);
    let sig = l::sign(&kp.signing_key, m, b"", seed).unwrap();
    println!("{}", l::verify(&kp.verification_key, m, b"", &sig).is_ok());
}
