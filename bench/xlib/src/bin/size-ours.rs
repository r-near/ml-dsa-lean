//! Binary-size probe (xb.sh size): ML-DSA-65 keygen, sign and verify through one library, inputs from the command line
//! so nothing is constant-folded. The size of this stripped binary minus size-none's is the library's contribution.

use ml_dsa_lean::api;
fn main() {
    let a: Vec<u8> = std::env::args().nth(1).unwrap_or_default().into_bytes();
    let mut seed = [0u8; 32];
    for (i, b) in a.iter().take(32).enumerate() {
        seed[i] = *b;
    }
    let m = a.as_slice();
    let (pk, sk) = api::keygen_65(&seed);
    let sig = api::sign_65(&sk, m, b"", &seed).unwrap();
    println!("{}", api::verify_65(&pk, m, b"", &sig));
}
