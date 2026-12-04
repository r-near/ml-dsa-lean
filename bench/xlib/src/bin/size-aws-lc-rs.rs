//! Binary-size probe (xb.sh size): ML-DSA-65 keygen, sign and verify through one library, inputs from the command line
//! so nothing is constant-folded. The size of this stripped binary minus size-none's is the library's contribution.

use aws_lc_rs::signature::{KeyPair, PqdsaKeyPair, UnparsedPublicKey, ML_DSA_65, ML_DSA_65_SIGNING};
fn main() {
    let a: Vec<u8> = std::env::args().nth(1).unwrap_or_default().into_bytes();
    let mut seed = [0u8; 32];
    for (i, b) in a.iter().take(32).enumerate() {
        seed[i] = *b;
    }
    let m = a.as_slice();
    let kp = PqdsaKeyPair::from_seed(&ML_DSA_65_SIGNING, &seed).unwrap();
    let mut sig = [0u8; 3309];
    kp.sign(m, &mut sig).unwrap();
    println!("{}", UnparsedPublicKey::new(&ML_DSA_65, kp.public_key().as_ref()).verify(m, &sig).is_ok());
}
