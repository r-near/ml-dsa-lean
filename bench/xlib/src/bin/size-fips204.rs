//! Binary-size probe (xb.sh size): ML-DSA-65 keygen, sign and verify through one library, inputs from the command line
//! so nothing is constant-folded. The size of this stripped binary minus size-none's is the library's contribution.

use fips204::ml_dsa_65 as f;
use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
fn main() {
    let a: Vec<u8> = std::env::args().nth(1).unwrap_or_default().into_bytes();
    let mut seed = [0u8; 32];
    for (i, b) in a.iter().take(32).enumerate() {
        seed[i] = *b;
    }
    let m = a.as_slice();
    let (pk, sk) = f::KG::keygen_from_seed(&seed);
    let (pkb, skb) = (pk.into_bytes(), sk.into_bytes());
    let sig = f::PrivateKey::try_from_bytes(skb).unwrap().try_sign_with_seed(&seed, m, b"").unwrap();
    println!("{}", f::PublicKey::try_from_bytes(pkb).unwrap().verify(m, &sig, b""));
}
