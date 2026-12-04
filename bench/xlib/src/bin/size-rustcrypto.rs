//! Binary-size probe (xb.sh size): ML-DSA-65 keygen, sign and verify through one library, inputs from the command line
//! so nothing is constant-folded. The size of this stripped binary minus size-none's is the library's contribution.
#![allow(deprecated)]
fn main() {
    let a: Vec<u8> = std::env::args().nth(1).unwrap_or_default().into_bytes();
    let mut seed = [0u8; 32];
    for (i, b) in a.iter().take(32).enumerate() {
        seed[i] = *b;
    }
    let m = a.as_slice();
    type P = ml_dsa::MlDsa65;
    let k = ml_dsa::SigningKey::<P>::from_seed(&ml_dsa::Seed::from(seed));
    let skb = k.expanded_key().to_expanded();
    // the public key from_seed already built (with `alloc`), as the xbench keygen cell takes it
    let pkb = AsRef::<ml_dsa::VerifyingKey<P>>::as_ref(&k).encode();
    let e = ml_dsa::ExpandedSigningKey::<P>::from_expanded(&skb);
    let sig = e.sign_internal(&[&[0u8, 0][..], m], &ml_dsa::B32::from(seed)).encode();
    let vk = ml_dsa::VerifyingKey::<P>::decode(&pkb);
    let s = ml_dsa::Signature::<P>::try_from(sig.as_slice()).unwrap();
    println!("{}", vk.verify_with_context(m, b"", &s));
}
