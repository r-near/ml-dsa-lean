//! pk_from_sk_{44,65,87} and signing_key_{44,65,87} timing with bench/'s `measure` (same options and ROW format as
//! bench/src/bin/bench.rs). With `zeroize` both are the stack-clearing wrappers. `signing_key` builds the key into a `Box`,
//! as the api docs recommend; the timing includes the allocation and the drop (which wipes the key under `zeroize`).
use ml_dsa_bench::{Rng, measure, tag};
use ml_dsa_lean::api;
use std::hint::black_box;

const NSEED: usize = 16;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let opt = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let rounds: usize = opt("--rounds").map(|s| s.parse().unwrap()).unwrap_or(15);
    let lat: usize = opt("--lat").map(|s| s.parse().unwrap()).unwrap_or(3);
    let round_secs: f64 = opt("--round-secs").map(|s| s.parse().unwrap()).unwrap_or(0.12);
    let label = opt("--label").unwrap_or_default();
    macro_rules! row {
        ($set:expr, $op:literal, $st:expr) => {{
            let st = $st;
            println!(
                "ROW\t{label}\t{}\t{}\tours\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{}\t{}\t{}",
                $set, $op, st.median, st.mean, st.min, st.max, st.p10, st.p50, st.p90, st.p99, st.rounds, st.reps, NSEED
            );
        }};
    }
    macro_rules! set {
        ($set:expr, $kg:ident, $pfs:ident, $skey:ident, $sp:ident, $sign:ident) => {{
            let keys: Vec<_> = (0..NSEED).map(|i| api::$kg(&Rng::new("zs", i as u64).bytes::<32>())).collect();
            let mut f = |i: usize| tag(&api::$pfs(black_box(&keys[i].1)).unwrap());
            let (st, out) = measure(NSEED, rounds, lat, 0.3, round_secs, &mut f);
            for i in 0..NSEED {
                assert_eq!(out[i], tag(&keys[i].0), "pk_from_sk_{} disagrees with keygen", $set);
            }
            row!($set, "pk-from-sk", st);
            let mut g = |i: usize| {
                let k = Box::new(api::$skey(black_box(&keys[i].1)));
                black_box(&k);
                i as u64
            };
            let (st, _) = measure(NSEED, rounds, lat, 0.3, round_secs, &mut g);
            row!($set, "signing-key", st);
            // The keys are usable: a prepared signature equals the one-shot one.
            let k = Box::new(api::$skey(&keys[0].1));
            assert_eq!(api::$sp(&k, b"zsbench", b"", &[0u8; 32]), api::$sign(&keys[0].1, b"zsbench", b"", &[0u8; 32]));
        }};
    }
    set!(44, keygen_44, pk_from_sk_44, signing_key_44, sign_prepared_44, sign_44);
    set!(65, keygen_65, pk_from_sk_65, signing_key_65, sign_prepared_65, sign_65);
    set!(87, keygen_87, pk_from_sk_87, signing_key_87, sign_prepared_87, sign_87);
}
