//! pk_from_sk_{44,65,87} timing with bench/'s `measure` (same options and ROW format as bench/src/bin/bench.rs).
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
    macro_rules! set {
        ($set:expr, $kg:ident, $pfs:ident) => {{
            let keys: Vec<_> = (0..NSEED).map(|i| api::$kg(&Rng::new("pkfs", i as u64).bytes::<32>())).collect();
            let mut f = |i: usize| tag(&api::$pfs(black_box(&keys[i].1)).unwrap());
            let (st, out) = measure(NSEED, rounds, lat, 0.3, round_secs, &mut f);
            for i in 0..NSEED {
                assert_eq!(out[i], tag(&keys[i].0), "pk_from_sk_{} disagrees with keygen", $set);
            }
            println!(
                "ROW\t{label}\t{}\tpk-from-sk\tours\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{}\t{}\t{}",
                $set, st.median, st.mean, st.min, st.max, st.p10, st.p50, st.p90, st.p99, st.rounds, st.reps, NSEED
            );
        }};
    }
    set!(44, keygen_44, pk_from_sk_44);
    set!(65, keygen_65, pk_from_sk_65);
    set!(87, keygen_87, pk_from_sk_87);
}
