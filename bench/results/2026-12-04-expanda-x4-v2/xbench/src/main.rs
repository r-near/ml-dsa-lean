//! pk_from_sk_{44,65,87} and signing_key_{44,65,87} timing with bench/'s `measure` (same options and ROW format as
//! bench/src/bin/bench.rs), plus bench's own aws-lc-rs keygen and verify cells, reported as impl `aws-lc-rs-x`: the
//! same aws-lc-rs code in both trees' binaries, so it is the control for the two ml-dsa-lean rows of this binary.
//! Options as bench: --rounds, --lat, --round-secs, --label, --sets 44,65,87.
use ml_dsa_bench::cells::{build_set, cells_for};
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
    let sets: Vec<u32> = opt("--sets").map(|s| s.split(',').map(|x| x.parse().unwrap()).collect()).unwrap_or(vec![44, 65, 87]);
    let row = |set: u32, op: &str, imp: &str, st: &ml_dsa_bench::Stats, n: usize| {
        println!(
            "ROW\t{label}\t{set}\t{op}\t{imp}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{}\t{}\t{}",
            st.median, st.mean, st.min, st.max, st.p10, st.p50, st.p90, st.p99, st.rounds, st.reps, n
        );
    };
    macro_rules! set {
        ($set:expr, $kg:ident, $pfs:ident, $skf:ident) => {{
            if sets.contains(&$set) {
            let keys: Vec<_> = (0..NSEED).map(|i| api::$kg(&Rng::new("pkfs", i as u64).bytes::<32>())).collect();
            let mut f = |i: usize| tag(&api::$pfs(black_box(&keys[i].1)).unwrap());
            let (st, out) = measure(NSEED, rounds, lat, 0.3, round_secs, &mut f);
            for i in 0..NSEED {
                assert_eq!(out[i], tag(&keys[i].0), "pk_from_sk_{} disagrees with keygen", $set);
            }
            row($set, "pk-from-sk", "ours", &st, NSEED);
            let mut g = |i: usize| {
                black_box(api::$skf(black_box(&keys[i].1)));
                1
            };
            let (st, _) = measure(NSEED, rounds, lat, 0.3, round_secs, &mut g);
            row($set, "signing-key", "ours", &st, NSEED);
            let d = build_set($set);
            for c in cells_for($set, &d).iter_mut() {
                if c.imp == "aws-lc-rs" && (c.group == "keygen" || c.group == "verify") {
                    let (st, _) = measure(c.n, rounds, lat, 0.3, round_secs, &mut *c.f);
                    row($set, c.group, "aws-lc-rs-x", &st, c.n);
                }
            }
            }
        }};
    }
    set!(44, keygen_44, pk_from_sk_44, signing_key_44);
    set!(65, keygen_65, pk_from_sk_65, signing_key_65);
    set!(87, keygen_87, pk_from_sk_87, signing_key_87);
}
