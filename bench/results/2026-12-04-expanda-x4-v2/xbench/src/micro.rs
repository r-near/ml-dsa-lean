//! ExpandA alone: the scalar `expand_a` against the 4-way `expand_a_x4` (by value, as KeyGen and pk_from_sk now call it)
//! (by value), `expand_a_into_x4` (inlined, into a reused matrix) and `expand_a_hat_into` (the out-of-line wrapper that
//! KeyGen, pk_from_sk and prepare_sk_into call in the final tree), for the ML-DSA-44/65/87 shapes.
//! The four are timed round by round in turn (interleaved), each round about 20 ms; prints the median, min and max of
//! the per-round means. Needs `--features internals`. Run pinned.
use ml_dsa_lean::sampling::{expand_a, expand_a_hat_into, expand_a_into_x4, expand_a_x4};
use std::hint::black_box;
use std::time::Instant;

fn round(n: usize, f: &mut dyn FnMut()) -> f64 {
    let t = Instant::now();
    for _ in 0..n {
        f();
    }
    t.elapsed().as_nanos() as f64 / n as f64
}

fn shape<const K: usize, const L: usize>(set: u32, rounds: usize) {
    let mut rho = [0u8; 32];
    for (i, b) in rho.iter_mut().enumerate() {
        *b = (i * 37 + 11 + set as usize) as u8;
    }
    let want = expand_a::<K, L>(&rho);
    assert!(expand_a_x4::<K, L>(&rho) == want);
    let mut buf = Box::new([[[0u32; 256]; L]; K]);
    expand_a_into_x4::<K, L>(&rho, &mut buf);
    assert!(*buf == want);
    let mut buf2 = Box::new([[[0u32; 256]; L]; K]);
    expand_a_hat_into::<K, L>(&rho, &mut buf2);
    assert!(*buf2 == want);
    let mut fs: [(&str, Box<dyn FnMut()>); 4] = [
        ("scalar", Box::new(|| {
            black_box(expand_a::<K, L>(black_box(&rho)));
        })),
        ("x4", Box::new(|| {
            black_box(expand_a_x4::<K, L>(black_box(&rho)));
        })),
        ("into_x4", Box::new(move || {
            expand_a_into_x4::<K, L>(black_box(&rho), &mut buf);
            black_box(&buf);
        })),
        ("hat_into", Box::new(move || {
            expand_a_hat_into::<K, L>(black_box(&rho), &mut buf2);
            black_box(&buf2);
        })),
    ];
    // calibrate: iterations per round so the scalar round takes about 20 ms
    let per = round(50, &mut *fs[0].1);
    let n = ((20e6 / per) as usize).max(10);
    for f in fs.iter_mut() {
        round(n, &mut *f.1);
    }
    let m = fs.len();
    let mut v: Vec<Vec<f64>> = vec![vec![]; m];
    for r in 0..rounds {
        for k in 0..m {
            let j = (k + r) % m;
            v[j].push(round(n, &mut *fs[j].1));
        }
    }
    let med = |x: &mut Vec<f64>| {
        x.sort_by(|a, b| a.partial_cmp(b).unwrap());
        (x[x.len() / 2], x[0], x[x.len() - 1])
    };
    let s = med(&mut v[0]);
    for (j, (name, _)) in fs.iter().enumerate() {
        let m = med(&mut v[j]);
        println!(
            "EXPANDA\t{set}\t{name}\tmedian {:.2} us\tmin {:.2}\tmax {:.2}\tscalar/this {:.2}x",
            m.0 / 1000.0, m.1 / 1000.0, m.2 / 1000.0, s.0 / m.0
        );
    }
}

fn main() {
    let rounds: usize = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(31);
    shape::<4, 4>(44, rounds);
    shape::<6, 5>(65, rounds);
    shape::<8, 7>(87, rounds);
}
