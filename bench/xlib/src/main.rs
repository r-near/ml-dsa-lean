//! xbench: ml-dsa-lean against other ML-DSA libraries (BENCHMARKS.md; method in bench/xlib/README.md).
//!
//!   xbench interop            the interop gate only; prints one line per set and INTEROP OK, or panics with INTEROP FAIL
//!   xbench time [options]     the gate, then the timed cells, as ROW lines in bench/'s TSV format
//!   xbench stack              the gate, then the peak stack of each operation (stack painting), as STACK lines
//!
//! Options of `time`: --rounds N (7) --lat N (per-call latency passes, 1) --sets 44,65,87 --only SUBSTR[,SUBSTR...]
//!   --round-secs S (0.12) --warm-secs S (0.3) --label TEXT --shuffle SEED (cell order within a set; 0 keeps the fixed order)
#![allow(deprecated)]

mod libs;
mod oqsrng;
mod stack;

use libs::*;
use ml_dsa_bench::{measure, Rng};
use std::collections::HashMap;
use std::process::Command;

fn sh(cmd: &str, args: &[&str]) -> String {
    Command::new(cmd).args(args).output().map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string()).unwrap_or_default()
}

fn load() -> String {
    let l = std::fs::read_to_string("/proc/loadavg").unwrap_or_default();
    if l.is_empty() { sh("sysctl", &["-n", "vm.loadavg"]) } else { l.split_whitespace().take(3).collect::<Vec<_>>().join(" ") }
}

fn header(label: &str) {
    println!("# xbench label: {label}");
    println!(
        "# build: profile={} opt-level={} target={} rustflags='{}' debug_assertions={}",
        env!("XB_PROFILE"),
        env!("XB_OPT"),
        env!("XB_TARGET"),
        env!("XB_RUSTFLAGS"),
        cfg!(debug_assertions)
    );
    println!("# rustc: {}", env!("XB_RUSTC"));
    println!("# versions: {}", env!("XB_VERSIONS"));
    if cfg!(target_os = "linux") {
        for l in ml_dsa_bench::sysinfo() {
            println!("# {l}");
        }
    } else {
        println!("# cpu: {}", sh("sysctl", &["-n", "machdep.cpu.brand_string"]));
        println!("# os: {} {}", sh("sw_vers", &["-productName"]), sh("sw_vers", &["-productVersion"]));
        println!("# loadavg: {}", load());
    }
    println!(
        "# backends picked at run time: {}, {}, {}, mldsa-native avx2 {}",
        libcrux_simd(),
        pqcrypto_simd(),
        liboqs_name(),
        if have_mldsa_native_avx2() { "yes" } else { "no (portable only)" }
    );
}

fn gate(sets: &[u32]) {
    for &s in sets {
        let line = match s {
            44 => s44::interop(),
            65 => s65::interop(),
            87 => s87::interop(),
            _ => panic!("set must be 44, 65 or 87"),
        };
        println!("# interop {line}");
    }
    println!("# INTEROP OK sets={sets:?}");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let opt = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("");
    let sets: Vec<u32> = opt("--sets").map(|s| s.split(',').map(|x| x.parse().unwrap()).collect()).unwrap_or(vec![44, 65, 87]);
    let label = opt("--label").unwrap_or_default();
    if !matches!(cmd, "interop" | "time" | "stack") {
        eprintln!("usage: xbench interop|time|stack [options] (see the source header)");
        std::process::exit(2);
    }
    oqsrng::init();
    header(&label);
    gate(&sets);
    match cmd {
        "interop" => {}
        "time" => time(&args, &sets, &label),
        "stack" => {
            println!("STACK\tlabel\tset\top\timpl\tbytes");
            for &s in &sets {
                let cells = match s {
                    44 => s44::stack_cells(),
                    65 => s65::stack_cells(),
                    _ => s87::stack_cells(),
                };
                for (imp, op, f) in cells {
                    let b = stack::peak(f);
                    println!("STACK\t{label}\t{s}\t{op}\t{imp}\t{b}");
                }
            }
            println!("# STACK DONE");
        }
        _ => unreachable!(),
    }
}

fn time(args: &[String], sets: &[u32], label: &str) {
    let opt = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    let rounds: usize = opt("--rounds").map(|s| s.parse().unwrap()).unwrap_or(7);
    let lat: usize = opt("--lat").map(|s| s.parse().unwrap()).unwrap_or(1);
    let round_secs: f64 = opt("--round-secs").map(|s| s.parse().unwrap()).unwrap_or(0.12);
    let warm_secs: f64 = opt("--warm-secs").map(|s| s.parse().unwrap()).unwrap_or(0.3);
    let shuffle: u64 = opt("--shuffle").map(|s| s.parse().unwrap()).unwrap_or(0);
    let only = opt("--only");
    println!("# inputs: {NMSG} messages of {MSG_LEN} bytes, empty context, {NSEED} keygen seeds, one key pair per set; rounds={rounds} lat_passes={lat} round_secs={round_secs} warm_secs={warm_secs} shuffle={shuffle}");
    println!("ROW\tlabel\tset\top\timpl\tmedian_ns\tmean_ns\tmin_ns\tmax_ns\tcall_p10\tcall_p50\tcall_p90\tcall_p99\trounds\treps\tn");
    for &set in sets {
        let d = match set {
            44 => s44::build(),
            65 => s65::build(),
            _ => s87::build(),
        };
        let mut cells = match set {
            44 => s44::cells(&d),
            65 => s65::cells(&d),
            _ => s87::cells(&d),
        };
        // ours first in each op (the reference outputs), then the rest in a per-set shuffled order
        if shuffle != 0 {
            let mut r = Rng::new("shuffle", shuffle ^ set as u64);
            for i in (1..cells.len()).rev() {
                let j = (r.next_u64() % (i as u64 + 1)) as usize;
                cells.swap(i, j);
            }
        }
        cells.sort_by_key(|c| c.imp != "ours");
        let mut expect: HashMap<&'static str, Vec<u64>> = HashMap::new();
        for c in cells.iter_mut() {
            let name = format!("{} {}", c.imp, c.op);
            if let Some(o) = &only {
                if c.imp != "ours" && !o.split(',').any(|p| name.contains(p)) {
                    continue;
                }
            }
            // fresh randomness every call: longer rounds, so each round averages over more rejection-loop attempts
            let rs = if c.op == "sign-rng" { round_secs * 4.0 } else { round_secs };
            let (st, out) = measure(c.n, rounds, lat, warm_secs, rs, &mut *c.f);
            if c.compare {
                match expect.get(c.op) {
                    None => {
                        assert_eq!(c.imp.split('+').next(), Some("ours"), "the first compared cell of {} must be ours", c.op);
                        expect.insert(c.op, out);
                    }
                    Some(e) => assert!(*e == out, "ML-DSA-{set} {}: {} disagrees with ours", c.op, c.imp),
                }
            }
            println!(
                "ROW\t{label}\t{set}\t{}\t{}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{}\t{}\t{}",
                c.op, c.imp, st.median, st.mean, st.min, st.max, st.p10, st.p50, st.p90, st.p99, st.rounds, st.reps, c.n
            );
            eprintln!("ML-DSA-{set} {name}: {:.1} us", st.median / 1e3);
        }
    }
    println!("# loadavg at end: {}", load());
    println!("# TIME DONE");
}
