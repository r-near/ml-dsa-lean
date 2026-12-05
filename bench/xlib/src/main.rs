//! xbench: ml-dsa-lean against other ML-DSA libraries (BENCHMARKS.md; method in bench/xlib/README.md).
//!
//!   xbench interop            the interop gate only; prints one line per set and INTEROP OK, or panics with INTEROP FAIL
//!   xbench time [options]     the gate, then the timed cells, as ROW lines in bench/'s TSV format
//!   xbench stack              the gate, then the peak stack of each operation (stack painting), as STACK lines
//!
//! Options of `time`: --rounds N (7) --lat N (per-call latency passes, 1) --sets 44,65,87 --only SUBSTR[,SUBSTR...]
//!   --round-secs S (0.12) --warm-secs S (0.3) --label TEXT --shuffle SEED (cell order within a set; 0 keeps the fixed order)
//!   --exclusive (with --only: build and time only the named implementations' cells) --skip-gate (no interop gate here)
//!   --eager-setup (diagnostic: build every library's cells and aws-lc-rs's key pair up front, as before 2026-12-05; the
//!   upper-state guard in `xtable.py check` must reject its output for a non-VEX build)
#![allow(deprecated)]

mod common;
mod libs;
mod mn;
mod oqsrng;
mod stack;
mod upper;

use libs::*;
use crate::common::{measure, Rng};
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
    // the upper-state guard (src/upper.rs): whether this build's Rust code is VEX, and the state at process start
    println!("# vex build: {}", upper::vex_build());
    println!("# xinuse at start: {}", upper::field(upper::xinuse()));
    println!("# versions: {}", env!("XB_VERSIONS"));
    if cfg!(target_os = "linux") {
        for l in crate::common::sysinfo() {
            println!("# {l}");
        }
    } else {
        println!("# cpu: {}", sh("sysctl", &["-n", "machdep.cpu.brand_string"]));
        println!("# os: {} {}", sh("sw_vers", &["-productName"]), sh("sw_vers", &["-productVersion"]));
        println!("# loadavg: {}", load());
    }
    println!(
        "# backends picked at run time: {}, {}, {}, mldsa-native {}",
        libcrux_simd(),
        pqcrypto_simd(),
        liboqs_name(),
        if have_mldsa_native_avx2() {
            "portable + avx2"
        } else if cfg!(xb_mn_neon) {
            "portable + neon"
        } else {
            "portable only"
        }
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
    if !matches!(cmd, "interop" | "time" | "stack" | "impls") {
        eprintln!("usage: xbench interop|time|stack|impls [options] (see the source header)");
        std::process::exit(2);
    }
    if cmd == "impls" {
        // the implementations this binary times on this machine, one per line (xb.sh runs each in its own process)
        let d = s65::build();
        let mut names: Vec<String> = vec![];
        for c in s65::cells(&d, &|_| true, false) {
            let base = c.imp.split('+').next().unwrap().to_string();
            if !names.contains(&base) {
                names.push(base);
            }
        }
        println!("{}", names.join("\n"));
        return;
    }
    oqsrng::init();
    header(&label);
    // --skip-gate: no interop gate in this process. xb.sh runs the gate in its own process on the same binary first, so
    // that the gate's calls into every library (AVX2 code included) do not change the CPU state the cells run in; on its
    // own, a skipped gate leaves no INTEROP OK line and `xtable.py check` rejects the output. --heap-pad N (diagnostic)
    // leaks N bytes before the inputs are built, which shifts their heap addresses.
    if cmd == "time" && args.iter().any(|a| a == "--skip-gate") {
        println!("# no interop gate in this process");
    } else {
        gate(&sets);
    }
    if let Some(n) = opt("--heap-pad").map(|s| s.parse::<usize>().unwrap()) {
        println!("# heap pad: {n} bytes");
        std::hint::black_box(Box::leak(vec![0u8; n].into_boxed_slice()));
    }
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
    // --exclusive: time only the cells --only names (ours too only if named), so one process runs one implementation
    let exclusive = args.iter().any(|a| a == "--exclusive");
    let eager = args.iter().any(|a| a == "--eager-setup");
    if eager {
        println!("# eager setup: every library's cells and aws-lc-rs's key pair built up front (diagnostic)");
    }
    // which implementations' cells to build: with --exclusive only the named ones (base name before '+'), so the process
    // runs no other library's code, setup included; otherwise all of them
    let keep = |imp: &str| -> bool {
        if eager || !exclusive {
            return true;
        }
        let base = imp.split('+').next().unwrap();
        only.as_deref().is_some_and(|o| o.split(',').any(|p| p == base))
    };
    println!("# inputs: {NMSG} messages of {MSG_LEN} bytes, empty context, {NSEED} keygen seeds, one key pair per set; rounds={rounds} lat_passes={lat} round_secs={round_secs} warm_secs={warm_secs} shuffle={shuffle}");
    let mon = Monitor::new();
    println!("# contention monitor: {}", mon.describe());
    println!("ROW\tlabel\tset\top\timpl\tmedian_ns\tmean_ns\tmin_ns\tmax_ns\tcall_p10\tcall_p50\tcall_p90\tcall_p99\trounds\treps\tn\tsibling_busy_pct\tsteal_jiffies\txinuse_start\txinuse_end");
    for &set in sets {
        let d = match set {
            44 => s44::build(),
            65 => s65::build(),
            _ => s87::build(),
        };
        let mut cells = match set {
            44 => s44::cells(&d, &keep, eager),
            65 => s65::cells(&d, &keep, eager),
            _ => s87::cells(&d, &keep, eager),
        };
        // every cell, ours included, in a per-set shuffled order; outputs are compared with ours after the loop
        if shuffle != 0 {
            let mut r = Rng::new("shuffle", shuffle ^ set as u64);
            for i in (1..cells.len()).rev() {
                let j = (r.next_u64() % (i as u64 + 1)) as usize;
                cells.swap(i, j);
            }
        }
        let mut outs: HashMap<&'static str, Vec<(String, Vec<u64>)>> = HashMap::new();
        for c in cells.iter_mut() {
            let name = format!("{} {}", c.imp, c.op);
            if let Some(o) = &only {
                let base = c.imp.split('+').next().unwrap();
                let named = if exclusive { o.split(',').any(|p| p == base) } else { o.split(',').any(|p| name.contains(p)) };
                if (exclusive || c.imp != "ours") && !named {
                    continue;
                }
            }
            // fresh randomness every call: longer rounds, so each round averages over more rejection-loop attempts
            let rs = if c.op == "sign-rng" { round_secs * 4.0 } else { round_secs };
            let x0 = upper::xinuse();
            let before = mon.snap();
            let (st, out) = measure(c.n, rounds, lat, warm_secs, rs, &mut *c.f);
            let (sib_busy, steal) = mon.since(&before);
            let x1 = upper::xinuse();
            if c.compare {
                outs.entry(c.op).or_default().push((c.imp.clone(), out));
            }
            println!(
                "ROW\t{label}\t{set}\t{}\t{}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{}\t{}\t{}\t{:.1}\t{}\t{}\t{}",
                c.op, c.imp, st.median, st.mean, st.min, st.max, st.p10, st.p50, st.p90, st.p99, st.rounds, st.reps, c.n, sib_busy, steal,
                upper::field(x0), upper::field(x1)
            );
            eprintln!("ML-DSA-{set} {name}: {:.1} us", st.median / 1e3);
        }
        for (op, v) in &outs {
            // without ours in this process (--exclusive), the gate has already compared the outputs
            let Some((_, reference)) = v.iter().find(|(imp, _)| imp == "ours") else { continue };
            for (imp, out) in v {
                assert!(out == reference, "ML-DSA-{set} {op}: {imp} disagrees with ours");
            }
        }
    }
    println!("# loadavg at end: {}", load());
    println!("# TIME DONE");
}

/// Contention on the core a cell runs on (Linux): how busy its hyper-thread sibling was, and the core's steal time, from
/// /proc/stat before and after the cell. The process is pinned to one CPU (`taskset`), so both are well defined. A busy
/// sibling shares the core's execution units and slows a cell by up to about 1.5x for seconds at a time, every round
/// alike, which the within-pass round filter cannot see. Elsewhere both read as NaN / 0.
struct Monitor {
    cpu: Option<usize>,
    sibling: Option<usize>,
}

struct Snap {
    sib: Option<(u64, u64)>,
    steal: Option<u64>,
}

fn proc_stat_cpu(cpu: usize) -> Option<Vec<u64>> {
    let s = std::fs::read_to_string("/proc/stat").ok()?;
    let name = format!("cpu{cpu} ");
    let line = s.lines().find(|l| l.starts_with(&name))?;
    Some(line.split_whitespace().skip(1).filter_map(|x| x.parse().ok()).collect())
}

impl Monitor {
    fn new() -> Monitor {
        let cpu = std::fs::read_to_string("/proc/self/stat")
            .ok()
            .and_then(|s| s.rsplit(')').next().and_then(|a| a.split_whitespace().nth(36)).and_then(|x| x.parse().ok()));
        let sibling = cpu.and_then(|c: usize| {
            let l = std::fs::read_to_string(format!("/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list")).ok()?;
            let mut all = vec![];
            for part in l.trim().split(',') {
                match part.split_once('-') {
                    Some((a, b)) => all.extend(a.parse::<usize>().ok()?..=b.parse::<usize>().ok()?),
                    None => all.push(part.parse().ok()?),
                }
            }
            all.into_iter().find(|&x| x != c)
        });
        Monitor { cpu, sibling }
    }
    fn describe(&self) -> String {
        match (self.cpu, self.sibling) {
            (Some(c), Some(s)) => format!("cpu {c}, hyper-thread sibling {s}"),
            (Some(c), None) => format!("cpu {c}, no sibling found"),
            _ => "not available".into(),
        }
    }
    fn snap(&self) -> Snap {
        // busy = user + nice + system + irq + softirq + steal; total = all fields
        let sib = self.sibling.and_then(proc_stat_cpu).map(|v| {
            let total: u64 = v.iter().sum();
            let idle = v.get(3).copied().unwrap_or(0) + v.get(4).copied().unwrap_or(0);
            (total - idle, total)
        });
        let steal = self.cpu.and_then(proc_stat_cpu).and_then(|v| v.get(7).copied());
        Snap { sib, steal }
    }
    /// (sibling busy %, steal jiffies on our cpu) since `a`.
    fn since(&self, a: &Snap) -> (f64, u64) {
        let b = self.snap();
        let sib = match (a.sib, b.sib) {
            (Some((b0, t0)), Some((b1, t1))) if t1 > t0 => (b1 - b0) as f64 / (t1 - t0) as f64 * 100.0,
            _ => f64::NAN,
        };
        let steal = match (a.steal, b.steal) {
            (Some(x), Some(y)) => y.saturating_sub(x),
            _ => 0,
        };
        (sib, steal)
    }
}
