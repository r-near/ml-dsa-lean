//! Records the build facts `xbench info` and every output header print: profile, opt-level, RUSTFLAGS, target, rustc,
//! and the resolved versions of the libraries compared (read from this workspace's Cargo.lock). It also builds the vendored
//! mldsa-native v2.1.0 (`vendor/mldsa-native`, wrappers in `csrc/`): a portable C build everywhere, an AVX2 build (native
//! arithmetic and Keccak) on x86_64 Linux and a NEON build on aarch64, each multi-level with its own namespace prefix.
use std::process::Command;

fn main() {
    let env = |k: &str| std::env::var(k).unwrap_or_default();
    let rustflags = env("CARGO_ENCODED_RUSTFLAGS").replace('\u{1f}', " ");
    let rustc = Command::new(env("RUSTC"))
        .arg("-V")
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    // The profile name is the last component of OUT_DIR's target/<profile> directory (OUT_DIR = .../<profile>/build/<pkg>/out).
    let out = env("OUT_DIR");
    let parts: Vec<&str> = out.split(['/', '\\']).collect();
    let profile = parts.iter().rposition(|p| *p == "build").and_then(|i| i.checked_sub(1)).map(|i| parts[i]).unwrap_or("?");
    let mut versions = vec![];
    let lock = std::fs::read_to_string("Cargo.lock").unwrap_or_default();
    // Each [[package]] block: name, version, then source (registry or git; none for path dependencies).
    for block in lock.split("[[package]]").skip(1) {
        let field = |k: &str| {
            block.lines().find_map(|l| l.strip_prefix(&format!("{k} = \""))).map(|v| v.trim_end_matches('"').to_string()).unwrap_or_default()
        };
        let (name, version, source) = (field("name"), field("version"), field("source"));
        if ["ml-dsa-lean", "ml-dsa", "libcrux-ml-dsa", "fips204", "pqcrypto-mldsa", "oqs-sys", "aws-lc-rs", "aws-lc-sys", "cc", "cmake"]
            .contains(&name.as_str())
        {
            let kind = if source.starts_with("git+") { " (git)" } else { "" };
            versions.push(format!("{name} {version}{kind}"));
        }
    }
    println!("cargo:rustc-env=XB_PROFILE={profile}");
    println!("cargo:rustc-env=XB_OPT={}", env("OPT_LEVEL"));
    println!("cargo:rustc-env=XB_RUSTFLAGS={rustflags}");
    println!("cargo:rustc-env=XB_TARGET={}", env("TARGET"));
    println!("cargo:rustc-env=XB_RUSTC={rustc}");
    println!("cargo:rustc-env=XB_VERSIONS={}, mldsa-native 2.1.0 (vendored)", versions.join(", "));
    println!("cargo:rerun-if-changed=Cargo.lock");
    println!("cargo:rerun-if-env-changed=CARGO_ENCODED_RUSTFLAGS");
    mldsa_native();
}

fn c_base() -> cc::Build {
    let mut b = cc::Build::new();
    b.include("csrc")
        .include("vendor/mldsa-native/mldsa")
        .opt_level(3)
        .flag_if_supported("-std=c11")
        .flag_if_supported("-fno-strict-aliasing")
        .warnings(false)
        .cargo_warnings(false);
    b
}

fn mldsa_native() {
    println!("cargo:rerun-if-changed=csrc");
    println!("cargo:rerun-if-changed=vendor");
    println!("cargo::rustc-check-cfg=cfg(xb_mn_avx2)");
    println!("cargo::rustc-check-cfg=cfg(xb_mn_neon)");
    c_base().file("csrc/xb_portable.c").compile("xb_mldsa_native_portable");
    let arch = std::env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if arch == "x86_64" && os == "linux" {
        c_base()
            .file("csrc/xb_avx2.c")
            .file("csrc/xb_avx2_asm.S")
            .define("MLD_FORCE_X86_64", None)
            .flag("-mavx2")
            .flag("-mbmi2")
            .compile("xb_mldsa_native_avx2");
        println!("cargo:rustc-cfg=xb_mn_avx2");
    }
    if arch == "aarch64" {
        c_base().file("csrc/xb_neon.c").file("csrc/xb_neon_asm.S").define("MLD_FORCE_AARCH64", None).compile("xb_mldsa_native_neon");
        println!("cargo:rustc-cfg=xb_mn_neon");
    }
}
