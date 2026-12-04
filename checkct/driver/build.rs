//! Only does something in a `zeroize` build of the driver (run-select.sh `ZEROIZE=1` adds the feature to its working copy
//! of the manifest). It then copies src/keygen.rs to OUT_DIR with every `//!` line turned into a plain `//` comment, so
//! that main.rs can `include!` it as the body of the `keygen` module (`include!` takes no inner attributes) and give that
//! module the child `keygen::zeroize_probes`, which may call the private `compute_t_into` and `vec_power2round_into`.
//! Nothing else changes and every line keeps its number, so the debug line info of the copy points at the same lines as
//! src/keygen.rs. Without the feature, main.rs includes src/keygen.rs with `#[path]` as before and this writes nothing.
use std::{env, fs, path::Path};

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=../../src/keygen.rs");
    if env::var_os("CARGO_FEATURE_ZEROIZE").is_none() {
        return;
    }
    let src = fs::read_to_string("../../src/keygen.rs").expect("read ../../src/keygen.rs");
    let mut out = String::with_capacity(src.len());
    for line in src.split('\n') {
        // Inner attributes other than doc comments cannot be rewritten this way; fail rather than build something else.
        assert!(!line.trim_start().starts_with("#!["), "src/keygen.rs has an inner attribute: {line}");
        match line.strip_prefix("//!") {
            Some(rest) => {
                out.push_str("//");
                out.push_str(rest);
            }
            None => out.push_str(line),
        }
        out.push('\n');
    }
    out.pop(); // split('\n') yields one more piece than there are newlines
    assert_eq!(out.lines().count(), src.lines().count());
    let dst = Path::new(&env::var("OUT_DIR").expect("OUT_DIR")).join("keygen.rs");
    fs::write(&dst, out).expect("write OUT_DIR/keygen.rs");
}
