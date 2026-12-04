#!/usr/bin/env python3
"""Inventory gate of the stack-clearing wrappers (`zeroize` feature) (PR CI, no Rust needed).

src/api_cleared.rs must stand in front of src/api.rs exactly:
  1. Every `pub fn` of src/api.rs is either wrapped (a row of the bound table) or re-exported unchanged (the explicit
     `pub use crate::api_raw::{..}` list of functions), never both and never neither.
  2. The re-exported ones are exactly the functions that see only public data (PUBLIC_ONLY below, each with its reason), and
     the wrapped ones are all the others. A new api function fails the gate until it is classified here, so the wrapper list
     cannot fall behind the api (the failure mode of a hand-kept needle list).
  3. Each wrapped row has the signature of the function in src/api.rs (parameter names, types and return type).
  4. Every `pub struct` of src/api.rs is re-exported.
  5. The macro adds no computation: the shim body is `raw::$name($($a),*)`, and the wrapper body is the shim call, the
     `black_box(&mut r)`, the `zeroize::zeroize_stack::<{ stack_clear_bytes::$name }>()` call and `r`, as text (comments and
     whitespace ignored).
Usage: python3 -I tools/stack/clear/inventory.py"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import table  # noqa: E402

PUBLIC_ONLY = {
    r"verify_\d\d": "public key, message, context and signature only",
    r"verify_internal_\d\d": "public key, M' and signature only",
    r"verifying_key_\d\d": "public key only",
    r"verify_prepared_\d\d": "prepared public key, message, context and signature only",
    r"verify_internal_prepared_\d\d": "prepared public key, M' and signature only",
}
SHIM = "pub fn $name($($a: $t),*) -> $r { raw::$name($($a),*) }"
WRAPPER = ("pub fn $name($($a: $t),*) -> $r { #[cfg_attr(miri, allow(unused_mut))] let mut r = shims::$name($($a),*); "
           "#[cfg(not(miri))] { black_box(&mut r); zeroize::zeroize_stack::<{ stack_clear_bytes::$name }>(); } r }")


def norm(s):
    s = re.sub(r"//[^\n]*", "", s)
    s = re.sub(r"\s+", " ", s).strip()
    return re.sub(r"\s*([(){}<>,;:&\[\]=!*-])\s*", r"\1", s)


api_src = (table.REPO / "src/api.rs").read_text()
src = table.text()
fail = []

api_fns = {m.group(1): norm(f"{m.group(2)}) -> {m.group(3)}")
           for m in re.finditer(r"^pub fn (\w+)\((.*?)\) -> (.+?) \{$", api_src, re.M)}
if len(api_fns) != len(re.findall(r"^pub fn ", api_src, re.M)):
    fail.append("could not parse every `pub fn` signature of src/api.rs (one line each, `-> T {` at the end)")
structs = set(re.findall(r"^pub struct (\w+)", api_src, re.M))
wrapped = {n: norm(f"{a}) -> {r}") for n, a, r, _ in table.rows(src)}
uses = re.findall(r"^pub use crate::api_raw::\{([^}]*)\};", src, re.M)
reexported = {x.strip() for u in uses for x in u.split(",") if x.strip()}
reexported_fns = {x for x in reexported if x[0].islower()}

for f in sorted(api_fns):
    pub = [why for pat, why in PUBLIC_ONLY.items() if re.fullmatch(pat, f)]
    if f in wrapped and f in reexported_fns:
        fail.append(f"{f}: both wrapped and re-exported")
    elif f in wrapped:
        if pub:
            fail.append(f"{f}: wrapped, but listed as public-only ({pub[0]})")
        elif wrapped[f] != api_fns[f]:
            fail.append(f"{f}: wrapper signature `{wrapped[f]}` differs from src/api.rs `{api_fns[f]}`")
    elif f in reexported_fns:
        if not pub:
            fail.append(f"{f}: re-exported without clearing, but not classified as public-only")
    else:
        fail.append(f"{f}: neither wrapped nor re-exported (classify it in tools/stack/clear/inventory.py)")
for f in sorted((set(wrapped) | reexported_fns) - set(api_fns)):
    fail.append(f"{f}: in src/api_cleared.rs but not a `pub fn` of src/api.rs")
for s in sorted(structs - reexported):
    fail.append(f"pub struct {s} of src/api.rs is not re-exported")
for s in sorted({x for x in reexported if x[0].isupper()} - structs):
    fail.append(f"{s}: re-exported but not a `pub struct` of src/api.rs")

ns = norm(src)
if norm(SHIM) not in ns:
    fail.append(f"the shim body is not exactly `{SHIM}`")
if norm(WRAPPER) not in ns:
    fail.append(f"the wrapper body is not exactly `{WRAPPER}`")
if ns.count("zeroize::zeroize_stack") != 1 or ns.count("raw::$name(") != 1:
    fail.append("expected one zeroize_stack call and one raw call in src/api_cleared.rs (the macro's)")

for e in fail:
    print("INVENTORY FAIL:", e)
print(f"{len(api_fns)} api functions: {len(set(wrapped) & set(api_fns))} wrapped, "
      f"{len(reexported_fns & set(api_fns))} re-exported as public-only; {len(structs & reexported)} of {len(structs)} types re-exported")
print("INVENTORY OK" if not fail else f"INVENTORY FAIL ({len(fail)})")
sys.exit(1 if fail else 0)
