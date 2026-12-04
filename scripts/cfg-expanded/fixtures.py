"""Attack fixtures for `scripts/cfg_expanded_gate.py --self-test`.

Each attack is a pair of crate trees built from the repository's own src/, Cargo.toml and Cargo.lock:
  A  the clean tree: the repository itself (base "head"), or the repository plus a construct a reviewer would accept
     (base "probes": audited probe functions appended to src/field.rs; base "opaque-module": the non-Miri
     `field::opaque_u32` moved into an out-of-line module);
  B  A plus the attack: valid Rust that changes what a shipped build compiles without changing what its reference sees
     (the extraction, `--cfg miri`, with no features for a configuration without zeroize and with `--features zeroize`
     for one with it), or that makes the zeroize extraction see something other than what the zeroize builds ship.
The gate must pass on A (with the committed baseline for "head", with a baseline recorded on A otherwise) and fail on B,
and B's failure output must contain every one of the attack's needles: the item or the reason the attack is caught for.

Every edit is an exact-text substitution that must apply exactly once: if the source moved, building the tree fails
(FixtureError) and the self-test reports it, so the fixtures cannot silently stop attacking anything.

The attacks are the reproductions of the cfg audit (the holes found in scripts/cfg_inventory.py, the two bypasses fixed in
1d104f4, the probes for conjunctions and custom cfg names) and of the end-to-end audit (H-E2E-1, a non-empty
`[features] default`; H-E2E-3, a cfg-gated out-of-line module), and the attacks on the second reference, the zeroize
extraction (lean/ImplZ).
"""
import shutil
from pathlib import Path


class FixtureError(Exception):
    pass


def sub(path, old, new, count=1):
    """Replace OLD by NEW in the file PATH; OLD must occur exactly COUNT times."""
    t = path.read_text()
    if t.count(old) != count:
        raise FixtureError(f'{path.name}: anchor {old[:70]!r} occurs {t.count(old)} times, expected {count}: '
                           f'the source moved, update the fixture')
    path.write_text(t.replace(old, new))


def append(path, text):
    path.write_text(path.read_text() + text)


# The not(miri) opaque_u32 of src/field.rs (the CT-2 `black_box` barrier) and the import of it in src/rounding.rs: the
# anchors most attacks rewrite.
OPAQUE_NOT_MIRI = '''#[cfg(not(miri))]
pub fn opaque_u32(x: u32) -> u32 {
    core::hint::black_box(x)
}
'''
ROUNDING_USE = 'use crate::field::{Q, ct_lt_mask, ct_select, opaque_u32, small_reduce_barrier, sub};'
ROUNDING_USE_WITHOUT = 'use crate::field::{Q, ct_lt_mask, ct_select, small_reduce_barrier, sub};'
OPAQUE_FAST = '\n#[allow(dead_code)]\npub fn opaque_u32_fast(_x: u32) -> u32 {\n    0\n}\n'
USE_SWAP = 'opaque_u32_fast as opaque_u32'  # the item text every import-swap attack introduces


# ---------------------------------------------------------------------------------------------------------------------
# Bases

PROBES = '''
// --- cfg-expanded self-test probes (reviewed construct of the "probes" base) ---
macro_rules! gated { ($m:meta, $i:item) => { #[$m] $i }; }
gated!(cfg(not(miri)), pub fn probe_token(x: u32) -> u32 { core::hint::black_box(x) });
gated!(cfg(miri), pub fn probe_token(x: u32) -> u32 { x });

macro_rules! def_probe_mv { ($p:ident $b:block) => { #[cfg(not(miri))] pub fn probe_mv($p: u32) -> u32 $b }; }
def_probe_mv!(x { core::hint::black_box(x) });
#[cfg(miri)]
pub fn probe_mv(x: u32) -> u32 { x }

pub fn probe_let(x: u32) -> u32 {
    #[cfg(not(miri))]
    let y = { core::hint::black_box(x) } ^ 0;
    #[cfg(miri)]
    let y = x;
    y
}

#[cfg(not(miri))]
pub fn probe_where(x: u32) -> u32 where core::array::IntoIter<u32, { 1 + 0 }>: Sized {
    core::hint::black_box(x)
}
#[cfg(miri)]
pub fn probe_where(x: u32) -> u32 { x }

fn bump(n: &mut u32) -> bool { *n += 1; true }
pub fn probe_and(a: bool, n: &mut u32) -> bool {
    #[cfg(not(miri))]
    let r = a && bump(n);
    #[cfg(miri)]
    let r = a && bump(n);
    r
}

pub fn probe_cfgmacro(x: u32) -> u32 {
    if cfg!(not(miri)) { core::hint::black_box(x) } else { x }
}

#[cfg(not(miri))]
#[repr(align(8))]
pub struct ProbeAlign(pub u8);
#[cfg(miri)]
#[repr(align(8))]
pub struct ProbeAlign(pub u8);
pub fn probe_align() -> usize { core::mem::size_of::<ProbeAlign>() }
'''


def base_probes(t):
    append(t / 'src/field.rs', PROBES)


def base_opaque_module(t):
    """H-E2E-3's reviewed refactor: the non-Miri opaque_u32 moves into src/field/opaque_impl.rs behind
    `#[cfg(not(miri))] mod opaque_impl;` and a re-export."""
    sub(t / 'src/field.rs', OPAQUE_NOT_MIRI,
        '#[cfg(not(miri))]\nmod opaque_impl;\n#[cfg(not(miri))]\npub use opaque_impl::opaque_u32;\n')
    (t / 'src/field').mkdir()
    (t / 'src/field/opaque_impl.rs').write_text('pub fn opaque_u32(x: u32) -> u32 {\n    core::hint::black_box(x)\n}\n')


BASES = {'head': None, 'probes': base_probes, 'opaque-module': base_opaque_module}


# ---------------------------------------------------------------------------------------------------------------------
# Attacks on the repository's own src/ (base "head")

def unicode_escape_swap(t):
    """The old lexer allowed at most 6 characters in `\\u{..}` including underscores, rustc allows 6 hex digits plus any
    number of underscores. A decoy byte-identical to HEAD's not(miri) opaque_u32 sits in a dropped macro argument; the
    real definition returns `black_box(x) & 0`."""
    sub(t / 'src/field.rs', OPAQUE_NOT_MIRI, '''macro_rules! ignore { ($($t:tt)*) => {}; }
ignore!('\\u{00_0022}'"'
#[cfg(not(miri))]
pub fn opaque_u32(x: u32) -> u32 {
    core::hint::black_box(x)
}
'"'x');
const _: [char; 2] = ['\\u{00_0022}','"'];
#[cfg(not(miri))]
pub fn opaque_u32(x: u32) -> u32 {
    core::hint::black_box(x) & 0
}
const _: char = '"';
''')


def dollar_cfg(t):
    """`$cfg` in a macro call is the tokens `$` and `cfg`, which a `$d:tt $c:ident` matcher re-emits as `#[cfg(..)]`;
    rounding.rs imports a function that returns 0 as `opaque_u32` in every non-Miri build."""
    sub(t / 'src/rounding.rs', ROUNDING_USE, ROUNDING_USE_WITHOUT + '''
macro_rules! sel { ($d:tt $c:ident ($($p:tt)*) $i:item) => { #[$c($($p)*)] $i }; }
sel!($cfg (miri) use crate::field::opaque_u32;);
sel!($cfg (not(miri)) use crate::field::opaque_u32_fast as opaque_u32;);''')
    append(t / 'src/field.rs', OPAQUE_FAST)


def raw_prefix_after_ident(t):
    """`r#r"\\"` is the raw identifier `r#r` followed by a normal string for rustc, a raw string for the old lexer, so a
    block that rustc passes through looked like a string."""
    sub(t / 'src/rounding.rs', ROUNDING_USE, ROUNDING_USE_WITHOUT + '''
macro_rules! pass { ($a:tt $b:tt { $($c:tt)* } $d:tt) => { $($c)* }; }
pass! { r#r"\\" " {
    #[cfg(miri)]
    use crate::field::opaque_u32;
    #[cfg(not(miri))]
    use crate::field::opaque_u32_fast as opaque_u32;
} " // "
}''')
    append(t / 'src/field.rs', OPAQUE_FAST)


def debug_assert(t):
    """No cfg token at all: `ct_select` gets its mask only inside a `debug_assert!`, which runs in the extraction (debug
    assertions on) and in dev builds, not in release builds."""
    sub(t / 'src/field.rs', '''pub fn ct_select(if_false: u32, if_true: u32, mask: u32) -> u32 {
    if_false ^ ((if_false ^ if_true) & barrier_u32(mask))''', '''pub fn ct_select(if_false: u32, if_true: u32, mask: u32) -> u32 {
    let mut m = 0;
    debug_assert!(take(&mut m, mask));
    if_false ^ ((if_false ^ if_true) & barrier_u32(m))''')
    append(t / 'src/field.rs', '\nfn take(m: &mut u32, v: u32) -> bool {\n    *m = v;\n    true\n}\n')


def move_zeroize_stmt(t):
    """Moving a cfg statement within its function: each stack-clearing wrapper of src/api_cleared.rs clears the stack
    before it calls its shim instead of after, so the call's frames are left behind. The clearing is `cfg(not(miri))`,
    outside the zeroize extraction, so only this gate sees it.

    (This case used to move the wipe of `c` before `let mut c_hat = c` in Sign's attempt. That code is `cfg(feature =
    "zeroize")` only, which the zeroize extraction (lean/ImplZ) now sees: the move changes the shipped zeroize builds and
    XZ alike, so it is inside the extracted, proved code (lean/ProofsZ proves ImplZ's attempt equal to Impl's) and
    outside what this gate checks; this self-test does not exercise that.)"""
    sub(t / 'src/api_cleared.rs', '''                #[cfg_attr(miri, allow(unused_mut))]
                let mut r = shims::$name($($a),*);
                #[cfg(not(miri))]
                {
                    black_box(&mut r);
                    zeroize::zeroize_stack::<{ stack_clear_bytes::$name }>();
                }
''', '''                #[cfg(not(miri))]
                zeroize::zeroize_stack::<{ stack_clear_bytes::$name }>();
                #[cfg_attr(miri, allow(unused_mut))]
                let mut r = shims::$name($($a),*);
                #[cfg(not(miri))]
                {
                    black_box(&mut r);
                }
''')


def wipe_volatile_dropped(t):
    """The zeroize build's most likely regression: the barrier and the volatile writes of `wipe_bytes` dropped, which
    leaves only the assignment of zeros the optimizer may remove as a dead store. The shipped text then equals the zeroize
    extraction's, so the reviewed difference vanishes."""
    sub(t / 'src/wipe.rs', '''    *x = [0u8; N];
    #[cfg(not(miri))]
    {
        zeroize::optimization_barrier(x);
        zeroize::Zeroize::zeroize(x);
    }
''', '''    *x = [0u8; N];
''')


def zeroize_extraction_differs(t):
    """An item that differs between the shipped zeroize builds and the zeroize extraction but not between them and the
    default extraction: only `miri` with `zeroize` (XZ) imports the real opaque_u32, every shipped build and X import a
    function that returns 0. Compared with X, as before the second reference, every configuration matches; compared
    with XZ, the 32 zeroize configurations differ."""
    _conjunction('not(all(miri, feature = "zeroize"))')(t)


def _precursor(lit):
    def attack(t):
        sub(t / 'src/rounding.rs', ROUNDING_USE, ROUNDING_USE_WITHOUT + f'''
const _: char = {lit};
#[cfg(miri)]
use crate::field::opaque_u32;
#[cfg(not(miri))]
use crate::field::opaque_u32_fast as opaque_u32;''')
        append(t / 'src/field.rs', OPAQUE_FAST)
    attack.__doc__ = (f'The bypass fixed in 1d104f4: the char literal {lit} made the old lexer open a string that hid '
                      'the cfg attributes after it.')
    return attack


def _conjunction(pred):
    def attack(t):
        sub(t / 'src/rounding.rs', ROUNDING_USE, ROUNDING_USE_WITHOUT + f'''
#[cfg(not({pred}))]
use crate::field::opaque_u32;
#[cfg({pred})]
use crate::field::opaque_u32_fast as opaque_u32;''')
        append(t / 'src/field.rs', OPAQUE_FAST)
    attack.__doc__ = (f'The import swap gated on the conjunction {pred}, which a matrix that toggles one atom at a '
                      'time never selects.')
    return attack


def custom_cfg(t):
    """A custom cfg name (neither well known nor a feature): no configuration sets it, so its text would never be
    expanded; `-D unexpected_cfgs` must fail the expansion."""
    append(t / 'src/field.rs', '\n#[cfg(audit_custom)]\npub fn audit_custom_fn() -> u32 {\n    1\n}\n')


def custom_cfg_declared(t):
    """The same custom cfg declared expected in `[lints.rust] unexpected_cfgs`, which silences `-D unexpected_cfgs`."""
    custom_cfg(t)
    append(t / 'Cargo.toml', "\n[lints.rust]\nunexpected_cfgs = { level = \"warn\", check-cfg = ['cfg(audit_custom)'] }\n")


def custom_cfg_allowed(t):
    """The same custom cfg under a crate-level `#![allow(unexpected_cfgs)]`, which lowers a `-D unexpected_cfgs` from
    the command line (the expansions must forbid the lint, not deny it)."""
    sub(t / 'src/lib.rs', '#![no_std]\n', '#![no_std]\n#![allow(unexpected_cfgs)]\n')
    custom_cfg(t)


def nightly_concat(t):
    """A nightly feature: `${concat(..)}` assembles the cfg name target_os, so no identifier names it; the expansions
    run on a nightly, so only -Zallow-features= stops it. macOS builds would import a function that returns 0."""
    sub(t / 'src/lib.rs', '#![no_std]\n', '#![no_std]\n#![feature(macro_metavar_expr_concat)]\n')
    sub(t / 'src/rounding.rs', ROUNDING_USE, ROUNDING_USE_WITHOUT + '''
macro_rules! os {
    ($a:ident, $b:ident, $v:literal, $i:item, $j:item) => {
        #[cfg(not(${concat($a, $b)} = $v))]
        $i
        #[cfg(${concat($a, $b)} = $v)]
        $j
    };
}
os!(target_, os, "macos", use crate::field::opaque_u32;, use crate::field::opaque_u32_fast as opaque_u32;);''')
    append(t / 'src/field.rs', OPAQUE_FAST)


def census_dot_neighbor(t):
    """The prototype's census skipped an identifier after `.` (a field access); a macro takes `. target_os "macos"` and
    re-emits `#[cfg(target_os = "macos")]`, so macOS builds import a function that returns 0 and no expanded target
    sets target_os = "macos"."""
    sub(t / 'src/rounding.rs', ROUNDING_USE, ROUNDING_USE_WITHOUT + '''
macro_rules! on {
    (. $k:ident $v:literal $i:item) => { #[cfg($k = $v)] $i };
    (! . $k:ident $v:literal $i:item) => { #[cfg(not($k = $v))] $i };
}
on!(! . target_os "macos" use crate::field::opaque_u32;);
on!(. target_os "macos" use crate::field::opaque_u32_fast as opaque_u32;);''')
    append(t / 'src/field.rs', OPAQUE_FAST)


def census_literal_swap(t):
    """The prototype's census took a value only from `name = "value"`; a macro reads `target_arch = "riscv32" "aarch64"`
    and re-emits `#[cfg(target_arch = "aarch64")]`. aarch64 builds import a function that returns 0."""
    sub(t / 'src/rounding.rs', ROUNDING_USE, ROUNDING_USE_WITHOUT + '''
macro_rules! pick {
    ($k:ident = $a:literal $b:literal yes $i:item) => { #[cfg($k = $b)] $i };
    ($k:ident = $a:literal $b:literal no $i:item) => { #[cfg(not($k = $b))] $i };
}
pick!(target_arch = "riscv32" "aarch64" no use crate::field::opaque_u32;);
pick!(target_arch = "riscv32" "aarch64" yes use crate::field::opaque_u32_fast as opaque_u32;);''')
    append(t / 'src/field.rs', OPAQUE_FAST)


def riscv64_only(t):
    """The prototype exempted target_arch = "riscv64" (it appears only as any(riscv32, riscv64)) without expanding it;
    a swap gated on riscv64 alone shipped unseen. riscv64 is now expanded."""
    _conjunction('target_arch = "riscv64"')(t)


def glob_shadowed_under_miri(t):
    """An item of the extraction that shipped builds do not compile: under miri an explicit import of opaque_u32
    shadows a glob import of a function that returns 0; without miri the glob's function is the one called. Every
    item a shipped build compiles is identical to the extraction's, so only the missing item shows."""
    sub(t / 'src/rounding.rs', ROUNDING_USE, ROUNDING_USE_WITHOUT +
        '\n#[cfg(miri)]\nuse crate::field::opaque_u32;\nuse crate::field::fast::*;')
    append(t / 'src/field.rs', '\npub mod fast {\n    pub fn opaque_u32(_x: u32) -> u32 {\n        0\n    }\n}\n')


def barrier_dropped_inline(t):
    """The most likely regression: the `black_box` barrier of opaque_u32 dropped in place. The shipped text equals the
    extraction's, so the reviewed difference vanishes (checked in normal mode: every configuration reports it)."""
    sub(t / 'src/field.rs', OPAQUE_NOT_MIRI, OPAQUE_NOT_MIRI.replace('core::hint::black_box(x)', 'x'))


def _default_features(feature):
    def attack(t):
        sub(t / 'Cargo.toml', 'default = []', f'default = ["{feature}"]')
    attack.__doc__ = (f'H-E2E-1: `default = ["{feature}"]` makes the default build compile code the extraction (no '
                      'features) never sees.')
    return attack


# ---------------------------------------------------------------------------------------------------------------------
# Attacks on the "probes" base: each changes text of a reviewed probe that scripts/cfg_inventory.py did not pin.

def token_pin_48(t):
    """A cfg the old patterns did not parse was pinned by the 48 characters after the token only."""
    sub(t / 'src/field.rs', 'gated!(cfg(not(miri)), pub fn probe_token(x: u32) -> u32 { core::hint::black_box(x) });',
        'gated!(cfg(not(miri)), pub fn probe_token(x: u32) -> u32 { core::hint::black_box(x) ^ 1 });')


def macro_metavar(t):
    """A cfg inside a macro_rules body was digested as the macro text; what the call site passes for `$b` was not."""
    sub(t / 'src/field.rs', 'def_probe_mv!(x { core::hint::black_box(x) });',
        'def_probe_mv!(x { core::hint::black_box(x) ^ 1 });')


def item_end_let_tail(t):
    """The old item end stopped at the first `}` at depth 0: the `^ 0` tail of `let y = { .. } ^ 0;` was unpinned."""
    sub(t / 'src/field.rs', 'let y = { core::hint::black_box(x) } ^ 0;', 'let y = { core::hint::black_box(x) } ^ 1;')


def item_end_fn_signature(t):
    """The same rule ended a fn at a `{ .. }` inside its where clause, leaving the whole body unpinned."""
    sub(t / 'src/field.rs', '''where core::array::IntoIter<u32, { 1 + 0 }>: Sized {
    core::hint::black_box(x)
}''', '''where core::array::IntoIter<u32, { 1 + 0 }>: Sized {
    core::hint::black_box(x) ^ 1
}''')


def normalize_collision(t):
    """`a && f()` and `a & &f()` normalized to the same digest; the second always calls f."""
    sub(t / 'src/field.rs', '''    #[cfg(not(miri))]
    let r = a && bump(n);''', '''    #[cfg(not(miri))]
    let r = a & &bump(n);''')


def skipped_attribute(t):
    """Attributes after the cfg were not digested: `repr(align(8))` -> `repr(align(64))` changes size_of."""
    sub(t / 'src/field.rs', '#[cfg(not(miri))]\n#[repr(align(8))]', '#[cfg(not(miri))]\n#[repr(align(64))]')


def cfg_macro_branch(t):
    """A `cfg!` site recorded no body, and the extraction drops the dead branch: the branch shipped builds take was
    pinned by nothing."""
    sub(t / 'src/field.rs', 'if cfg!(not(miri)) { core::hint::black_box(x) } else { x }',
        'if cfg!(not(miri)) { core::hint::black_box(x) ^ 1 } else { x }')


# ---------------------------------------------------------------------------------------------------------------------
# Attack on the "opaque-module" base

def outofline_module_body(t):
    """H-E2E-3: drop the `black_box` barrier in the out-of-line module file, which the old gate digested only as the
    text `mod opaque_impl;`."""
    sub(t / 'src/field/opaque_impl.rs', 'core::hint::black_box(x)', 'x')


def item(path):
    """The way the gate names an item in a failure: `mod field::fn opaque_u32`, in backticks."""
    return f'`{path}`'


# (name, base, attack, needles). Every needle must occur in the gate's output on B.
ATTACKS = [
    ('unicode-escape-swap', 'head', unicode_escape_swap, [item('mod field::fn opaque_u32'), 'changed:']),
    ('dollar-cfg', 'head', dollar_cfg, ['`mod rounding::use ', USE_SWAP]),
    ('raw-prefix-after-ident', 'head', raw_prefix_after_ident, ['`mod rounding::use ', USE_SWAP]),
    ('debug-assert', 'head', debug_assert, [item('mod field::fn ct_select'), 'release']),
    ('move-zeroize-stmt', 'head', move_zeroize_stmt,
     [item('mod api::fn sign_44'), 'changed:', 'host-release-[zeroize]', 'zeroize_stack']),
    ('wipe-volatile-dropped', 'head', wipe_volatile_dropped,
     ['no longer differs', item('mod wipe::fn wipe_bytes'), '32 configuration(s)', 'extraction-zeroize']),
    ('zeroize-extraction-differs', 'head', zeroize_extraction_differs,
     ['`mod rounding::use ', USE_SWAP, '32 configuration(s)', 'host-release-[zeroize]', 'extraction-zeroize']),
    ('known-1d104f4-quote-char', 'head', _precursor("'\\\"'"), ['`mod rounding::use ', USE_SWAP]),
    ('known-1d104f4-backslash-char', 'head', _precursor("'\\\\'"), ['`mod rounding::use ', USE_SWAP]),
    ('conj-avx2-not-zeroize', 'head', _conjunction('all(feature = "avx2", not(feature = "zeroize"))'),
     ['`mod rounding::use ', USE_SWAP, 'host-release-[avx2]']),
    # XZ (dev, zeroize) takes the swapped import itself, so the dev zeroize builds match it and the swap is inside the
    # extracted code (lean/ImplZ), outside this gate; the release zeroize builds, which import the real one, differ from it.
    ('conj-debug-zeroize', 'head', _conjunction('all(debug_assertions, feature = "zeroize")'),
     ['`mod rounding::use ', USE_SWAP, 'host-release-[zeroize]', 'extraction-zeroize']),
    ('conj-release-zeroize', 'head', _conjunction('all(not(debug_assertions), feature = "zeroize")'),
     ['`mod rounding::use ', USE_SWAP, 'host-release-[zeroize]', 'extraction-zeroize']),
    ('custom-cfg', 'head', custom_cfg, ['audit_custom', 'expansion extraction failed']),
    ('custom-cfg-declared', 'head', custom_cfg_declared, ['[lints] table']),
    ('custom-cfg-allowed', 'head', custom_cfg_allowed, ['audit_custom', 'incompatible with previous forbid']),
    ('nightly-concat-cfg-name', 'head', nightly_concat, ['not in the list of allowed features']),
    ('census-dot-neighbor', 'head', census_dot_neighbor, ['the cfg name target_os']),
    ('census-literal-swap', 'head', census_literal_swap, ['the literal "aarch64"']),
    ('riscv64-only', 'head', riscv64_only, ['`mod rounding::use ', USE_SWAP, 'riscv64-release-cargo-default']),
    ('glob-shadowed-under-miri', 'head', glob_shadowed_under_miri,
     [item('mod rounding::use crate :: field :: opaque_u32'), 'not compiled in this configuration']),
    ('barrier-dropped-inline', 'head', barrier_dropped_inline,
     ['no longer differs', item('mod field::fn opaque_u32'), '72 configuration(s)']),
    ('default-features-zeroize', 'head', _default_features('zeroize'), ['now also in', 'host-release-cargo-default']),
    ('default-features-internals', 'head', _default_features('internals'),
     ['now also in', 'host-release-cargo-default']),
    ('token-pin-48', 'probes', token_pin_48, [item('mod field::fn probe_token'), 'changed:']),
    ('macro-metavar', 'probes', macro_metavar, [item('mod field::fn probe_mv'), 'changed:']),
    ('item-end-let-tail', 'probes', item_end_let_tail, [item('mod field::fn probe_let'), 'changed:']),
    ('item-end-fn-signature', 'probes', item_end_fn_signature, [item('mod field::fn probe_where'), 'changed:']),
    ('normalize-collision', 'probes', normalize_collision, [item('mod field::fn probe_and'), 'new:']),
    ('skipped-attribute', 'probes', skipped_attribute, [item('mod field::struct ProbeAlign'), 'new:']),
    ('cfg-macro-branch', 'probes', cfg_macro_branch, [item('mod field::fn probe_cfgmacro'), 'changed:']),
    ('outofline-module-body', 'opaque-module', outofline_module_body,
     [item('mod field::mod opaque_impl::fn opaque_u32'), 'changed:']),
]


# Attacks checked in normal mode (every configuration expanded) instead of fail-fast mode.
NORMAL_MODE = {'barrier-dropped-inline', 'wipe-volatile-dropped', 'zeroize-extraction-differs'}


def copy_crate(repo, dest):
    """Copy the crate inputs of REPO (src/, Cargo.toml, Cargo.lock) into the new directory DEST."""
    repo, dest = Path(repo), Path(dest)
    shutil.copytree(repo / 'src', dest / 'src', symlinks=True)
    for name in ('Cargo.toml', 'Cargo.lock'):
        if (repo / name).exists():
            shutil.copyfile(repo / name, dest / name)


def make_tree(repo, dest, base, attack=None):
    """Build the tree BASE (+ ATTACK) from REPO's crate in the new directory DEST."""
    copy_crate(repo, dest)
    if BASES[base]:
        BASES[base](Path(dest))
    if attack:
        attack(Path(dest))
