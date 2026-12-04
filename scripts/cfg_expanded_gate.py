#!/usr/bin/env python3
"""The cfg inventory computed by rustc: every item a shipped build compiles differently from the extraction is pinned.

The proofs cover the code the extractions see. Two builds are extracted and proved (extract_hash.BUILDS): the default
build, the crate with `--cfg miri`, no features, dev profile (debug assertions on), into lean/Impl; call that
configuration X (`extraction`). And the zeroize build, the same with `--features zeroize` (scripts/extract.py --features
zeroize), into lean/ImplZ; call it XZ (`extraction-zeroize`). Each shipped configuration S has one reference R(S): XZ if
its `--features` list enables zeroize, X otherwise (every `*-cargo-default` configuration included: `[features] default`
is empty, and were it ever to enable zeroize, comparing with X pins all of the zeroize code, the stricter choice). Other
features of S are not extracted by either build (`internals` changes visibility, `avx2` is a no-op), so what they change
is pinned as a difference from R(S), as it is from X. For X, XZ and every S, rustc macro-expands the crate
(`cargo +NIGHTLY rustc --lib -- -Zunpretty=expanded -F unexpected_cfgs -Zallow-features=`), so every cfg, cfg_attr,
cfg!, debug_assert!, macro-generated attribute and `[features] default` has been applied by the compiler itself. The
helper (scripts/cfg-expanded, `items`) parses each expansion with syn into leaf items with canonical token text (layout,
comments and doc attributes dropped). The differences of S are the items whose text in S differs from their text in
R(S), the items R(S) does not have, and the items of R(S) that S does not compile (an item that shadows a glob import
only under miri, for example): exactly the source that ships in S without being extracted, or the other way round. The
baseline (scripts/cfg-expanded-baseline.json) records the two references (their cargo and rustc arguments) and R(S) of
every configuration, which must match the gate's exactly, and pins the SHA-256 of each such item per configuration (of a
fixed marker for an item S does not compile); a new, changed or vanished difference in any configuration fails and prints
the S and R(S) text of the item, for a reviewer to read before re-recording.

Whole items are pinned, not line hunks: in `if cfg!(not(miri)) { A } else { B }` the expansions of R(S) and S differ only
in the literal (`if false` / `if true`), and the extraction drops the dead branch, so A is pinned through its item.

The matrix: 4 targets (host = x86_64-unknown-linux-gnu, passed explicitly so the result does not depend on the machine;
avx2 = the host with the target features of an AVX2 build; riscv32imac-unknown-none-elf and riscv64imac-unknown-none-elf,
for which src/ selects its own barriers) x {release, dev} x (Cargo's default features, and every subset of the Cargo
features): 72 configurations (the 32 with zeroize compared with XZ, the other 40 with X), plus X and XZ. Every
expansion runs on the extraction's pinned nightly (NIGHTLY in scripts/setup-tools.sh) so a newer compiler cannot move the
pretty-printer and the digests; the baseline records the `rustc -vV` it was made with, and a different compiler fails.

Matrix completeness. The matrix decides only the cfgs it sets both ways, so the gate requires every cfg src/ can test to
be one of those, or one that never ships:
- rustc checks the names: -F unexpected_cfgs fails an expansion on a custom cfg name or an unknown feature value (and a
  crate-level `#![allow(unexpected_cfgs)]` cannot lower a forbid), a `[lints]` table (which could declare a custom name
  expected) is refused, and -Zallow-features= refuses nightly features (`${concat(..)}` could assemble a cfg name).
- A census lexes src/ with rustc's own lexer (the helper's `lex`). Every identifier, wherever it stands, that is a
  well-known cfg name (rustc's own list, `--print check-cfg`) must be one the matrix sets both ways (miri,
  debug_assertions, feature, target_arch, target_feature) or one that never ships (test, doc, doctest and the tools');
  and every string literal whose value is a value of target_arch or target_feature must be one the matrix sets both
  ways. A cfg name cannot be assembled by macro_rules (identifiers are atomic tokens) and a cfg value is a literal
  token of the source, so a macro can rearrange them but not hide them; proc-macro dependencies, which could, are
  refused.

Not covered: code outside the crate (dependencies, std's own cfgs), codegen (target_feature, inline, black_box
semantics, overflow checks), and a `[features]` change that alters no item (for example `default = ["avx2"]`, a no-op
feature); the manifest policy check covers the last. The matrix is 2^features, so more than 4 features is refused.

Usage: python3 -I scripts/cfg_expanded_gate.py               check the repository against the baseline
       python3 -I scripts/cfg_expanded_gate.py --record      re-record the baseline (full matrix only)
       python3 -I scripts/cfg_expanded_gate.py --show CONFIG print the differences of CONFIG (or `all`) and its reference
       python3 -I scripts/cfg_expanded_gate.py --self-test   attack fixtures (scripts/cfg-expanded/fixtures.py)
Internal options: --root DIR (the crate to check, default the repository), --baseline FILE, --fail-fast (stop at the
first failing configuration; never prints the OK line), --helper BIN (a helper binary already built).
CFG_GATE_SKIP=riscv32,riscv64 (comma-separated target names: host, avx2, riscv32, riscv64) leaves targets out of a
check; the result is then `CFG EXPANDED SKIP` with exit 77, never OK.

The last line of the output is the result: `CFG EXPANDED OK: ...` (exit 0), `CFG EXPANDED FAIL: ...` (exit 1),
`CFG EXPANDED SKIP: ...` (exit 77), `CFG EXPANDED RECORDED: ...` (--record, exit 0).
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent  # scripts/
REPO = HERE.parent
HELPER = HERE / 'cfg-expanded'
BASELINE = HERE / 'cfg-expanded-baseline.json'
SETUP_TOOLS = HERE / 'setup-tools.sh'
sys.path.insert(0, str(HERE))
import extract_hash  # noqa: E402  (stage_crate: the crate exactly as the extraction stages it; the extraction RUSTFLAGS)

NAME = 'CFG EXPANDED'
SKIP_EXIT = 77
HOST = 'x86_64-unknown-linux-gnu'
RISCV32 = 'riscv32imac-unknown-none-elf'
RISCV64 = 'riscv64imac-unknown-none-elf'
# (name, rustc target, extra rustc args). The extraction's own flags come from extract_hash, so the two cannot drift.
TARGETS = [('host', HOST, []), ('avx2', HOST, extract_hash.RUSTFLAGS_AVX2.split()), ('riscv32', RISCV32, []),
           ('riscv64', RISCV64, [])]
# The references: one per extracted build (extract_hash.BUILDS, which scripts/extract.py extracts and scripts/ci.sh's
# extract-hash step checks), each the extraction's own configuration: host, `--cfg miri`, dev, no default features, and
# exactly the build's features. The names are what the output and the baseline call them.
REFERENCE_NAMES = {'Impl': 'extraction', 'ImplZ': 'extraction-zeroize'}


def _references():
    if set(extract_hash.BUILDS) != set(REFERENCE_NAMES):
        raise SystemExit(f'{__file__}: extract_hash.BUILDS has the builds {sorted(extract_hash.BUILDS)}, the gate knows '
                         f'{sorted(REFERENCE_NAMES)}: give every extracted build a reference')
    refs = {}
    for ns, (features, _roots) in extract_hash.BUILDS.items():
        refs[REFERENCE_NAMES[ns]] = dict(
            name=REFERENCE_NAMES[ns], lean=f'lean/{ns}', features=list(features), target=HOST,
            cargo=['--no-default-features'] + (['--features', ','.join(features)] if features else []),
            rustc=extract_hash.RUSTFLAGS_BASE.split(), profile='dev')
    return refs


REFERENCES = _references()
# The fields of a reference the baseline records and must match.
REFERENCE_FIELDS = ('lean', 'features', 'target', 'cargo', 'rustc', 'profile')
MAX_FEATURES = 4
MIN_ITEMS = 150  # the real crate has about 320 leaf items; fewer means the expansion is empty or truncated
# The text pinned for an item of a configuration's reference that the configuration does not compile.
ABSENT = '(not compiled in this configuration)'

# The cfg names the matrix sets both ways, and for target_arch and target_feature the values it sets both ways.
TOGGLED_NAMES = {'miri': 'extraction only', 'debug_assertions': '*-dev vs *-release',
                 'feature': 'every subset of the Cargo features (cargo declares the values: an unknown one fails)',
                 'target_arch': 'by value, below', 'target_feature': 'by value, below'}
TOGGLED_VALUES = {('target_arch', 'x86_64'): 'host-*, avx2-*', ('target_arch', 'riscv32'): 'riscv32-*',
                  ('target_arch', 'riscv64'): 'riscv64-*', ('target_feature', 'avx'): 'avx2-*',
                  ('target_feature', 'avx2'): 'avx2-*'}
# Cfg names whose code no build of the library compiles.
NOT_SHIPPED = {'test': 'only `cargo test` builds of this crate', 'doc': 'rustdoc only', 'doctest': 'rustdoc only',
               'clippy': 'cargo clippy only', 'rustfmt': 'rustfmt only', 'rust_analyzer': 'rust-analyzer only'}

# Environment that would change what cargo or rustc compiles, removed from every cargo call. CARGO_ENCODED_RUSTFLAGS is
# then set empty, which overrides `build.rustflags` and `target.*.rustflags` of any cargo config file. Target-directory
# settings (CARGO_TARGET_DIR, CARGO_BUILD_TARGET_DIR) are kept.
STRIP_ENV = {'RUSTC_BOOTSTRAP', 'RUSTFLAGS', 'CARGO_ENCODED_RUSTFLAGS', 'RUSTC', 'RUSTC_WRAPPER',
             'RUSTC_WORKSPACE_WRAPPER', 'RUSTUP_TOOLCHAIN', 'CARGO_UNSTABLE_BUILD_STD'}
# The profiles' debug assertions are what the matrix toggles: set them explicitly, so a cargo config cannot flip them.
PROFILE_CONFIG = ['--config', 'profile.dev.debug-assertions=true', '--config', 'profile.release.debug-assertions=false']


class GateError(Exception):
    """A failure that ends the run: printed as the final FAIL line."""


def clean_env():
    env = {k: v for k, v in os.environ.items()
           if k not in STRIP_ENV and not k.startswith('CARGO_PROFILE_')
           and not (k.startswith('CARGO_BUILD_') and k != 'CARGO_BUILD_TARGET_DIR')
           and not re.match(r'CARGO_TARGET_[A-Z0-9_]+_(RUSTFLAGS|LINKER|RUNNER)$', k)}
    env['CARGO_ENCODED_RUSTFLAGS'] = ''
    env['RUSTUP_AUTO_INSTALL'] = '0'  # a missing toolchain must fail, not download
    env['CARGO_TERM_COLOR'] = 'never'  # rustc's diagnostics are quoted in the FAIL lines
    return env


def run(cmd, **kw):
    try:
        return subprocess.run(cmd, capture_output=True, env=clean_env(), **kw)
    except OSError as e:
        raise GateError(f'cannot run {cmd[0]}: {e}')


def sha(t):
    return hashlib.sha256(t.encode()).hexdigest()


# ---------------------------------------------------------------------------------------------------------------------
# Toolchain and helper

def pinned_nightly():
    pins = re.findall(r'(?m)^NIGHTLY=(nightly-\d{4}-\d{2}-\d{2})\s*$', SETUP_TOOLS.read_text())
    if len(pins) != 1:
        raise GateError(f'cannot read the pinned nightly (one `NIGHTLY=nightly-YYYY-MM-DD` line) from {SETUP_TOOLS.name}')
    return pins[0]


def check_toolchain(skip):
    """(toolchain, `rustc -vV` release line). Fails, with the exact install command, unless the pinned nightly and the
    targets of the configurations not skipped are installed. Nothing is installed here."""
    nightly = pinned_nightly()
    if not shutil.which('rustup'):
        raise GateError('rustup is not on PATH: the gate runs `cargo +' + nightly + '`; install rustup first')
    r = run(['rustup', 'toolchain', 'list'], text=True)
    names = [ln.split()[0] for ln in r.stdout.splitlines() if ln.strip()]
    if r.returncode != 0 or not any(n == nightly or n.startswith(nightly + '-') for n in names):
        raise GateError(f'the toolchain {nightly} (the extraction nightly, scripts/setup-tools.sh) is not installed; '
                        f'run: rustup toolchain install {nightly} --profile minimal '
                        f'--target {",".join(sorted({t for _, t, _ in TARGETS}))}')
    r = run(['rustup', 'target', 'list', '--installed', '--toolchain', nightly], text=True)
    installed = set(r.stdout.split())
    need = {t for name, t, _ in TARGETS if name not in skip} | {r['target'] for r in REFERENCES.values()}
    missing = sorted(need - installed)
    if r.returncode != 0 or missing:
        raise GateError(f'{nightly} lacks the target(s) {", ".join(missing) or "(rustup failed)"}; '
                        f'run: rustup target add --toolchain {nightly} {" ".join(missing)}')
    r = run(['rustc', f'+{nightly}', '-vV'], text=True)
    lines = r.stdout.splitlines()
    if r.returncode != 0 or not lines or not lines[0].startswith('rustc '):
        raise GateError(f'rustc +{nightly} -vV failed: {r.stderr.strip()[-300:]}')
    return nightly, lines[0]


def build_helper(nightly):
    """Path of the helper binary, built (release, --locked) from scripts/cfg-expanded."""
    r = run(['cargo', f'+{nightly}', 'build', '--release', '--locked', '--message-format=json', '--manifest-path',
             str(HELPER / 'Cargo.toml')], cwd=HELPER, text=True)
    exe = None
    for line in r.stdout.splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            continue
        if m.get('reason') == 'compiler-artifact' and m.get('executable') and m['target']['name'] == 'cfg-expanded':
            exe = m['executable']
    if r.returncode != 0 or not exe or not Path(exe).is_file():
        raise GateError(f'cannot build the helper {HELPER.relative_to(REPO)}: {r.stderr.strip()[-1200:]}')
    return exe


# ---------------------------------------------------------------------------------------------------------------------
# Matrix, staging, expansion

def shipped_matrix(features):
    """The shipped configurations, the build nearcore ships (host-release-cargo-default) first."""
    out = []
    for tname, target, rargs in TARGETS:
        for prof in ('release', 'dev'):
            out.append(dict(name=f'{tname}-{prof}-cargo-default', target=target, cargo=[], rustc=rargs, profile=prof,
                            features=None))
            for k in range(len(features) + 1):
                for s in combinations(sorted(features), k):
                    fa = ['--no-default-features'] + (['--features', ','.join(s)] if s else [])
                    out.append(dict(name=f'{tname}-{prof}-[{"+".join(s)}]', target=target, cargo=fa, rustc=rargs,
                                    profile=prof, features=list(s)))
    return out


def reference_of(cfg):
    """The name of the reference CFG is compared with: the extracted build with the most features among those whose
    features CFG's `--features` list all enables (XZ for a list with zeroize), else X. A `*-cargo-default`
    configuration (features None: Cargo's default set, which is empty) is compared with X."""
    feats = set(cfg['features'] or ())
    fits = [r for r in REFERENCES.values() if set(r['features']) <= feats]
    best = max(len(r['features']) for r in fits)
    top = [r['name'] for r in fits if len(r['features']) == best]
    if len(top) != 1:
        raise GateError(f'{cfg["name"]}: no single reference ({top}): the extracted builds overlap')
    return top[0]


def stage(root, dest):
    """The crate at ROOT as the extraction stages it (src/, Cargo.toml without [dev-dependencies]) in DEST, plus ROOT's
    Cargo.lock, so dependencies resolve to the versions the repository records."""
    if not (Path(root) / 'Cargo.toml').is_file():
        raise GateError(f'{root} has no Cargo.toml')
    try:
        extract_hash.stage_crate(root, (), dest)
    except (ValueError, OSError) as e:
        raise GateError(f'cannot stage the crate: {e}')
    if (Path(root) / 'Cargo.lock').is_file():
        shutil.copyfile(Path(root) / 'Cargo.lock', dest / 'Cargo.lock')


def expand(crate, cfg, nightly, helper, seq):
    """{item path: canonical text} of the expansion of CRATE under CFG."""
    out = crate / 'expanded' / f'{seq:02d}-{cfg["name"]}.rs'
    out.parent.mkdir(exist_ok=True)
    if out.exists():
        out.unlink()
    cmd = (['cargo', f'+{nightly}', 'rustc', '-q', '--lib', '--manifest-path', str(crate / 'Cargo.toml'),
            '--target', cfg['target']] + PROFILE_CONFIG + cfg['cargo'] + (['--release'] if cfg['profile'] == 'release' else [])
           + ['--', '-Zunpretty=expanded', '-F', 'unexpected_cfgs', '-Zallow-features=', '-o', str(out)] + cfg['rustc'])
    r = run(cmd, cwd=crate, text=True)
    if r.returncode != 0:
        err = [ln for ln in r.stderr.splitlines() if ln.startswith('error')] or r.stderr.strip().splitlines()[-3:]
        raise GateError(f'expansion {cfg["name"]} failed (exit {r.returncode}): {" | ".join(err)[:900]}')
    if not out.is_file() or out.stat().st_size == 0:
        raise GateError(f'expansion {cfg["name"]}: rustc wrote no output')
    p = run([helper, 'items', str(out)], text=True)
    if p.returncode != 0:
        raise GateError(f'expansion {cfg["name"]} does not parse: {p.stderr.strip()[-600:]}')
    items = {}
    for line in p.stdout.splitlines():
        d = json.loads(line)
        if d['path'] in items:
            raise GateError(f'expansion {cfg["name"]}: the helper printed {d["path"]} twice')
        items[d['path']] = d['text']
    nfn = sum(1 for k in items if re.search(r'(^|::)fn \w+(#\d+)?$', k))
    if len(items) < MIN_ITEMS or nfn < MIN_ITEMS // 2:
        raise GateError(f'expansion {cfg["name"]}: only {len(items)} items ({nfn} fns), at least {MIN_ITEMS} expected: '
                        f'an empty or truncated expansion')
    return items


def expected_cfgs(nightly):
    """{cfg name: set of expected values} that rustc knows for the host (`--print check-cfg`)."""
    r = run(['rustc', f'+{nightly}', '-Zunstable-options', '--print', 'check-cfg', '--check-cfg', 'cfg()', '--target',
             HOST], text=True)
    names = {}
    for ln in r.stdout.splitlines():
        m = re.fullmatch(r'cfg\((\w+), values\((.*)\)\)', ln.strip())
        if not m:
            raise GateError(f'cannot parse a line of rustc --print check-cfg: {ln!r}')
        names[m.group(1)] = set(re.findall(r'"([^"\\]*)"', m.group(2)))
    if r.returncode != 0 or len(names) < 20 or not {'target_arch', 'target_feature', 'miri'} <= set(names):
        raise GateError(f'rustc --print check-cfg failed or printed too little ({len(names)} names): '
                        f'{r.stderr.strip()[-300:]}')
    return names


def literal_value(s):
    """The value of the string literal token S (`"..."` with escapes, or a raw string), or None for other literals."""
    m = re.fullmatch(r'[bc]?r(#*)"(.*)"\1', s, re.S)
    if m:
        return m.group(2)
    m = re.fullmatch(r'"(.*)"', s, re.S)
    if not m:
        return None
    body, out, i = re.sub(r'\\\n\s*', '', m.group(1)), [], 0
    while i < len(body):
        if body[i] != '\\':
            out.append(body[i])
            i += 1
            continue
        c = body[i + 1]
        if c == 'x':
            out.append(chr(int(body[i + 2:i + 4], 16)))
            i += 4
        elif c == 'u':
            j = body.index('}', i)
            out.append(chr(int(body[i + 3:j].replace('_', ''), 16)))
            i = j + 1
        else:
            out.append({'n': '\n', 'r': '\r', 't': '\t', '0': '\0'}.get(c, c))
            i += 2
    return ''.join(out)


def census(crate, helper, expected):
    """({cfg name: [file:line, ..]}, {(name, value): [file:line, ..]}): every identifier in src/ that names a cfg, and
    every string literal whose value is a target_arch or target_feature value, found with rustc's lexer."""
    files = sorted((crate / 'src').rglob('*.rs'))
    texts = [f.read_text(encoding='utf-8') for f in files]
    if any('\0' in t for t in texts):
        raise GateError('a file under src/ contains a NUL character')
    r = run([helper, 'lex'], input='\0'.join(texts), text=True)
    lines = r.stdout.splitlines()
    if r.returncode != 0 or len(lines) != len(files):
        raise GateError(f'the census lexer failed: {r.stderr.strip()[-300:]}')
    cfg_names = set(expected) | set(NOT_SHIPPED) | set(TOGGLED_NAMES)
    valued = ('target_arch', 'target_feature')
    names, values = {}, {}
    for f, t, line in zip(files, texts, lines):
        for a, b, kind, _flag in json.loads(line)[1:]:
            where = f'{f.relative_to(crate).as_posix()}:{t.count(chr(10), 0, a) + 1}'
            if kind.startswith('ident:') and kind[6:] in cfg_names:
                names.setdefault(kind[6:], []).append(where)
            elif kind == 'lit':
                v = literal_value(t[a:b])
                for n in valued:
                    if v is not None and v in expected[n]:
                        values.setdefault((n, v), []).append(where)
    return names, values


def manifest_problems(crate, nightly, features, manifest):
    errs = []
    if manifest.get('lints') or manifest.get('workspace', {}).get('lints'):
        errs.append('Cargo.toml has a [lints] table: a check-cfg declaration there would silence -D unexpected_cfgs '
                    'for a custom cfg name; not supported')
    r = run(['cargo', f'+{nightly}', 'metadata', '-q', '--format-version', '1', '--all-features', '--manifest-path',
             str(crate / 'Cargo.toml')], cwd=crate, text=True)
    if r.returncode != 0:
        return errs + [f'cargo metadata failed: {r.stderr.strip()[-400:]}']
    for pkg in json.loads(r.stdout)['packages']:
        if any('proc-macro' in t['kind'] for t in pkg['targets']):
            errs.append(f'dependency {pkg["name"]} is a proc macro: it could emit any cfg, unseen by the census')
    return errs


def census_problems(names, values):
    errs = []
    at = lambda where: ', '.join(where[:4]) + (', ..' if len(where) > 4 else '')  # noqa: E731
    for n, where in sorted(names.items()):
        if n not in TOGGLED_NAMES and n not in NOT_SHIPPED:
            errs.append(f'the cfg name {n} (at {at(where)}) is set both ways by no configuration of the matrix, so '
                        f'code it selects could ship unseen (the census counts every identifier {n}, cfg or not)')
    for (n, v), where in sorted(values.items()):
        if (n, v) not in TOGGLED_VALUES:
            errs.append(f'the literal "{v}" (at {at(where)}) is a value of {n} that no configuration of the matrix '
                        f'sets: code a cfg on it selects could ship unseen (the census counts every such literal)')
    return errs


# ---------------------------------------------------------------------------------------------------------------------
# Baseline

def reference_record(ref):
    return {k: ref[k] for k in REFERENCE_FIELDS}


def load_baseline(path, matrix, rustc, nightly):
    """{config: {path: sha256}} from the baseline file. Fails unless it was recorded with this compiler, for exactly
    this matrix, with exactly these references and the reference of every configuration the gate computes, and every
    entry names configurations of it."""
    matrix_names = [c['name'] for c in matrix]
    path = Path(path)
    if not path.is_file():
        raise GateError(f'no baseline {path.name}: record one with --record (on the full matrix) and review it')
    try:
        bl = json.loads(path.read_text())
        entries, configs, refs, cref = bl['entries'], bl['configs'], bl['references'], bl['config_reference']
        if not isinstance(refs, dict) or not isinstance(cref, dict):
            raise TypeError('references and config_reference must be objects')
    except (ValueError, KeyError, TypeError) as e:
        raise GateError(f'{path.name} is not a baseline: {e!r}')
    if bl.get('toolchain') != nightly or bl.get('rustc') != rustc:
        raise GateError(f'{path.name} was recorded with {bl.get("toolchain")} ({bl.get("rustc")}), this run uses '
                        f'{nightly} ({rustc}): the expansion text depends on the compiler; re-record and review')
    if sorted(configs) != sorted(matrix_names) or len(set(configs)) != len(configs):
        raise GateError(f'{path.name} records the configurations {sorted(set(configs) - set(matrix_names))[:6]} that '
                        f'the matrix does not have, and lacks {sorted(set(matrix_names) - set(configs))[:6]}')
    for name in sorted(set(refs) | set(REFERENCES)):
        have = reference_record(REFERENCES[name]) if name in REFERENCES else None
        if refs.get(name) != have:
            raise GateError(f'{path.name} records the reference {name} as {json.dumps(refs.get(name))}, the gate '
                            f'defines it as {json.dumps(have)}: the pinned differences were reviewed against another '
                            f'reference; re-record and review')
    if sorted(cref) != sorted(matrix_names):
        raise GateError(f'{path.name}: config_reference does not name exactly the configurations of the matrix')
    for c in matrix:
        if cref[c['name']] != reference_of(c):
            raise GateError(f'{path.name}: {c["name"]} was reviewed against {cref[c["name"]]}, the gate compares it '
                            f'with {reference_of(c)}; re-record and review')
    want = {c: {} for c in configs}
    if not entries:
        raise GateError(f'{path.name} has no entries: the default build alone has a shipped-only item (opaque_u32)')
    for e in entries:
        for c in e['configs']:
            if c not in want:
                raise GateError(f'{path.name}: entry {e["path"]} lists the configuration {c}, which is not expanded')
            if e['path'] in want[c]:
                raise GateError(f'{path.name}: two entries for {e["path"]} in {c}')
            want[c][e['path']] = e['sha256']
    return want


def compare(cfg, have, want_c, want_all):
    """Error records (kind, path, sha256 or None, text) for configuration CFG: HAVE {path: text} is what it ships
    differently from X now, WANT_C {path: sha256} what the baseline pins for it."""
    errs = []
    for p in sorted(set(have) | set(want_c)):
        h = sha(have[p]) if p in have else None
        if h == want_c.get(p):
            continue
        if h is None:
            errs.append(('vanished', p, want_c[p], None))
        elif p in want_c:
            errs.append(('changed', p, h, have[p]))
        elif any(want_all[c].get(p) == h for c in want_all):
            errs.append(('now also in', p, h, have[p]))
        else:
            errs.append(('new', p, h, have[p]))
    return [(cfg,) + e for e in errs]


def extracted_texts(p, configs, ref_of, refs):
    """The text of item P in the reference of each of CONFIGS, one line per reference."""
    return ''.join(f'\n      extracted ({r}): {(refs[r].get(p) or "(absent)")[:400]}'
                   for r in sorted({ref_of[c] for c in configs}))


def format_errors(records, ref_of, refs):
    """One message per (kind, item, digest), with the configurations it occurs in and the item's text in their
    references."""
    groups = {}
    for cfg, kind, p, h, text in records:
        groups.setdefault((kind, p, h), dict(text=text, configs=[]))['configs'].append(cfg)
    msgs = []
    for (kind, p, h), g in groups.items():
        cs = g['configs']
        where = f'{len(cs)} configuration(s) ({", ".join(cs[:4])}{", .." if len(cs) > 4 else ""})'
        ref = ' / '.join(sorted({ref_of[c] for c in cs}))  # the reference(s) of those configurations
        texts = f'\n      shipped:   {(g["text"] or "")[:400]}' + extracted_texts(p, cs, ref_of, refs)
        if kind == 'vanished':
            msgs.append(f'no longer differs: `{p}` (baseline sha256 {h[:12]}..) in {where} now compiles as in its '
                        f'reference ({ref}){texts}')
        elif kind == 'now also in':
            msgs.append(f'now also in {where}: `{p}` (sha256 {h[:12]}..), reviewed for other configurations only{texts}')
        elif kind == 'changed':
            msgs.append(f'changed: `{p}` (sha256 {h[:12]}..) in {where} differs from the reviewed text{texts}')
        else:
            msgs.append(f'new: `{p}` (sha256 {h[:12]}..) differs from the reference ({ref}) in {where}, '
                        f'not in the baseline{texts}')
    return msgs


# ---------------------------------------------------------------------------------------------------------------------
# The run

def gate(root, baseline, mode, show=None, fail_fast=False, helper=None):
    """Returns (exit code, final line); detail lines are printed as they come."""
    t0 = time.time()
    skip = set(filter(None, os.environ.get('CFG_GATE_SKIP', '').split(',')))
    unknown = skip - {t[0] for t in TARGETS}
    if unknown:
        raise GateError(f'CFG_GATE_SKIP names unknown targets {sorted(unknown)} (known: '
                        f'{", ".join(t[0] for t in TARGETS)})')
    if skip and mode in ('record', 'self-test'):
        raise GateError(f'CFG_GATE_SKIP={",".join(sorted(skip))}: a {mode} runs on the full matrix only')
    nightly, rustc = check_toolchain(skip)
    helper = helper or build_helper(nightly)
    t_helper = time.time() - t0
    with tempfile.TemporaryDirectory(prefix='cfg-expanded-') as tmp:
        crate = Path(tmp) / 'crate'
        stage(Path(root), crate)
        manifest = tomllib.loads((crate / 'Cargo.toml').read_text())
        features = sorted(f for f in manifest.get('features', {}) if f != 'default')
        if len(features) > MAX_FEATURES:
            raise GateError(f'{len(features)} Cargo features: the 2^n matrix is capped at {MAX_FEATURES}')
        full = shipped_matrix(features)
        matrix = [c for c in full if c['name'].split('-')[0] not in skip]
        if show and show != 'all' and show not in {c['name'] for c in full}:
            raise GateError(f'--show {show}: no such configuration (they are {", ".join(c["name"] for c in full[:3])}, ..)')
        ref_of = {c['name']: reference_of(c) for c in full}
        want = load_baseline(baseline, full, rustc, nightly) if mode == 'check' else None
        pre = manifest_problems(crate, nightly, features, manifest)
        cnames, cvalues = census(crate, helper, expected_cfgs(nightly))
        pre += census_problems(cnames, cvalues)
        for e in pre:
            print(f'{NAME} ERROR: {e}')
        if pre:
            return 1, f'{NAME} FAIL: {len(pre)} problem(s) before expanding (first: {pre[0].splitlines()[0][:200]})'
        refs = {name: expand(crate, r, nightly, helper, i) for i, (name, r) in enumerate(REFERENCES.items())}
        shipped, records, failed_at = {}, [], None
        for i, cfg in enumerate(matrix, len(refs)):
            s = expand(crate, cfg, nightly, helper, i)
            ref = refs[ref_of[cfg['name']]]
            diff = {p: t for p, t in s.items() if ref.get(p) != t}
            diff.update({p: ABSENT for p in ref if p not in s})
            shipped[cfg['name']] = diff
            if want is not None:
                rec = compare(cfg['name'], shipped[cfg['name']], want[cfg['name']], want)
                records += rec
                if rec and fail_fast:
                    failed_at = cfg['name']
                    break
    entries = {}
    for c, ents in shipped.items():
        for p, t in ents.items():
            entries.setdefault((p, sha(t)), dict(text=t, configs=[]))['configs'].append(c)
    n_exp = len(shipped) + len(refs)
    secs = f'{time.time() - t0:.1f}s, {t_helper:.1f}s of it toolchain check and helper build'
    def describe(name):
        r = REFERENCES[name]
        return (f'{name} ({r["lean"]}: {" ".join(r["cargo"])}, {" ".join(r["rustc"])}, {r["profile"]}, {r["target"]}; '
                f'{len(refs[name])} items)')
    if mode == 'show':
        if show == 'all':
            for name in REFERENCES:
                cs = [c for c in shipped if ref_of[c] == name]
                print(f'reference {describe(name)}: {len(cs)} configurations: {", ".join(cs)}\n')
        else:
            print(f'{show} is compared with the reference {describe(ref_of[show])}\n')
        for (p, h), e in sorted(entries.items()):
            if show == 'all' or show in e['configs']:
                print(f'{p}  [{len(e["configs"])} configs: {", ".join(sorted(e["configs"]))}]\n'
                      f'  shipped:   {e["text"]}'
                      + ''.join(f'\n  extracted ({r}): {refs[r].get(p) or "(absent)"}'
                                for r in sorted({ref_of[c] for c in e['configs']})) + '\n')
        n = sum(1 for e in entries.values() if show == 'all' or show in e['configs'])
        where = show if show == 'all' else f'{show} (reference {ref_of[show]})'
        return 0, f'{NAME} SHOW: {n} difference(s) from the reference in {where} ({rustc})'
    if mode == 'record':
        data = {'note': 'reviewed differences from the reference of each configuration (config_reference: '
                        'extraction = lean/Impl, the default build; extraction-zeroize = lean/ImplZ, the zeroize build): '
                        '(item, SHA-256 of its canonical text in the configurations listed, or of the marker '
                        + json.dumps(ABSENT) + ' where they do not compile it); `python3 -I '
                        'scripts/cfg_expanded_gate.py --show all` prints them with the reference text',
                'toolchain': nightly, 'rustc': rustc,
                'references': {name: reference_record(r) for name, r in REFERENCES.items()},
                'config_reference': {c['name']: ref_of[c['name']] for c in full},
                'configs': [c['name'] for c in full],
                'entries': [dict(path=p, sha256=h, configs=sorted(e['configs'])) for (p, h), e in sorted(entries.items())]}
        tmpf = Path(baseline).with_name(Path(baseline).name + '.tmp')
        tmpf.write_text(json.dumps(data, indent=1) + '\n')
        os.replace(tmpf, baseline)
        return 0, (f'{NAME} RECORDED: {Path(baseline).name}: {len(entries)} distinct differences over {n_exp} '
                   f'expansions; {rustc}; {secs}')
    msgs = format_errors(records, ref_of, refs)
    for m in msgs:
        print(f'{NAME} ERROR: {m}')
    if msgs:
        where = f'stopped at {failed_at} (fail-fast)' if failed_at else f'{n_exp} expansions'
        return 1, f'{NAME} FAIL: {len(msgs)} difference(s) from the baseline, {where} (first: {msgs[0].splitlines()[0][:220]})'
    if fail_fast:
        return 3, f'{NAME} NO FAILURE in fail-fast mode ({n_exp} expansions): not a gate result'
    if skip:
        return SKIP_EXIT, (f'{NAME} SKIP: CFG_GATE_SKIP={",".join(sorted(skip))}: {len(full) - len(matrix)} of '
                           f'{len(full)} shipped configurations not expanded (the rest match the baseline); not a pass')
    per_cfg = lambda c: sum(1 for e in entries.values() if c in e['configs'])  # noqa: E731
    nref = {name: sum(1 for c in shipped if ref_of[c] == name) for name in REFERENCES}
    return 0, (f'{NAME} OK: ' + ', '.join(f'{len(refs[n])} items in {n} ({nref[n]} configurations compared with it)'
                                         for n in REFERENCES)
               + f'; {len(entries)} distinct differences over {n_exp} expansions, all in the baseline '
               f'({per_cfg("host-release-cargo-default")} in host-release-cargo-default, '
               f'{per_cfg("host-release-[zeroize]")} in host-release-[zeroize]); census: {len(cnames)} cfg names and '
               f'{len(cvalues)} target values in src/, all set both ways by the matrix or never shipped; {rustc}; {secs}')


# ---------------------------------------------------------------------------------------------------------------------
# Self-test

def child(args, helper):
    """Run this script with ARGS; (exit code, output, final line)."""
    r = subprocess.run([sys.executable, '-I', str(Path(__file__).resolve()), '--helper', helper] + args,
                       capture_output=True, text=True)
    out = r.stdout + r.stderr
    lines = [ln for ln in out.splitlines() if ln.strip()]
    return r.returncode, out, (lines[-1] if lines else '(no output)')


def self_test():
    sys.path.insert(0, str(HELPER))
    import fixtures
    t0 = time.time()
    if os.environ.get('CFG_GATE_SKIP'):
        raise GateError('CFG_GATE_SKIP is set: the self-test runs on the full matrix only')
    nightly, rustc = check_toolchain(set())
    helper = build_helper(nightly)
    rows, bad = [], 0

    def row(name, ok, detail, secs):
        nonlocal bad
        bad += not ok
        rows.append(f'{"PASS" if ok else "FAIL"} {name}: {detail} [{secs:.1f}s]')
        print(rows[-1], flush=True)

    with tempfile.TemporaryDirectory(prefix='cfg-expanded-selftest-') as tmp:
        tmp = Path(tmp)
        baselines = {'head': BASELINE}
        # Clean trees: HEAD against the committed baseline (checked once, never recorded); each synthetic base recorded
        # once and checked against its own recording.
        for base in fixtures.BASES:
            t1 = time.time()
            if base == 'head':
                root = REPO
            else:
                root = tmp / f'A-{base}'
                try:
                    fixtures.make_tree(REPO, root, base)
                except fixtures.FixtureError as e:
                    row(f'clean {base}', False, f'cannot build the tree: {e}', time.time() - t1)
                    continue
                baselines[base] = tmp / f'baseline-{base}.json'
                rc, out, last = child(['--record', '--root', str(root), '--baseline', str(baselines[base])], helper)
                if rc != 0 or not last.startswith(f'{NAME} RECORDED:'):
                    row(f'clean {base}', False, f'record exit {rc}: {last[:300]}', time.time() - t1)
                    del baselines[base]
                    continue
            rc, out, last = child(['--root', str(root), '--baseline', str(baselines[base])], helper)
            ok = rc == 0 and last.startswith(f'{NAME} OK:')
            row(f'clean {base}', ok, f'exit {rc}: {last[:240]}', time.time() - t1)
            if not ok:
                baselines.pop(base, None)
        # Attacks: B checked in fail-fast mode; it must FAIL, and the output must contain every needle.
        for name, base, attack, needles in fixtures.ATTACKS:
            t1 = time.time()
            if base not in baselines:
                row(name, False, f'its clean tree ({base}) did not pass', 0)
                continue
            b = tmp / f'B-{name}'
            try:
                fixtures.make_tree(REPO, b, base, attack)
            except fixtures.FixtureError as e:
                row(name, False, f'cannot build the attack tree: {e}', time.time() - t1)
                continue
            mode = [] if name in fixtures.NORMAL_MODE else ['--fail-fast']
            rc, out, last = child(mode + ['--root', str(b), '--baseline', str(baselines[base])], helper)
            missing = [n for n in needles if n not in out]
            ok = rc == 1 and last.startswith(f'{NAME} FAIL:') and not missing
            first = next((ln for ln in out.splitlines() if ln.startswith(f'{NAME} ERROR:')), last)
            first = first.removeprefix(f'{NAME} ERROR: ').removeprefix(f'{NAME} FAIL: ')
            detail = f'B exit {rc}: {first[:230]}' + (f'; MISSING needles {missing}' if missing else '')
            row(name, ok, detail, time.time() - t1)
            shutil.rmtree(b, ignore_errors=True)
        # Fail-closed checks of the gate itself, on HEAD.
        t1 = time.time()
        rc, out, last = child(['--root', str(REPO), '--baseline', str(tmp / 'missing.json')], helper)
        row('missing-baseline', rc == 1 and last.startswith(f'{NAME} FAIL:') and 'no baseline' in last,
            f'exit {rc}: {last[:200]}', time.time() - t1)
        bl = json.loads(BASELINE.read_text())
        for label, edit, needle in (
                ('baseline-extra-config', lambda d: d['configs'].append('host-release-[nonexistent]'), 'does not have'),
                ('baseline-other-rustc', lambda d: d.update(rustc=d['rustc'] + ' (edited)'), 'recorded with'),
                ('baseline-unknown-config-entry',
                 lambda d: d['entries'][0]['configs'].append('aarch64-release-cargo-default'), 'not expanded'),
                # A zeroize configuration recorded as reviewed against X: the gate compares it with XZ.
                ('baseline-zeroize-config-against-x',
                 lambda d: d['config_reference'].update({'host-release-[zeroize]': 'extraction'}),
                 'host-release-[zeroize] was reviewed against extraction, the gate compares it with extraction-zeroize'),
                # XZ recorded as X's configuration (both references the default build).
                ('baseline-xz-is-x',
                 lambda d: d['references'].update({'extraction-zeroize': d['references']['extraction']}),
                 'records the reference extraction-zeroize as'),
                ('baseline-no-references', lambda d: d.pop('references'), 'is not a baseline')):
            t1 = time.time()
            d = json.loads(json.dumps(bl))
            edit(d)
            f = tmp / f'{label}.json'
            f.write_text(json.dumps(d))
            rc, out, last = child(['--root', str(REPO), '--baseline', str(f)], helper)
            row(label, rc == 1 and last.startswith(f'{NAME} FAIL:') and needle in out, f'exit {rc}: {last[:200]}',
                time.time() - t1)
        t1 = time.time()
        trunc = tmp / 'B-truncated'
        fixtures.copy_crate(REPO, trunc)
        for f in (trunc / 'src').rglob('*.rs'):
            f.unlink()
        (trunc / 'src/lib.rs').write_text('#![no_std]\npub fn f() -> u32 { 1 }\n')
        rc, out, last = child(['--fail-fast', '--root', str(trunc), '--baseline', str(BASELINE)], helper)
        row('truncated-expansion', rc == 1 and 'empty or truncated' in out, f'exit {rc}: {last[:200]}', time.time() - t1)
        t1 = time.time()
        r = subprocess.run([sys.executable, '-I', str(Path(__file__).resolve()), '--helper', helper],
                           capture_output=True, text=True, env=dict(os.environ, CFG_GATE_SKIP='host,avx2,riscv32'))
        last = ([ln for ln in (r.stdout + r.stderr).splitlines() if ln.strip()] or ['(no output)'])[-1]
        row('skip-is-not-ok', r.returncode == SKIP_EXIT and last.startswith(f'{NAME} SKIP:'), f'exit {r.returncode}: '
            f'{last[:200]}', time.time() - t1)
    n = len(rows)
    if bad:
        return 1, f'{NAME} SELF-TEST FAIL: {bad} of {n} cases failed ({time.time() - t0:.0f}s)'
    return 0, (f'{NAME} SELF-TEST OK: {len(fixtures.ATTACKS)} attacks each fail for their own reason, '
               f'{len(fixtures.BASES)} clean trees pass, {n - len(fixtures.ATTACKS) - len(fixtures.BASES)} fail-closed '
               f'checks; {rustc}; {time.time() - t0:.0f}s')


def main(argv):
    args = argv[1:]
    root, bl, mode, show, fail_fast, helper = REPO, BASELINE, 'check', None, False, None
    try:
        while args:
            a = args.pop(0)
            if a == '--root':
                root = Path(args.pop(0)).resolve()
            elif a == '--baseline':
                bl = Path(args.pop(0)).resolve()
            elif a == '--record':
                mode = 'record'
            elif a == '--show':
                mode, show = 'show', args.pop(0)
            elif a == '--self-test':
                mode = 'self-test'
            elif a == '--fail-fast':
                fail_fast = True
            elif a == '--helper':
                helper = args.pop(0)
            else:
                raise IndexError
    except IndexError:
        print(__doc__, file=sys.stderr)
        print(f'{NAME} FAIL: bad arguments {argv[1:]}')
        return 2
    try:
        if mode == 'self-test':
            code, final = self_test()
        else:
            code, final = gate(root, bl, mode, show, fail_fast, helper)
    except GateError as e:
        code, final = 1, f'{NAME} FAIL: {e}'
    except Exception as e:  # a bug or an unexpected input still ends in one FAIL line
        import traceback
        traceback.print_exc()
        code, final = 1, f'{NAME} FAIL: internal error {type(e).__name__}: {e}'
    sys.stdout.flush()
    print(final, flush=True)
    return code


if __name__ == '__main__':
    sys.exit(main(sys.argv))
