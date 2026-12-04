#!/usr/bin/env python3
"""The manifest policy of the crate, and the check that a .crate is exactly the input the extraction translated.

Why. The proofs are about lean/Impl, the extraction of src/ and Cargo.toml (scripts/extract_hash.stage_crate) under
`no-default-features = true, features = []`. A dependent compiles something else: the published .crate, whose src/ files and
the Cargo.toml that `cargo package` NORMALIZED (Cargo.toml.orig is kept for reference but is not what Cargo reads), with the
crate's default features. Two things have to hold for "the default build runs the proved code":
  - the manifest selects no code the extraction does not see in the default build: no default feature (`default = ["avx2"]`
    changes no code, so no expansion gate can see it, and `default = ["internals"]` or `["zeroize"]` ships unextracted code),
    no required dependency, no target-specific table, no build script, no lints table (a check-cfg list there would silence
    `-D unexpected_cfgs`), the default library target, and no manifest key this script does not know (fail closed);
  - the package uploaded to crates.io is the extraction input of the commit whose CI passed: its src/ and Cargo.toml.orig
    stage to the digest lean/Impl/extract-report.json records, its normalized manifest agrees with Cargo.toml.orig on
    everything that selects code, it holds no other file, and it was packaged from the expected commit.

Modes (each prints one final line, `MANIFEST POLICY OK|FAIL: ...` or `PACKAGE GATE OK|FAIL: ...`, and exits 0 only with OK):
  --manifest            read the repository's Cargo.toml (and look for build.rs) and apply the policy rules below. No
                        cargo, no network, well under a second: for every pull request (ci.sh step `manifest-policy`).
  --build               for the release job: requires a clean git checkout (`git status` empty, before and after; cargo's
                        own dirty check covers only the packaged files, while this check also reads lean/Impl and
                        scripts/), runs `cargo package --no-verify` (no --allow-dirty, no --offline), finds the .crate
                        through `cargo metadata`, and checks it as --crate does, against the commit at HEAD.
  --crate FILE          check an archive, for example the one downloaded from static.crates.io after publishing;
                        --expect-commit SHA also requires .cargo_vcs_info.json to name that commit.
  --self-test           the policy rules and the package check on fixtures built from this checkout (no cargo, no network):
                        each negative fixture must fail for its own rule, the real manifest and package must pass.

Policy rules (the rule id is printed with each failure):
  default-features  [features].default must be present and exactly [].
  optional-deps     every [dependencies] entry is a table with optional = true.
  target-table      no [target] table (target-specific dependencies are selected by the target, not by the extraction).
  build-deps        no [build-dependencies] (or build_dependencies) table.
  build-script      no `build` key in Cargo.toml (in the normalized manifest only `build = false`, which cargo writes).
  links             no `links` key.
  build-rs          no build.rs file next to Cargo.toml (cargo would run it even without a `build` key).
  lints-table       no [lints] table.
  lib-path          [lib].path is the default src/lib.rs (the normalized manifest must spell it out).
  proc-macro        [lib] is not a proc macro.
  unknown-key       no top-level, [package], [lib], [workspace] or [dependencies.*] key outside the allowlists below.
Package rules: archive (an unsafe path, link or special file, or not exactly one top-level directory), archive-file (a file
outside Cargo.toml, Cargo.toml.orig, Cargo.lock, .cargo_vcs_info.json, README.md, LICENSE-MIT, LICENSE-APACHE and src/**.rs),
file-set (src/ of the package differs from src/ of the checkout), digest (stage_crate of the package is not the recorded
extract_inputs_sha256), manifest-drift (the normalized manifest selects other code than Cargo.toml.orig), vcs-info
(.cargo_vcs_info.json missing, dirty, not at the package root of the repository, or another commit), and the policy rules on
both manifests.

What it does not check: that lean/Impl is the extraction of the committed src/ (the `lean` job of ci.yml does, and the
release guard scripts/require-ci-ok.sh makes the release wait for it on the same commit), and Cargo's own reading of the
TOML, which is trusted.
"""
import argparse
import io
import json
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from pathlib import Path

sys.dont_write_bytecode = True  # importing scripts/extract_hash.py must not leave files behind in the release checkout
ROOT = Path(__file__).resolve().parent.parent
LIB_RS = 'src/lib.rs'

# Allowlists (fail closed: a key that is not listed is an `unknown-key` failure until someone reviews what it selects and
# adds it here). Keys that have a rule of their own (target, build-dependencies, lints, build, links, proc-macro) are
# reported by that rule instead.
TOP_KEYS = {'package', 'lib', 'features', 'dependencies', 'dev-dependencies', 'profile', 'workspace'}
RULED_TOP_KEYS = {'target', 'build-dependencies', 'build_dependencies', 'lints'}
PACKAGE_KEYS = {'name', 'version', 'edition', 'rust-version', 'license', 'license-file', 'description', 'repository',
                'readme', 'keywords', 'categories', 'include', 'exclude', 'documentation', 'homepage', 'authors', 'publish',
                'metadata'}
# Keys `cargo package` writes into the normalized manifest, always as `false`.
NORMALIZED_FALSE_KEYS = {'build', 'autolib', 'autobins', 'autoexamples', 'autotests', 'autobenches'}
LIB_KEYS = {'name', 'path'}
WORKSPACE_KEYS = set()  # the root [workspace] is empty: no members, no inheritance, no [workspace.lints]
DEP_KEYS = {'version', 'optional', 'default-features', 'features', 'package'}
# Files a package may hold besides src/**/*.rs (Cargo adds Cargo.toml.orig, Cargo.lock and .cargo_vcs_info.json itself).
PACKAGE_FILES = {'Cargo.toml', 'Cargo.toml.orig', 'Cargo.lock', '.cargo_vcs_info.json', 'README.md', 'LICENSE-MIT',
                 'LICENSE-APACHE'}
SHA1 = re.compile(r'[0-9a-f]{40}')


def policy(m, name, normalized=False, root=None):
    """(rule, message) pairs for the parsed manifest M. NORMALIZED: M is the Cargo.toml `cargo package` wrote. ROOT: the
    directory of the manifest, to look for build.rs (a source checkout only)."""
    errs = []
    pkg = m.get('package', {})
    lib = m.get('lib', {})
    for k in sorted(set(m) - TOP_KEYS - RULED_TOP_KEYS):
        errs.append(('unknown-key', f'{name}: top-level key [{k}] is not in the allowlist'))
    allowed_pkg = PACKAGE_KEYS | (NORMALIZED_FALSE_KEYS if normalized else set())
    for k in sorted(set(pkg) - allowed_pkg - {'build', 'links'}):
        errs.append(('unknown-key', f'{name}: [package] key {k} is not in the allowlist'))
    if normalized:
        for k in sorted(NORMALIZED_FALSE_KEYS & set(pkg)):
            if pkg[k] is not False and k != 'build':
                errs.append(('unknown-key', f'{name}: package.{k} = {pkg[k]!r} (cargo writes false)'))
    for k in sorted(set(lib) - LIB_KEYS - {'proc-macro', 'proc_macro'}):
        errs.append(('unknown-key', f'{name}: [lib] key {k} is not in the allowlist'))
    ws = m.get('workspace', {})
    for k in sorted(set(ws) - WORKSPACE_KEYS if isinstance(ws, dict) else ['(not a table)']):
        errs.append(('unknown-key', f'{name}: [workspace] key {k} is not in the allowlist'))

    feats = m.get('features', {})
    if 'default' not in feats:
        errs.append(('default-features', f'{name}: [features] has no `default = []` line'))
    elif feats['default'] != []:
        errs.append(('default-features', f'{name}: default features {feats["default"]} (the extraction runs with none, so '
                                         'the default build would compile code that was never extracted)'))
    deps = m.get('dependencies', {})
    for dep, d in sorted(deps.items()):
        if not isinstance(d, dict) or d.get('optional') is not True:
            errs.append(('optional-deps', f'{name}: dependency {dep} is not optional (compiled into every build, never '
                                          'extracted)'))
        if isinstance(d, dict):
            for k in sorted(set(d) - DEP_KEYS):
                errs.append(('unknown-key', f'{name}: [dependencies.{dep}] key {k} is not in the allowlist'))
    if 'target' in m:
        errs.append(('target-table', f'{name}: target-specific tables {sorted(m["target"])}'))
    for k in ('build-dependencies', 'build_dependencies'):
        if k in m:
            errs.append(('build-deps', f'{name}: [{k}] present'))
    if 'build' in pkg and not (normalized and pkg['build'] is False):
        errs.append(('build-script', f'{name}: package.build = {pkg["build"]!r}'))
    if 'links' in pkg:
        errs.append(('links', f'{name}: package.links = {pkg["links"]!r}'))
    if root is not None and (Path(root) / 'build.rs').exists():
        errs.append(('build-rs', f'{name}: build.rs exists next to it (cargo runs it as a build script)'))
    if 'lints' in m:
        errs.append(('lints-table', f'{name}: [lints] table present (a check-cfg list there silences -D unexpected_cfgs)'))
    path = lib.get('path', None if normalized else LIB_RS)
    if path != LIB_RS:
        errs.append(('lib-path', f'{name}: [lib] path is {path!r}, not {LIB_RS}'))
    if lib.get('proc-macro') or lib.get('proc_macro'):
        errs.append(('proc-macro', f'{name}: [lib] is a proc macro'))
    return errs


def manifest_check(root):
    """Policy errors of the Cargo.toml in the directory ROOT."""
    p = Path(root) / 'Cargo.toml'
    if p.is_symlink() or not p.is_file():
        return [('unknown-key', f'{p} is missing or not a regular file')]
    try:
        m = tomllib.loads(p.read_text())
    except (tomllib.TOMLDecodeError, UnicodeDecodeError) as e:
        return [('unknown-key', f'Cargo.toml is not valid TOML: {e}')]
    return policy(m, 'Cargo.toml', root=root)


def load_extract_hash(repo):
    sys.path.insert(0, str(Path(repo) / 'scripts'))
    try:
        import extract_hash
    finally:
        sys.path.pop(0)
    return extract_hash


def unpack(crate_bytes, dest):
    """Unpack a .crate (gzip tar with one top-level directory) into DEST. Returns (package root or None, errors)."""
    errs = []
    try:
        tf = tarfile.open(fileobj=io.BytesIO(crate_bytes), mode='r:gz')
    except Exception as e:  # tarfile, gzip and zlib each raise their own errors on a damaged archive
        return None, [('archive', f'not a gzip tar archive: {e}')]
    with tf:
        try:
            members = tf.getmembers()
        except Exception as e:
            return None, [('archive', f'truncated or corrupt archive: {e}')]
        tops = {m.name.split('/', 1)[0] for m in members}
        if len(tops) != 1:
            errs.append(('archive', f'{len(tops)} top-level entries: {sorted(tops)[:5]}'))
        for m in members:
            parts = m.name.split('/')
            if m.name.startswith('/') or '..' in parts:
                errs.append(('archive', f'unsafe path {m.name!r}'))
            elif not (m.isfile() or m.isdir()):
                errs.append(('archive', f'{m.name}: not a regular file or directory (type {m.type!r})'))
        if errs:
            return None, errs
        tf.extractall(dest, filter='data')
    return Path(dest) / tops.pop(), []


def dep_view(d):
    """The code-selecting fields of one dependency entry (string requirement or table)."""
    if isinstance(d, str):
        d = {'version': d}
    return {'version': d.get('version'), 'optional': d.get('optional', False) is True,
            'default-features': d.get('default-features', d.get('default_features', True)) is not False,
            'features': sorted(d.get('features', [])), 'package': d.get('package'), 'git': d.get('git')}


def manifest_view(m):
    """What selects code in a manifest, in a form that is equal for Cargo.toml.orig and its normalized Cargo.toml."""
    pkg = m.get('package', {})
    lib = dict(m.get('lib', {}))
    lib.setdefault('path', LIB_RS)
    return {'name': pkg.get('name'), 'version': pkg.get('version'), 'edition': pkg.get('edition', '2015'),
            'build': pkg.get('build') or None, 'links': pkg.get('links'), 'lib.path': lib.get('path'),
            'lib.proc-macro': bool(lib.get('proc-macro', lib.get('proc_macro', False))),
            'lib.crate-type': lib.get('crate-type'),
            'features': {k: sorted(v) for k, v in m.get('features', {}).items()},
            'dependencies': {k: dep_view(v) for k, v in m.get('dependencies', {}).items()},
            'build-dependencies': sorted(m.get('build-dependencies', {})), 'target': sorted(m.get('target', {})),
            'lints': m.get('lints')}


def vcs_check(root, expect_commit):
    p = root / '.cargo_vcs_info.json'
    if not p.is_file():
        return [('vcs-info', '.cargo_vcs_info.json is missing (not packaged from a git checkout)')]
    try:
        info = json.loads(p.read_text())
        sha = info['git']['sha1']
    except (ValueError, KeyError, TypeError) as e:
        return [('vcs-info', f'.cargo_vcs_info.json is malformed: {e!r}')]
    errs = []
    if not isinstance(sha, str) or not SHA1.fullmatch(sha):
        errs.append(('vcs-info', f'.cargo_vcs_info.json names no commit: {sha!r}'))
    if info['git'].get('dirty'):
        errs.append(('vcs-info', 'packaged from a dirty checkout (.cargo_vcs_info.json: dirty = true)'))
    if info.get('path_in_vcs', '') != '':
        errs.append(('vcs-info', f'path_in_vcs = {info["path_in_vcs"]!r}, not the repository root'))
    if expect_commit and sha != expect_commit:
        errs.append(('vcs-info', f'packaged from commit {sha}, expected {expect_commit}'))
    return errs


def check_archive(repo, crate_bytes, expected_digest=None, expect_commit=None, need_vcs=True):
    """(rule, message) errors for the .crate CRATE_BYTES against the checkout REPO. EXPECTED_DIGEST overrides the digest
    recorded in lean/Impl/extract-report.json (self-test)."""
    repo = Path(repo)
    eh = load_extract_hash(repo)
    roots = eh.read_roots(repo / 'scripts/extract-roots.txt')
    want = expected_digest or json.loads((repo / 'lean/Impl/extract-report.json').read_text()).get('extract_inputs_sha256')
    if not want:
        return [('digest', 'lean/Impl/extract-report.json records no extract_inputs_sha256')]
    errs = []
    with tempfile.TemporaryDirectory() as tmp:
        root, problems = unpack(crate_bytes, Path(tmp) / 'unpacked')
        if problems:
            return problems
        files = sorted(p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file())
        for f in files:
            if f.startswith('src/'):
                if not f.endswith('.rs'):
                    errs.append(('archive-file', f'{f} under src/ is not a .rs file'))
            elif f not in PACKAGE_FILES:
                errs.append(('archive-file', f'{f} is not a file the package may hold'))
        orig, norm = root / 'Cargo.toml.orig', root / 'Cargo.toml'
        if not orig.is_file() or not norm.is_file() or not (root / 'src').is_dir():
            return errs + [('archive-file', 'the package lacks Cargo.toml, Cargo.toml.orig or src/')]
        # file set: the package's src/ is the checkout's src/
        pkg_src = {f for f in files if f.startswith('src/')}
        git_src = {p.relative_to(repo).as_posix() for p in (repo / 'src').rglob('*') if p.is_file()}
        for f in sorted(pkg_src ^ git_src):
            errs.append(('file-set', f'{f} is in {"the package" if f in pkg_src else "src/ of the checkout"} only'))
        # digest of what the extraction would read from this package (src/ + Cargo.toml.orig, staged as extract.py does)
        view = Path(tmp) / 'as-extracted'
        shutil.copytree(root / 'src', view / 'src')
        shutil.copyfile(orig, view / 'Cargo.toml')
        try:
            digest = eh.stage_crate(view, roots, Path(tmp) / 'staged')
            if digest != want:
                errs.append(('digest', f'the package is not the extraction input: stage_crate(package) = {digest}, '
                                       f'expected {want}'))
        except ValueError as e:
            errs.append(('digest', f'stage_crate on the package: {e}'))
        # the manifest Cargo reads selects the same code as the one the extraction read, and both obey the policy
        try:
            mo, mn = tomllib.loads(orig.read_text()), tomllib.loads(norm.read_text())
        except (tomllib.TOMLDecodeError, UnicodeDecodeError) as e:
            return errs + [('manifest-drift', f'a manifest in the package is not valid TOML: {e}')]
        vo, vn = manifest_view(mo), manifest_view(mn)
        for k in vo:
            if vo[k] != vn[k]:
                errs.append(('manifest-drift', f'normalized Cargo.toml differs from Cargo.toml.orig in {k}: '
                                               f'{vn[k]!r} vs {vo[k]!r}'))
        errs += policy(mo, 'Cargo.toml.orig') + policy(mn, 'Cargo.toml (normalized)', normalized=True)
        if need_vcs:
            errs += vcs_check(root, expect_commit)
    return errs


def git(repo, *args):
    out = subprocess.run(['git', '-C', str(repo), *args], capture_output=True, text=True)
    if out.returncode != 0:
        raise RuntimeError(f'git {" ".join(args)} failed: {out.stderr.strip()[-500:]}')
    return out.stdout


def build_crate(repo):
    """(crate bytes, HEAD commit, errors). Packages the clean checkout REPO with `cargo package --no-verify`."""
    repo = Path(repo)
    dirty = git(repo, 'status', '--porcelain', '--untracked-files=all')
    if dirty.strip():
        return None, None, [('clean-tree', 'the checkout is not clean (a release is built from a clean checkout):\n'
                             + dirty.rstrip()[:2000])]
    head = git(repo, 'rev-parse', 'HEAD').strip()
    meta_run = subprocess.run(['cargo', 'metadata', '--no-deps', '--format-version', '1'], cwd=repo, capture_output=True,
                              text=True)
    if meta_run.returncode != 0:
        return None, head, [('build', 'cargo metadata failed:\n' + meta_run.stderr[-2000:])]
    meta = json.loads(meta_run.stdout)
    manifest = (repo / 'Cargo.toml').resolve()
    pkgs = [p for p in meta['packages'] if Path(p['manifest_path']).resolve() == manifest]
    if len(pkgs) != 1:
        return None, head, [('build', f'cargo metadata lists {len(pkgs)} packages for {manifest}')]
    crate = Path(meta['target_directory']) / 'package' / f'{pkgs[0]["name"]}-{pkgs[0]["version"]}.crate'
    crate.unlink(missing_ok=True)  # a crate left by an earlier run must not be read instead of this one
    out = subprocess.run(['cargo', 'package', '--no-verify'], cwd=repo, capture_output=True, text=True)
    if out.returncode != 0:
        return None, head, [('build', 'cargo package --no-verify failed:\n' + out.stderr[-2000:])]
    if not crate.is_file():
        return None, head, [('build', f'cargo package succeeded but {crate} does not exist')]
    print(f'packaged {crate} from {head}')
    data = crate.read_bytes()
    dirty = git(repo, 'status', '--porcelain', '--untracked-files=all')
    if dirty.strip():
        return None, head, [('clean-tree', 'cargo package left the checkout dirty (release-plz publishes from it next):\n'
                             + dirty.rstrip()[:2000])]
    return data, head, []


# ---------------------------------------------------------------------------------------------------------------- self-test

def sub1(text, old, new):
    """TEXT with the single occurrence of OLD replaced by NEW (a fixture whose anchor moved must not silently pass)."""
    if text.count(old) != 1:
        raise AssertionError(f'self-test fixture anchor {old!r} occurs {text.count(old)} times in Cargo.toml')
    return text.replace(old, new)


def manifest_fixtures(orig):
    """(name, Cargo.toml text, extra files, the one rule it must fire) for the --manifest rules; None = must pass."""
    after_name = 'name = "ml-dsa-lean"\n'
    zeroize_dep = 'zeroize = { version = "1.9", default-features = false, optional = true }'
    return [
        ('the repository Cargo.toml', orig, {}, None),
        ('default = ["zeroize"]', sub1(orig, 'default = []', 'default = ["zeroize"]'), {}, 'default-features'),
        ('default = ["internals"]', sub1(orig, 'default = []', 'default = ["internals"]'), {}, 'default-features'),
        ('default = ["avx2"] (changes no code, so only this rule can see it)',
         sub1(orig, 'default = []', 'default = ["avx2"]'), {}, 'default-features'),
        ('no default line', sub1(orig, 'default = []\n', ''), {}, 'default-features'),
        ('a non-optional dependency', sub1(orig, zeroize_dep, 'zeroize = { version = "1.9", default-features = false }'),
         {}, 'optional-deps'),
        ('a dependency given as a version string', sub1(orig, zeroize_dep, 'zeroize = "1.9"'), {}, 'optional-deps'),
        ("a [target.'cfg(unix)'.dependencies] table", orig + "\n[target.'cfg(unix)'.dependencies]\nlibc = \"1\"\n", {},
         'target-table'),
        ('build = "build.rs"', sub1(orig, after_name, after_name + 'build = "build.rs"\n'), {}, 'build-script'),
        ('links = "x"', sub1(orig, after_name, after_name + 'links = "x"\n'), {}, 'links'),
        ('a build.rs file without a build key', orig, {'build.rs': 'fn main() {}\n'}, 'build-rs'),
        ('a [build-dependencies] table', orig + '\n[build-dependencies]\ncc = "1"\n', {}, 'build-deps'),
        ('a [lints.rust] table', orig + "\n[lints.rust]\nunexpected_cfgs = { level = \"warn\", check-cfg = ['cfg(x)'] }\n",
         {}, 'lints-table'),
        ('[lib] path = "src/other.rs"', orig + '\n[lib]\npath = "src/other.rs"\n', {}, 'lib-path'),
        ('[lib] proc-macro = true', orig + '\n[lib]\nproc-macro = true\n', {}, 'proc-macro'),
        ('an unknown top-level key ([patch.crates-io])', orig + '\n[patch.crates-io]\nzeroize = { path = "z" }\n', {},
         'unknown-key'),
        ('an unknown [package] key (resolver)', sub1(orig, after_name, after_name + 'resolver = "3"\n'), {},
         'unknown-key'),
        ('a [workspace] key (members)', sub1(orig, '\n[workspace]\n', '\n[workspace]\nmembers = ["x"]\n'), {},
         'unknown-key'),
    ]


def make_crate(files):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode='w:gz') as tf:
        for name, text in files.items():
            data = text.encode()
            ti = tarfile.TarInfo(name if name.startswith(('/', '..')) else f'pkg-0.0.0/{name}')
            ti.size = len(data)
            tf.addfile(ti, io.BytesIO(data))
    return buf.getvalue()


def self_test(repo):
    repo = Path(repo)
    bad = 0

    def report(name, errs, rule, exact):
        nonlocal bad
        fired = {r for r, _ in errs}
        if rule is None:
            good = not errs
        else:
            good = fired == {rule} if exact else rule in fired
        bad += not good
        detail = 'pass' if not errs else 'fail: ' + ' | '.join(f'[{r}] {m}' for r, m in errs)
        print(f'{"ok" if good else "SELF-TEST FAIL"}: {name}: {detail[:220]}')

    # 1. --manifest rules: every fixture fires exactly its own rule; the repository's manifest fires none.
    orig = (repo / 'Cargo.toml').read_text()
    for name, text, extra, rule in manifest_fixtures(orig):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / 'Cargo.toml').write_text(text)
            for rel, content in extra.items():
                (Path(tmp) / rel).write_text(content)
            report(f'manifest: {name}', manifest_check(tmp), rule, exact=True)
    report('manifest: this checkout', manifest_check(repo), None, exact=True)

    # 2. package check: fixture packages built from this checkout. Each one is compared with the digest of the checkout
    # itself (not with the committed report), so the self-test does not depend on lean/Impl being current.
    src = {p.relative_to(repo).as_posix(): p.read_text() for p in (repo / 'src').rglob('*.rs')}
    if not src:
        print('SELF-TEST FAIL: src/ has no .rs files')
        return False
    eh = load_extract_hash(repo)
    roots = eh.read_roots(repo / 'scripts/extract-roots.txt')

    def digest_of(cargo_toml):
        with tempfile.TemporaryDirectory() as tmp:
            v = Path(tmp) / 'v'
            for rel, text in src.items():
                (v / rel).parent.mkdir(parents=True, exist_ok=True)
                (v / rel).write_text(text)
            (v / 'Cargo.toml').write_text(cargo_toml)
            return eh.stage_crate(v, roots, Path(tmp) / 's')

    def norm_of(text):
        """A stand-in for cargo's normalization: the same TOML without comments, the [dev-dependencies] dropped (cargo
        drops the path and git ones), and the keys cargo adds."""
        lines = [l for l in text.splitlines() if not l.lstrip().startswith('#')]
        out = '\n'.join(lines) + '\n'
        out = re.sub(r'(?ms)^\[dev-dependencies\]\n.*?(?=^\[|\Z)', '', out)
        out = sub1(out, 'name = "ml-dsa-lean"\n', 'name = "ml-dsa-lean"\nbuild = false\nautolib = false\n')
        return out + '\n[lib]\nname = "ml_dsa_lean"\npath = "src/lib.rs"\n'

    sha = '0123456789abcdef0123456789abcdef01234567'
    vcs = json.dumps({'git': {'sha1': sha}, 'path_in_vcs': ''})

    def files(src_over=None, orig_text=orig, norm_text=None, extra=None, vcs_text=vcs):
        f = dict(src)
        f.update(src_over or {})
        f['Cargo.toml.orig'] = orig_text
        f['Cargo.toml'] = norm_text if norm_text is not None else norm_of(orig_text)
        f['README.md'] = 'readme\n'
        if vcs_text is not None:
            f['.cargo_vcs_info.json'] = vcs_text
        f.update(extra or {})
        return f

    real = digest_of(orig)
    dz = sub1(orig, 'default = []', 'default = ["zeroize"]')
    first = sorted(src)[0]
    cases = [
        # (name, files, the rule it must fire (None: must pass), digest to compare with, rule that must NOT fire)
        ('the real package', files(), None, real, None),
        ('one changed byte in src', files({first: src[first] + ' '}), 'digest', real, None),
        ('default = ["zeroize"] in both manifests', files(orig_text=dz), 'digest', real, None),
        ('normalized manifest turns on a default feature',
         files(norm_text=sub1(norm_of(orig), 'default = []', 'default = ["zeroize"]')), 'manifest-drift', real, None),
        ('extra non-.rs file under src', files(extra={'src/data.bin': 'x'}), 'archive-file', real, None),
        ('a [target] table in the normalized manifest',
         files(norm_text=norm_of(orig) + '\n[target.\'cfg(unix)\'.dependencies]\nlibc = "1"\n'), 'target-table', real,
         None),
        # The hole of H-E2E-1: default = ["zeroize"] AND a regenerated report, so the digest matches; only the policy sees it.
        ('default = ["zeroize"] with a regenerated report (digest matches)', files(orig_text=dz), 'default-features',
         digest_of(dz), 'digest'),
        ('a build.rs at the package root', files(extra={'build.rs': 'fn main() {}\n'}), 'archive-file', real, None),
        ('a src file the checkout lacks', files(extra={'src/extra.rs': '// x\n'}), 'file-set', real, None),
        ('an unsafe path in the archive', files(extra={'../evil.rs': 'x'}), 'archive', real, None),
        ('packaged from a dirty checkout',
         files(vcs_text=json.dumps({'git': {'sha1': sha, 'dirty': True}, 'path_in_vcs': ''})), 'vcs-info', real, None),
        ('no .cargo_vcs_info.json', files(vcs_text=None), 'vcs-info', real, None),
    ]
    for name, f, rule, want, must_not in cases:
        errs = check_archive(repo, make_crate(f), want)
        if must_not and any(r == must_not for r, _ in errs):
            errs = errs + [('self-test', f'rule {must_not} fired but must not')]
            rule = 'never-matches'
        report(f'package: {name}', errs, rule, exact=False)
    errs = check_archive(repo, make_crate(files()), real, expect_commit='f' * 40)
    report('package: packaged from another commit', errs, 'vcs-info', exact=True)
    errs = check_archive(repo, b'\x1f\x8b\x08\x00 truncated', real)
    report('package: a truncated archive', errs, 'archive', exact=True)
    return bad == 0


def print_errors(errs):
    for rule, msg in errs:
        print(f'  [{rule}] {msg}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--manifest', action='store_true')
    g.add_argument('--build', action='store_true')
    g.add_argument('--crate', metavar='FILE')
    g.add_argument('--self-test', action='store_true')
    ap.add_argument('--expect-commit', metavar='SHA', help='with --crate: the commit .cargo_vcs_info.json must name')
    a = ap.parse_args()
    if a.expect_commit and not SHA1.fullmatch(a.expect_commit):
        ap.error('--expect-commit takes a full 40-hex-digit commit id')

    if a.self_test:
        try:
            ok = self_test(ROOT)
        except Exception as e:  # a crash is a failure, never an OK
            print(f'SELF-TEST FAIL: {type(e).__name__}: {e}')
            ok = False
        print('PACKAGE GATE SELF-TEST ' + ('OK' if ok else 'FAIL'))
        return 0 if ok else 1

    if a.manifest:
        try:
            errs = manifest_check(ROOT)
        except Exception as e:  # a malformed manifest shape (`features = 1`) is a failure, never a traceback or an OK
            errs = [('unknown-key', f'Cargo.toml could not be checked: {type(e).__name__}: {e}')]
        print_errors(errs)
        if errs:
            print(f'MANIFEST POLICY FAIL: {len(errs)} problem(s) in Cargo.toml (rules: '
                  f'{", ".join(sorted({r for r, _ in errs}))})')
            return 1
        print('MANIFEST POLICY OK: Cargo.toml has default = [], only optional dependencies, no target/build/lints tables, '
              'no build script, the default [lib] and only allowlisted keys')
        return 0

    try:
        if a.build:
            data, commit, errs = build_crate(ROOT)
            if not errs:
                errs = check_archive(ROOT, data, expect_commit=commit)
            what = f'the package built from {commit}' if commit else 'the package of this checkout'
        else:
            data = Path(a.crate).read_bytes()
            errs = check_archive(ROOT, data, expect_commit=a.expect_commit)
            what = f'{Path(a.crate).name}' + (f' (packaged from {a.expect_commit})' if a.expect_commit else '')
    except Exception as e:  # a crash is a failure, never an OK
        errs, what = [('error', f'{type(e).__name__}: {e}')], 'the package'
    print_errors(errs)
    if errs:
        print(f'PACKAGE GATE FAIL: {len(errs)} problem(s) with {what} (rules: {", ".join(sorted({r for r, _ in errs}))})')
        return 1
    print(f'PACKAGE GATE OK: {what} is the extraction input recorded in lean/Impl/extract-report.json, its normalized '
          'manifest selects the same code as Cargo.toml.orig, and both obey the manifest policy')
    return 0


if __name__ == '__main__':
    sys.exit(main())
