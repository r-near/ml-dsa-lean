#!/usr/bin/env python3
"""Policy on the Lake configuration of lean/, against reviewed values held in this script.

Every Lean gate reads the environment that `lake build` produced. The build configuration can change that environment without
touching a .lean file: `moreLeanArgs = ["-Ddebug.skipKernelTC=true"]` on a `[[lean_lib]]` turns the kernel check off for the
whole library (a theorem of `False` then builds, and the axiom and environment gates pass it), a forked Aeneas or Mathlib rev
can carry any axiom-free "proof", and another toolchain is another kernel. A digest of these files would pass whenever a pull
request regenerates it, so this check compares them with values a reviewer approved, in this file:

  * lean/lakefile.toml: only the keys of KEYS, per table (top level, `[[require]]`, `[[lean_lib]]`, `[[lean_exe]]`); an
    unknown key fails, and so do, by name, `moreLeanArgs`, `weakLeanArgs`, `leanOptions`, `moreServerOptions` and
    `precompileModules`. The libraries, the default targets and the one requirement (Aeneas: git URL, tag, subdirectory)
    are pinned; an executable's root must be a SpecTests module (nothing in Impl, ImplZ, Spec, Proofs or ProofsZ is built as a program).
  * no lean/lakefile.lean: when both files exist Lake reads lakefile.lean and ignores lakefile.toml (see LAKEFILE_LEAN), so a
    Lean-syntax configuration would bypass every rule above.
  * lean/lean-toolchain is TOOLCHAIN. .github/actions/setup-lean installs elan with `--default-toolchain none` (elan then
    installs the toolchain lean-toolchain names); scripts/setup-tools.sh names the same TOOLCHAIN; nothing under .github/ or
    scripts/ names another `leanprover/lean4:` toolchain or overrides elan's choice (`ELAN_TOOLCHAIN`, `elan override`,
    `elan default`, `+leanprover/...`).
  * lean/lake-manifest.json: exactly the packages of PACKAGES, each with its reviewed URL, commit, input rev and subdirectory;
    a new, missing or moved package fails. The Aeneas tag in lakefile.toml is the manifest's `inputRev` for Aeneas.

Updating a reviewed value (a toolchain or Aeneas bump) is an edit of this file, reviewed like the change it allows.

Usage: python3 -I scripts/check-lake-config.py [--self-test]
Prints `LAKE CONFIG OK: ...` and exits 0 only when every rule holds; otherwise `LAKE CONFIG FAIL: ...` lines and exit 1.
"""
import json
import re
import shutil
import sys
import tempfile
import tomllib
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent

TOOLCHAIN = 'leanprover/lean4:v4.31.0'

# With both lakefile.lean and lakefile.toml in a package directory, Lake 4.31 loads lakefile.lean and only prints
# `lakefile.lean and lakefile.toml are both present; using lakefile.lean` (checked with a two-file project on the build box:
# the default target of lakefile.lean was built, the one of lakefile.toml was not).
LAKEFILE_LEAN = 'lean/lakefile.lean'

# Allowed keys per table of lean/lakefile.toml. Anything else fails.
KEYS = {
    'top': {'name', 'version', 'defaultTargets', 'require', 'lean_lib', 'lean_exe'},
    'require': {'name', 'git', 'rev', 'subDir'},
    'lean_lib': {'name'},
    'lean_exe': {'name', 'root'},
}
# Named so the message says why; none of them is in KEYS, so they fail as unknown keys too.
FORBIDDEN = {'moreLeanArgs', 'weakLeanArgs', 'leanOptions', 'moreServerOptions', 'precompileModules', 'moreLinkArgs',
             'extraDepTargets', 'roots', 'globs', 'srcDir', 'buildDir', 'leanLibDir', 'nativeLibDir', 'buildType',
             'backend', 'platformIndependent', 'packagesDir'}

PACKAGE_NAME = 'MlDsaLean'
DEFAULT_TARGETS = ['Impl', 'ImplZ', 'Spec', 'Proofs', 'ProofsZ']
LIBS = ['Impl', 'ImplZ', 'Spec', 'Proofs', 'ProofsZ', 'SpecTests']
EXE_ROOT_PREFIX = 'SpecTests.'
REQUIRE = {'name': 'aeneas', 'git': 'https://github.com/cryspen/aeneas', 'rev': 'build-183e4f0', 'subDir': 'backends/lean'}

# name -> (url, rev, inputRev, subDir) of every package of lean/lake-manifest.json.
PACKAGES = {
    'aeneas': ('https://github.com/cryspen/aeneas', '183e4f0642e5f261f89215549366043a9a3d72ff', 'build-183e4f0', 'backends/lean'),
    'mathlib': ('https://github.com/leanprover-community/mathlib4.git', 'fabf563a7c95a166b8d7b6efca11c8b4dc9d911f', 'v4.31.0', None),
    'plausible': ('https://github.com/leanprover-community/plausible', '63045536fe95024e6c18fc7b48e03f506701c5bc', 'main', None),
    'LeanSearchClient': ('https://github.com/leanprover-community/LeanSearchClient', 'c5d5b8fe6e5158def25cd28eb94e4141ad97c843', 'main', None),
    'importGraph': ('https://github.com/leanprover-community/import-graph', '5c7542ed018c78194f1e2b903eaf6a792b74c03d', 'main', None),
    'proofwidgets': ('https://github.com/leanprover-community/ProofWidgets4', '24b0d9dc081c5423f8eec7e866c441e5184f29d9', 'main', None),
    'aesop': ('https://github.com/leanprover-community/aesop', 'e3cb2f741431ce31bf73549fb52316a57368b06f', 'master', None),
    'Qq': ('https://github.com/leanprover-community/quote4', 'f46324995fca5f0483b742e4eb4daec7f4ee50d2', 'master', None),
    'batteries': ('https://github.com/leanprover-community/batteries', 'fa08db58b30eb033edcdab331bba000827f9f785', 'main', None),
    'Cli': ('https://github.com/leanprover/lean4-cli', '92564e5770e4d09f2d86dfbf8ada1e9c715b384c', 'v4.31.0', None),
}

SETUP_LEAN = '.github/actions/setup-lean/action.yml'
SETUP_TOOLS = 'scripts/setup-tools.sh'
TOOLCHAIN_REF = re.compile(r'leanprover/lean4:[\w.\-]+')
ELAN_OVERRIDE = re.compile(r'ELAN_TOOLCHAIN|elan\s+(override|default|toolchain\s+link)|(?<![\w/])\+leanprover/')


def check_lakefile(repo):
    errs = []
    path = repo / 'lean/lakefile.toml'
    if not path.is_file():
        return ['lean/lakefile.toml does not exist']
    try:
        cfg = tomllib.loads(path.read_text(encoding='utf-8'))
    except (tomllib.TOMLDecodeError, UnicodeDecodeError) as e:
        return [f'lean/lakefile.toml does not parse: {e}']

    def keys(table, where, kind):
        for k in table:
            if k in FORBIDDEN:
                errs.append(f'lakefile.toml {where}: key {k} is forbidden (it changes how Lean elaborates or what is built)')
            elif k not in KEYS[kind]:
                errs.append(f'lakefile.toml {where}: unknown key {k} (allowed: {", ".join(sorted(KEYS[kind]))})')

    keys(cfg, 'top level', 'top')
    if cfg.get('name') != PACKAGE_NAME:
        errs.append(f'lakefile.toml: package name is {cfg.get("name")!r}, reviewed {PACKAGE_NAME!r}')
    if cfg.get('defaultTargets') != DEFAULT_TARGETS:
        errs.append(f'lakefile.toml: defaultTargets is {cfg.get("defaultTargets")!r}, reviewed {DEFAULT_TARGETS!r}')
    for kind in ('require', 'lean_lib', 'lean_exe'):
        v = cfg.get(kind, [])
        if not isinstance(v, list) or not all(isinstance(t, dict) for t in v):
            errs.append(f'lakefile.toml: {kind} must be an array of tables ([[{kind}]])')
            cfg[kind] = []
    reqs = cfg.get('require', [])
    for i, t in enumerate(reqs):
        keys(t, f'[[require]] #{i + 1} ({t.get("name")})', 'require')
    if len(reqs) != 1 or {k: reqs[0].get(k) for k in REQUIRE} != REQUIRE or set(reqs[0]) != set(REQUIRE):
        errs.append(f'lakefile.toml: the requirements are {reqs!r}; reviewed exactly one, {REQUIRE!r}')
    libs = cfg.get('lean_lib', [])
    for i, t in enumerate(libs):
        keys(t, f'[[lean_lib]] #{i + 1} ({t.get("name")})', 'lean_lib')
    names = [t.get('name') for t in libs]
    if names != LIBS:
        errs.append(f'lakefile.toml: the libraries are {names!r}, reviewed {LIBS!r}')
    for i, t in enumerate(cfg.get('lean_exe', [])):
        keys(t, f'[[lean_exe]] #{i + 1} ({t.get("name")})', 'lean_exe')
        root = t.get('root')
        if not isinstance(root, str) or not root.startswith(EXE_ROOT_PREFIX):
            errs.append(f'lakefile.toml: executable {t.get("name")!r} has root {root!r}; an executable root must be a '
                        f'{EXE_ROOT_PREFIX}* module')
    return errs


def check_manifest(repo):
    path = repo / 'lean/lake-manifest.json'
    try:
        man = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError) as e:
        return [f'lean/lake-manifest.json does not load: {e}']
    errs = []
    if man.get('packagesDir', '.lake/packages') != '.lake/packages':
        errs.append(f'lake-manifest.json: packagesDir is {man.get("packagesDir")!r}')
    pkgs = man.get('packages')
    if not isinstance(pkgs, list) or not pkgs:
        return errs + ['lake-manifest.json: no packages (the Aeneas requirement must be locked)']
    seen = {}
    for p in pkgs:
        n = p.get('name')
        if n in seen:
            errs.append(f'lake-manifest.json: package {n} listed twice')
        seen[n] = p
    for n in sorted(set(seen) - set(PACKAGES), key=str):
        errs.append(f'lake-manifest.json: package {n} ({seen[n].get("url")}) is not a reviewed package')
    for n in sorted(set(PACKAGES) - set(seen)):
        errs.append(f'lake-manifest.json: reviewed package {n} is missing')
    for n, (url, rev, input_rev, sub) in PACKAGES.items():
        p = seen.get(n)
        if p is None:
            continue
        got = (p.get('type'), p.get('url'), p.get('rev'), p.get('inputRev'), p.get('subDir'))
        if got != ('git', url, rev, input_rev, sub):
            errs.append(f'lake-manifest.json: package {n} is {got!r}; reviewed {("git", url, rev, input_rev, sub)!r}')
    # The tag the lakefile asks for is the one the manifest locked (a lakefile edit without `lake update` is caught too).
    try:
        lf_rev = tomllib.loads((repo / 'lean/lakefile.toml').read_text(encoding='utf-8')).get('require', [{}])[0].get('rev')
    except (OSError, tomllib.TOMLDecodeError, IndexError, AttributeError):
        lf_rev = None
    if 'aeneas' in seen and lf_rev != seen['aeneas'].get('inputRev'):
        errs.append(f'the Aeneas rev in lakefile.toml ({lf_rev!r}) is not the inputRev locked in lake-manifest.json '
                    f'({seen["aeneas"].get("inputRev")!r})')
    return errs


def check_toolchain(repo):
    errs = []
    if (repo / LAKEFILE_LEAN).exists():
        errs.append(f'{LAKEFILE_LEAN} exists: Lake reads it instead of lakefile.toml, so this policy would not apply; '
                    'delete it')
    try:
        tc = (repo / 'lean/lean-toolchain').read_text(encoding='utf-8').strip()
    except OSError as e:
        tc = None
        errs.append(f'lean/lean-toolchain does not load: {e}')
    if tc is not None and tc != TOOLCHAIN:
        errs.append(f'lean/lean-toolchain is {tc!r}, reviewed {TOOLCHAIN!r}')
    try:
        setup = (repo / SETUP_LEAN).read_text(encoding='utf-8')
    except OSError as e:
        setup = ''
        errs.append(f'{SETUP_LEAN} does not load: {e}')
    inits = re.findall(r'elan-init\b[^\n]*', setup)
    if not inits or any('--default-toolchain none' not in l for l in inits):
        errs.append(f'{SETUP_LEAN}: elan-init must run with --default-toolchain none (the toolchain comes from '
                    f'lean/lean-toolchain); found {inits!r}')
    try:
        tools = (repo / SETUP_TOOLS).read_text(encoding='utf-8')
    except OSError as e:
        tools = ''
        errs.append(f'{SETUP_TOOLS} does not load: {e}')
    m = re.search(r'^LEAN_TOOLCHAIN=(\S+)$', tools, re.M)
    if not m or m.group(1) != TOOLCHAIN:
        errs.append(f'{SETUP_TOOLS}: LEAN_TOOLCHAIN is {m.group(1) if m else None!r}, reviewed {TOOLCHAIN!r}')
    me = Path(__file__).resolve()
    for d in ('.github', 'scripts'):
        for p in sorted((repo / d).rglob('*')):
            if not p.is_file() or p.resolve() == me or 'parse-fixtures' in p.parts:
                continue
            try:
                text = p.read_text(encoding='utf-8')
            except (UnicodeDecodeError, OSError):
                continue
            rel = p.relative_to(repo)
            for t in sorted(set(TOOLCHAIN_REF.findall(text)) - {TOOLCHAIN}):
                errs.append(f'{rel} names the toolchain {t}, reviewed {TOOLCHAIN}')
            for o in sorted({x.group(0) for x in ELAN_OVERRIDE.finditer(text)}):
                errs.append(f'{rel} overrides the toolchain elan picks from lean/lean-toolchain ({o!r})')
    return errs


def check(repo):
    return check_lakefile(repo) + check_manifest(repo) + check_toolchain(repo)


def self_test():
    """Each rule on a mutated copy of the checked files; every mutant must fail with its own message, the copy must pass."""
    files = ['lean/lakefile.toml', 'lean/lean-toolchain', 'lean/lake-manifest.json', SETUP_LEAN, SETUP_TOOLS,
             '.github/workflows/lean.yml']

    def sub(rel, old, new, count=1):
        def f(root):
            p = root / rel
            s = p.read_text(encoding='utf-8')
            if s.count(old) < 1:
                raise SystemExit(f'LAKE CONFIG SELF-TEST FAIL: fixture anchor {old!r} not in {rel}')
            p.write_text(s.replace(old, new, count), encoding='utf-8')
        return f

    def write(rel, text):
        def f(root):
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).write_text(text, encoding='utf-8')
        return f

    def manifest(edit):
        def f(root):
            p = root / 'lean/lake-manifest.json'
            m = json.loads(p.read_text(encoding='utf-8'))
            edit(m)
            p.write_text(json.dumps(m), encoding='utf-8')
        return f

    def add_pkg(m):
        m['packages'].append(dict(m['packages'][1], name='zzfork', url='https://example.invalid/zzfork'))

    def set_pkg(name, **kw):
        def e(m):
            for p in m['packages']:
                if p['name'] == name:
                    p.update(kw)
        return e

    lib = '[[lean_lib]]\nname = "Impl"\n'
    cases = [
        ('moreLeanArgs on a library', sub('lean/lakefile.toml', lib, lib + 'moreLeanArgs = ["-Ddebug.skipKernelTC=true"]\n'),
         'key moreLeanArgs is forbidden'),
        ('weakLeanArgs at the top level', sub('lean/lakefile.toml', 'version = ', 'weakLeanArgs = ["-Dx=1"]\nversion = '),
         'key weakLeanArgs is forbidden'),
        ('leanOptions on a library', sub('lean/lakefile.toml', lib, lib + 'leanOptions = { "debug.skipKernelTC" = true }\n'),
         'key leanOptions is forbidden'),
        ('leanOptions as a top-level table', sub('lean/lakefile.toml', '[[require]]', '[leanOptions]\nautoImplicit = true\n\n[[require]]'),
         'key leanOptions is forbidden'),
        ('moreServerOptions', sub('lean/lakefile.toml', 'version = ', 'moreServerOptions = []\nversion = '),
         'key moreServerOptions is forbidden'),
        ('precompileModules', sub('lean/lakefile.toml', lib, lib + 'precompileModules = true\n'),
         'key precompileModules is forbidden'),
        ('an unknown top-level key', sub('lean/lakefile.toml', 'version = ', 'zzKey = 1\nversion = '),
         'top level: unknown key zzKey'),
        ('an unknown key in [[require]]', sub('lean/lakefile.toml', 'subDir = "backends/lean"', 'subDir = "backends/lean"\nscope = "x"'),
         '[[require]] #1 (aeneas): unknown key scope'),
        ('a library with roots', sub('lean/lakefile.toml', lib, lib + 'roots = ["Impl.Funs"]\n'), 'key roots is forbidden'),
        ('an executable rooted in Proofs', sub('lean/lakefile.toml', 'root = "SpecTests.ACVP"', 'root = "Proofs.FastVerify"'),
         'has root \'Proofs.FastVerify\''),
        ('a new library', sub('lean/lakefile.toml', lib, lib + '\n[[lean_lib]]\nname = "ZZExtra"\n'), 'the libraries are'),
        ('a second requirement', sub('lean/lakefile.toml', '# Extracted Rust', '[[require]]\nname = "zz"\ngit = "https://example.invalid/zz"\nrev = "main"\n\n# Extracted Rust'),
         'reviewed exactly one'),
        ('a forked Aeneas URL', sub('lean/lakefile.toml', 'git = "https://github.com/cryspen/aeneas"', 'git = "https://example.invalid/aeneas"'),
         'the requirements are'),
        ('defaultTargets without Proofs', sub('lean/lakefile.toml', '"Spec", "Proofs", "ProofsZ"]', '"Spec", "ProofsZ"]'), 'defaultTargets is'),
        ('defaultTargets without ProofsZ', sub('lean/lakefile.toml', '"Proofs", "ProofsZ"]', '"Proofs"]'), 'defaultTargets is'),
        ('a TOML syntax error', sub('lean/lakefile.toml', 'version = "0.1.0"', 'version = "0.1.0'), 'does not parse'),
        ('lakefile.lean next to lakefile.toml', write('lean/lakefile.lean', 'import Lake\nopen Lake DSL\npackage MlDsaLean\n'),
         'lakefile.lean exists'),
        ('another lean-toolchain', write('lean/lean-toolchain', 'leanprover/lean4:v4.30.0\n'), 'lean/lean-toolchain is'),
        ('setup-lean installing a toolchain', sub(SETUP_LEAN, '--default-toolchain none', '--default-toolchain leanprover/lean4:v4.30.0'),
         'elan-init must run with --default-toolchain none'),
        ('setup-tools.sh on another toolchain', sub(SETUP_TOOLS, f'LEAN_TOOLCHAIN={TOOLCHAIN}', 'LEAN_TOOLCHAIN=leanprover/lean4:v4.30.0'),
         'LEAN_TOOLCHAIN is'),
        ('a workflow overriding the toolchain', sub('.github/workflows/lean.yml', 'jobs:', 'env:\n  ELAN_TOOLCHAIN: leanprover/lean4:v4.30.0\njobs:'),
         "overrides the toolchain elan picks from lean/lean-toolchain ('ELAN_TOOLCHAIN')"),
        ('Lakefile rev not the locked inputRev', sub('lean/lakefile.toml', 'rev = "build-183e4f0"', 'rev = "build-0000000"'),
         'is not the inputRev locked in lake-manifest.json'),
        ('a moved Aeneas commit', manifest(set_pkg('aeneas', rev='0' * 40)), 'package aeneas is'),
        ('a forked Mathlib', manifest(set_pkg('mathlib', url='https://example.invalid/mathlib4.git')), 'package mathlib is'),
        ('a new manifest package', manifest(add_pkg), 'package zzfork (https://example.invalid/zzfork) is not a reviewed package'),
        ('a missing manifest package', manifest(lambda m: m.update(packages=[p for p in m['packages'] if p['name'] != 'Cli'])),
         'reviewed package Cli is missing'),
    ]
    errs = []
    with tempfile.TemporaryDirectory() as d:
        base = Path(d) / 'base'
        for rel in files:
            (base / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO / rel, base / rel)
        got = check(base)
        if got:
            errs.append(f'the unmodified copy fails: {got}')
        for i, (name, mutate, needle) in enumerate(cases):
            root = Path(d) / f'case{i:02d}'
            shutil.copytree(base, root)
            mutate(root)
            got = check(root)
            hit = next((e for e in got if needle in e), None)
            if hit is None:
                errs.append(f'{name}: no failure containing {needle!r} (got {got})')
            else:
                print(f'lake config self-test: {name}: LAKE CONFIG FAIL: {hit}')
    return errs, len(cases)


def main(argv):
    if argv[1:] == ['--self-test']:
        errs, n = self_test()
        for e in errs:
            print(f'LAKE CONFIG SELF-TEST FAIL: {e}')
        if errs:
            return 1
        print(f'LAKE CONFIG SELF-TEST OK: the unmodified files pass; {n} mutants each fail with their own message')
        return 0
    if argv[1:]:
        print(__doc__, file=sys.stderr)
        return 2
    errs = check(REPO)
    for e in errs:
        print(f'LAKE CONFIG FAIL: {e}')
    if errs:
        return 1
    print(f'LAKE CONFIG OK: lakefile.toml keys within the allowlist, no lakefile.lean, toolchain {TOOLCHAIN}, '
          f'{len(PACKAGES)} reviewed manifest packages (Aeneas {PACKAGES["aeneas"][2]} = {PACKAGES["aeneas"][1][:12]})')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
