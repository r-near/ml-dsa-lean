#!/usr/bin/env python3
"""Hashes that bind the shipped Rust (src/) to the committed extraction (lean/Impl).

One definition of each hash, shared by scripts/extract.py (which records them in lean/Impl/extract-report.json) and the
`extract-hash` step of scripts/ci.sh (which checks them on every push and pull request), so the two cannot drift. The
extraction inputs are staged by the same function (stage_crate) in both, so the producer and the consumer hash the same
bytes.

Usage: python3 -I scripts/extract_hash.py check                     compare the repo against lean/Impl/extract-report.json
                                                                    and lean/ImplZ/extract-report.json (the zeroize build)
       python3 -I scripts/extract_hash.py inputs-sha256             print the digest of the extraction inputs of this repo
                                                                    (the default build's)
       python3 -I scripts/extract_hash.py tree-sha256 DIR           print a digest of every file in DIR (paths, contents,
                                                                    execute bits; fails on a symlink); setup-tools.sh uses it

extract_inputs_sha256 is the sha256 of a manifest with one line per file of the staged crate, `sha256  relative/path`,
sorted by path. The staged crate is what Charon sees: every file under src/ (any extension, since include_str! and the
like can read them), Cargo.toml without its [dev-dependencies] section and with the `[package]` version replaced by the
placeholder `0.0.0`, and the generated hax.toml (which carries the extraction roots and the Charon and Aeneas pins). A
symlink or other special file under src/ is an error.

The version is normalized so that a release (release-plz bumps `version` in Cargo.toml) does not move the digest or
force a re-extraction: the version string cannot change the extracted code (src/ cannot read it, since env! is refused
below), and the staged crate Charon sees carries the same placeholder. Only the single `version = "..."` key of the
`[package]` table is replaced; `rust-version`, dependency versions and every other line are digested as they are. A
Cargo.toml without exactly one such line is an error, and so is one where, parsed as TOML, the normalized file differs
from the original in anything but package.version (the same parse check guards the [dev-dependencies] removal). `check`
first runs a self-test of both against manifests they must reject.

`check` checks both extracted builds, lean/Impl (default features, scripts/extract-roots.txt) and lean/ImplZ (feature
`zeroize`, scripts/extract-roots-zeroize.txt; it has no Types.lean, since it shares lean/Impl/Types.lean). For each,
it fails (exit 1) if
  - the digest of the extraction inputs now differs from the one in the report,
  - the report records no impl_sha256, or lean/Impl is not exactly the recorded set of files (recursive; any other file,
    in any subdirectory, is an error) with the recorded contents,
  - there is a symlink or special file anywhere in lean/Impl, or lean, lean/Impl or src is itself a symlink,
  - the roots in the report differ from scripts/extract-roots.txt.
It needs no Lean, Charon or Aeneas. It is a consistency check of committed files (someone who edits both lean/Impl and
the report passes it); the `lean` job of `ci.yml` extracts into an empty directory and compares every file of the result
with lean/Impl, which catches that too.

Unsupported inputs. The verified subset is a plain library crate, so extraction refuses (and `check` fails on) anything
that would change the shipped build without changing the staged crate: a build script (build.rs, or `build =` or
`links =` in Cargo.toml), env!/option_env!/include!/include_str!/include_bytes! in src/, a `.cargo` directory or a
rust-toolchain file at the repository root, and file names with control characters or invalid UTF-8 (they would make
the manifests ambiguous). If the crate ever needs one of these, add the files it reads to the manifest instead.

Threat model. These checks are meant to catch accidental drift between src/ and lean/Impl, and tampering that is hidden
inside generated or cached files (a hand-edited lean/Impl file, a symlinked or extra file, a modified tool directory).
They cannot stop anyone who can change the workflows or scripts in a commit from disabling them: that is what code review
of .github/ and scripts/ is for, not CI.
"""
import hashlib
import json
import os
import re
import shutil
import sys
import tempfile
import tomllib
from pathlib import Path

# Output file name in lean/Impl -> name of the file Aeneas generates (extract.py copies the cleaned template to
# FunsExternal.lean, because no external axiom is referenced). The two FunsExternal files are not byte copies of what Aeneas
# wrote: clean_external removes the unreferenced `axiom` declarations first (see there), so their recorded hashes are those of
# the cleaned text.
IMPL_FILES = {
    'Types.lean': 'Types.lean',
    'Funs.lean': 'Funs.lean',
    'FunsExternal_Template.lean': 'FunsExternal_Template.lean',
    'FunsExternal.lean': 'FunsExternal_Template.lean',
}
REPORT = 'extract-report.json'

# Macros that read inputs from outside the staged crate (the environment or other files).
MACROS = re.compile(r'\b(?:env|option_env|include|include_str|include_bytes)\s*!')

# Pins that go into hax.toml (and so into the digest of the extraction inputs).
AENEAS_PIN, CHARON_PIN = 'build-183e4f0', 'nightly-2026.09.02'
LEAN_PIN, HAX_LEAN_LIB_PIN = 'leanprover/lean4:v4.31.0', 'v0.3.30'


# One `axiom` declaration of Aeneas's external-functions template: an optional doc comment, an optional attribute line,
# and the `axiom` line with its continuation lines, up to the next blank line.
_AXIOM_BLOCK = re.compile(r'(?:/--(?:(?!-/).)*?-/\n)?(?:@\[[^\n]*\]\n)?axiom [^\n]*\n(?:[ \t][^\n]*\n)*', re.S)


# An axiom or opaque declaration at the start of a line, with any modifiers.
_DECL = re.compile(r'(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*(?:axiom|opaque)\b')


def clean_external(text, referenced=()):
    """TEXT, the external-functions template Aeneas generated, without its `axiom` declarations. Aeneas declares one axiom per
    external function it knows a name pattern for, whether or not the extracted code uses it; the policy is that lean/Impl
    declares no axiom, so extraction removes them (and fails first if Funs.lean refers to one: REFERENCED names those).
    Deterministic: the header and `open` lines are untouched, and each axiom block (its doc comment and attribute line
    included) is dropped. Raises ValueError if REFERENCED is non-empty, or if an `axiom` is left over because it does not have
    the shape the pattern expects (never silently keep or half-remove one)."""
    if referenced:
        raise ValueError(f'external axioms referenced from Funs.lean: {sorted(referenced)}')
    out = []
    for chunk in text.split('\n\n'):
        body = chunk if chunk.endswith('\n') else chunk + '\n'
        if _DECL.search(body):
            if not _AXIOM_BLOCK.fullmatch(body):
                raise ValueError(f'an external axiom block has an unexpected shape: {chunk[:200]!r}')
            continue
        out.append(chunk)
    result = '\n\n'.join(out)
    result = result.rstrip('\n') + '\n'
    if _DECL.search(result):
        raise ValueError('an axiom or opaque declaration is left in the external-functions file after cleaning')
    return result


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def bad_name(name):
    """True if NAME has a control character or is not valid UTF-8 (the manifests are line based)."""
    try:
        name.encode('utf-8')
    except UnicodeEncodeError:
        return True
    return any(ord(c) < 32 or ord(c) == 127 for c in name)


def walk_files(root):
    """(files, problems): every regular file under ROOT as {posix relative path: Path}, not following symlinks.
    Symlinks (to files or directories), special files and names with control characters or invalid UTF-8 are reported in
    problems, not followed."""
    root = Path(root)
    files, problems = {}, []
    if root.is_symlink():
        return files, [f'{root} is a symlink']
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        for name in list(dirnames):
            p = Path(dirpath) / name
            if bad_name(name):
                problems.append(f'{p.relative_to(root).as_posix()!a} has a control character or invalid UTF-8 in its name')
                dirnames.remove(name)
            elif p.is_symlink():
                problems.append(f'{p.relative_to(root).as_posix()} is a symlink')
                dirnames.remove(name)
        for name in filenames:
            p = Path(dirpath) / name
            rel = p.relative_to(root).as_posix()
            if bad_name(name):
                problems.append(f'{rel!a} has a control character or invalid UTF-8 in its name')
            elif p.is_symlink():
                problems.append(f'{rel} is a symlink')
            elif not p.is_file():
                problems.append(f'{rel} is not a regular file')
            else:
                files[rel] = p
    return files, problems


def manifest_sha256(files):
    """sha256 of the manifest of FILES ({relative path: Path}): `sha256  path` lines sorted by path."""
    text = ''.join(f'{file_sha256(files[rel])}  {rel}\n' for rel in sorted(files))
    return hashlib.sha256(text.encode()).hexdigest()


def tree_sha256(root):
    """Digest of every file under ROOT: path, execute bit and content. Raises ValueError on a symlink or special file."""
    files, problems = walk_files(root)
    if problems:
        raise ValueError('; '.join(problems))
    text = ''.join(f"{file_sha256(files[rel])} {'x' if os.access(files[rel], os.X_OK) else '-'} {rel}\n"
                   for rel in sorted(files))
    return hashlib.sha256(text.encode()).hexdigest()


def read_roots(path):
    return [l.strip() for l in Path(path).read_text().splitlines() if l.strip() and not l.lstrip().startswith('#')]


# The rustc flags of every extraction: `--cfg miri` makes the crate's own `cfg(miri)` items the ones the extraction sees.
RUSTFLAGS_BASE = '--cfg miri'
# The flags that the second extraction of the feature-independence gate adds (scripts/check-feature-independence.sh): the
# target features of an AVX2 build. The gate extracts the crate with and without them and requires the same Lean.
RUSTFLAGS_AVX2 = '-C target-feature=+avx,+avx2'


CRATE = 'ml_dsa_lean'


def api_roots(src, features=()):
    """The extraction roots that the public functions of `api` must have in the build with FEATURES, as Charon names them.
    Default build: `api` is src/api.rs, and every `pub fn` there is `ml_dsa_lean::api::<fn>`. `zeroize` build: `api` is
    src/api_cleared.rs in front of src/api.rs (compiled as the private module `api_raw`); each function of its
    `cleared_api!` table is the wrapper `ml_dsa_lean::api::<fn>`, and each function it re-exports with `pub use` is the
    function of `api_raw` (`ml_dsa_lean::api_raw::<fn>`: Charon names an item by where it is defined, not by a re-export).
    The two lists together must be exactly the `pub fn`s of src/api.rs (ValueError otherwise). A crate without src/api.rs
    (the positive-control probe of scripts/check-feature-independence.sh) has none."""
    src = Path(src)
    if not (src / 'src/api.rs').exists():
        return []
    pub = re.findall(r'^\s*pub fn (\w+)', (src / 'src/api.rs').read_text(), re.M)
    if not features:
        return [f'{CRATE}::api::{fn}' for fn in pub]
    if tuple(features) != ('zeroize',):
        raise ValueError(f'no api root rule for features {list(features)}')
    text = (src / 'src/api_cleared.rs').read_text()
    m = re.search(r'// BEGIN GENERATED BOUNDS\n(.*?)// END GENERATED BOUNDS', text, re.S)
    if not m:
        raise ValueError('src/api_cleared.rs has no generated bound table')
    wrapped = re.findall(r'^\s*(\w+)\(', m.group(1), re.M)
    reexported = []
    for block in re.findall(r'pub use crate::api_raw::\{([^}]*)\}', text):
        reexported += [n for n in re.findall(r'\w+', block) if n[0].islower()]
    if sorted(wrapped + reexported) != sorted(pub) or len(set(wrapped + reexported)) != len(wrapped + reexported):
        raise ValueError('the wrapped and re-exported functions of src/api_cleared.rs are not exactly the pub fns of src/api.rs')
    return [f'{CRATE}::api::{fn}' for fn in wrapped] + [f'{CRATE}::api_raw::{fn}' for fn in reexported]


def hax_toml(roots, features=(), extra_rustflags=''):
    """The hax.toml of the extraction. FEATURES is the cargo feature list the crate is extracted with (none: the crate has no
    feature that changes what is extracted). EXTRA_RUSTFLAGS is appended to RUSTFLAGS_BASE: empty for the extraction that
    lean/Impl and the proofs are built from, RUSTFLAGS_AVX2 for the second, feature-independence extraction
    (scripts/check-feature-independence.sh, which runs scripts/extract.py with --rustflags). Only the first is digested into
    extract_inputs_sha256 of the report."""
    include = ', '.join(json.dumps(r) for r in roots)
    feats = ', '.join(json.dumps(f) for f in features)
    rustflags = (RUSTFLAGS_BASE + ' ' + extra_rustflags).strip()
    return f'''[tools]
aeneas = "{AENEAS_PIN}"
charon = "{CHARON_PIN}"
[versions]
lean = "{LEAN_PIN}"
hax-lean-lib = "{HAX_LEAN_LIB_PIN}"
[scenario.generic]
backend = "lean"
include = [{include}]
no-default-features = true
features = [{feats}]
charon-args = []
env = {{ RUSTFLAGS = {json.dumps(rustflags)} }}
'''


PACKAGE_TABLE = re.compile(r'(?ms)^\[package\]\n.*?(?=^\[|\Z)')
PACKAGE_VERSION = re.compile(r'(?m)^version[ \t]*=[ \t]*"[^"\n]*"[ \t]*$')
VERSION_PLACEHOLDER = '0.0.0'


def normalize_version(cargo_text):
    """CARGO_TEXT with the `version = "..."` line of the `[package]` table replaced by `version = "0.0.0"`, so a release
    bump does not change the staged Cargo.toml. Only that one key is touched (`rust-version`, dependency versions and
    everything else stay). Raises ValueError unless the file has exactly one [package] table with exactly one such line."""
    tables = PACKAGE_TABLE.findall(cargo_text)
    if len(tables) != 1:
        raise ValueError(f'Cargo.toml has {len(tables)} [package] tables, expected 1')
    table = tables[0]
    if len(PACKAGE_VERSION.findall(table)) != 1:
        raise ValueError('the [package] table of Cargo.toml needs exactly one `version = "..."` line')
    result = cargo_text.replace(table, PACKAGE_VERSION.sub(f'version = "{VERSION_PLACEHOLDER}"', table), 1)
    # The regexes above are line-based; TOML is not (indented headers, single-quoted or multiline strings, ...). Parse
    # both sides and require that the only change is package.version becoming the placeholder, so a layout the regexes
    # misread can never hide another value (say, a dependency requirement) from the digest.
    before, after = parse_toml(cargo_text), parse_toml(result)
    package = before.get('package')
    if not isinstance(package, dict) or not isinstance(package.get('version'), str):
        raise ValueError('Cargo.toml has no string package.version')
    expected = {**before, 'package': {**package, 'version': VERSION_PLACEHOLDER}}
    if after != expected:
        raise ValueError('normalizing the package version of Cargo.toml changed something else; '
                         'use one plain `version = "..."` line in [package]')
    return result


def parse_toml(text):
    try:
        return tomllib.loads(text)
    except tomllib.TOMLDecodeError as e:
        raise ValueError(f'Cargo.toml is not valid TOML: {e}') from None


def strip_dev_dependencies(cargo_text):
    """CARGO_TEXT without its [dev-dependencies] table. Raises ValueError unless, parsed, that is the only change."""
    result = re.sub(r'(?ms)^\[dev-dependencies\]\n.*?(?=^\[|\Z)', '', cargo_text)
    expected = {k: v for k, v in parse_toml(cargo_text).items() if k != 'dev-dependencies'}
    if parse_toml(result) != expected:
        raise ValueError('removing [dev-dependencies] from Cargo.toml changed something else; '
                         'keep it one plain [dev-dependencies] table')
    return result


# Manifests the Cargo.toml normalization must reject (each would let it hide or rewrite a value other than the package
# version) and one it must accept unchanged except for the version. `check` runs these first, so a regression in
# normalize_version or strip_dev_dependencies fails CI.
_REJECT = {
    'indented dependency header after a single-quoted package version':
        "[package]\nname = \"s\"\nversion = '0.1.0'\n [dependencies.z]\nversion = \"1\"\n",
    'version under an indented [package.metadata] table':
        '[package]\nname = "s"\nversion = "0.1.0"\n  [package.metadata.x]\nversion = "9"\n',
    'version = line inside a multiline string':
        '[package]\nname = "s"\ndescription = """\nversion = "1"\n"""\nversion = "0.1.0"\n',
    'indented dependency header inside [dev-dependencies]':
        '[package]\nname = "s"\nversion = "0.1.0"\n[dev-dependencies]\na = "1"\n [dependencies.z]\nversion = "1"\n',
}
_ACCEPT = ('[package]\nname = "s"\nversion = "0.1.0"\nrust-version = "1.86"\n\n[dependencies]\nz = { version = "1" }\n'
           '\n[dev-dependencies]\na = "1"\n',
           '[package]\nname = "s"\nversion = "0.0.0"\nrust-version = "1.86"\n\n[dependencies]\nz = { version = "1" }\n\n')


_EXT_HEADER = '-- header\nimport Aeneas\nopen Impl\n\n'
_EXT_AXIOM = ('/-- [core::iter::range::Step::forward]:\n    Source: \'x.rs\'\n    Visibility: public -/\n'
              '@[trait_default, rust_fun "core::iter::range::Step::forward"]\naxiom core.iter.range.Step.forward.default\n'
              '  {Self : Type} (StepInst : core.iter.range.Step Self) :\n  Self → Std.Usize → RustM Self\n')


def clean_external_selftest():
    """Errors if clean_external keeps an axiom, keeps anything else out, accepts a referenced axiom or an axiom of an
    unexpected shape, or if the production path (impl_texts, which runs discovery and cleaning together) does not fail on a
    reference spelled plainly, `_root_.`-qualified, `Impl.`-qualified or with «»-escaped components, in Funs.lean or in
    Types.lean, and does not pass when nothing references the axioms."""
    import tempfile
    errors = []
    want = _EXT_HEADER.rstrip('\n') + '\n'
    for text in (_EXT_HEADER + _EXT_AXIOM, _EXT_HEADER + _EXT_AXIOM + '\n' + _EXT_AXIOM.replace('forward', 'backward'), _EXT_HEADER):
        try:
            if clean_external(text) != want:
                errors.append('clean_external self-test: wrong output')
        except ValueError as e:
            errors.append(f'clean_external self-test: rejected a template: {e}')
    try:
        clean_external(_EXT_HEADER + _EXT_AXIOM, ['core.iter.range.Step.forward.default'])
        errors.append('clean_external self-test: accepted a referenced axiom')
    except ValueError:
        pass
    for odd in (_EXT_HEADER + 'axiom a : Type\n  -- trailing\nstuff\n', _EXT_HEADER + 'private axiom a : Type\n'):
        try:
            clean_external(odd)
            errors.append(f'clean_external self-test: accepted an unexpected axiom shape {odd!r}')
        except ValueError:
            pass
    name = 'core.iter.range.Step.forward.default'
    uses = {
        'plain': name,
        '_root_-qualified': '_root_.' + name,
        'Impl-qualified': 'Impl.' + name,
        'escaped': 'core.iter.\u00abrange\u00bb.Step.forward.default',
        'escaped and _root_-qualified': '_root_.core.\u00abiter\u00bb.range.\u00abStep\u00bb.forward.default',
        'used after an open (suffix)': 'Step.forward.default',
    }
    def tree(tmp, funs_use=None, types_use=None):
        (tmp / 'Types.lean').write_text('import Aeneas\nnamespace Impl\n' + (f'def T := {types_use}\n' if types_use else '') + 'end Impl\n')
        (tmp / 'Funs.lean').write_text('import Aeneas\nnamespace Impl\n' + (f'def f := {funs_use} x\n' if funs_use else 'def f := 1\n') + 'end Impl\n')
        (tmp / 'FunsExternal_Template.lean').write_text(_EXT_HEADER + _EXT_AXIOM)
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        tree(tmp)
        try:
            if impl_texts(tmp)['FunsExternal.lean'] != want:
                errors.append('impl_texts self-test: wrong cleaned output for an unreferenced axiom')
        except ValueError as e:
            errors.append(f'impl_texts self-test: rejected an unreferenced axiom: {e}')
        # A comment or a string that mentions the name is not a use.
        tree(tmp, funs_use=None)
        (tmp / 'Funs.lean').write_text('namespace Impl\n/-- ' + name + ' -/\n-- ' + name + '\ndef f := "' + name + '"\nend Impl\n')
        try:
            impl_texts(tmp)
        except ValueError as e:
            errors.append(f'impl_texts self-test: a comment or string was taken for a reference: {e}')
        for label, spelling in uses.items():
            for where in ('funs', 'types'):
                tree(tmp, funs_use=spelling if where == 'funs' else None, types_use=spelling if where == 'types' else None)
                try:
                    impl_texts(tmp)
                    errors.append(f'impl_texts self-test: a {label} reference in {where} was not detected')
                except ValueError as e:
                    if name not in str(e):
                        errors.append(f'impl_texts self-test: wrong error for a {label} reference in {where}: {e}')
    # The audited counterexample (valid Lean): the axiom `forward.candidate` is used as the bare `candidate` after
    # `open forward in`. A detector that only looks for dotted suffixes finds nothing and the cleaner removes a live axiom.
    # Discovery and cleaning run together (impl_texts), as in extraction.
    cand_axiom = 'axiom forward.candidate : Nat\n'
    cand_uses = {
        'open forward in': 'open forward in\nnoncomputable def f : Nat := candidate\n',
        'open forward (section)': 'open forward\nnoncomputable def f : Nat := candidate\n',
        'namespace forward': 'namespace forward\nnoncomputable def f : Nat := candidate\nend forward\n',
        'full name': 'noncomputable def f : Nat := forward.candidate\n',
        '_root_-qualified': 'noncomputable def f : Nat := _root_.forward.candidate\n',
        'escaped': 'open \u00abforward\u00bb in\nnoncomputable def f : Nat := \u00abcandidate\u00bb\n',
        'dot notation on the axiom': 'noncomputable def f : Nat := candidate.succ\n',
        'after a string that opens a comment': 'def s := "/-"\nnoncomputable def f : Nat := forward.candidate\ndef t := "-/"\n',
        'after a character literal quote': "def q := '\"'\nnoncomputable def f : Nat := forward.candidate\n",
        'after an unclosed comment': '/- never closed\nnoncomputable def f : Nat := forward.candidate\n',
        'in a raw string gap': 'def s := r#"a"# ++ "b"\nnoncomputable def f : Nat := forward.candidate\n',
    }
    cand_unused = {
        'only in a comment': '/- forward.candidate candidate -/\n-- candidate\ndef f : Nat := 1\n',
        'only in a string': 'def f : String := "open forward in candidate"\n',
        'in a nested comment': '/- a /- b -/ forward.candidate -/\ndef f : Nat := 1\n',
        'only a similarly named token': 'def f : Nat := candidates + forward_candidate + candidate_2\n',
    }
    def cand_tree(tmp, funs):
        (tmp / 'Types.lean').write_text('import Aeneas\nnamespace Impl\nend Impl\n')
        (tmp / 'Funs.lean').write_text('import Aeneas\nnamespace Impl\n' + funs + 'end Impl\n')
        (tmp / 'FunsExternal_Template.lean').write_text(_EXT_HEADER + cand_axiom)
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for label, funs in cand_uses.items():
            cand_tree(tmp, funs)
            try:
                impl_texts(tmp)
                errors.append(f'impl_texts self-test: the axiom used by `{label}` was removed')
            except ValueError as e:
                if 'forward.candidate' not in str(e):
                    errors.append(f'impl_texts self-test: wrong error for the use `{label}`: {e}')
        for label, funs in cand_unused.items():
            cand_tree(tmp, funs)
            try:
                if impl_texts(tmp)['FunsExternal.lean'] != want:
                    errors.append(f'impl_texts self-test: wrong cleaned output for `{label}`')
            except ValueError as e:
                errors.append(f'impl_texts self-test: `{label}` is not a use but was reported: {e}')
    return errors


def normalizer_selftest():
    """Errors (a list of strings) if the Cargo.toml normalization accepts a manifest it must reject or mangles one, or if
    clean_external misbehaves."""
    errors = clean_external_selftest()
    for name, text in _REJECT.items():
        try:
            normalize_version(strip_dev_dependencies(text))
            errors.append(f'Cargo.toml normalization self-test: accepted {name}')
        except ValueError:
            pass
    try:
        if normalize_version(strip_dev_dependencies(_ACCEPT[0])) != _ACCEPT[1]:
            errors.append('Cargo.toml normalization self-test: wrong output for a plain manifest')
    except ValueError as e:
        errors.append(f'Cargo.toml normalization self-test: rejected a plain manifest: {e}')
    return errors


def stage_crate(repo, roots, dest, features=(), extra_rustflags=''):
    """Write the extraction inputs of the crate at REPO into the new directory DEST: src/ (regular files only),
    Cargo.toml without [dev-dependencies] (a test-only oracle) and with the package version normalized to 0.0.0, and
    hax.toml. Returns the digest of what was written.
    Raises ValueError if src/ contains a symlink or special file or is missing."""
    repo, dest = Path(repo), Path(dest)
    src_files, problems = walk_files(repo / 'src')
    if problems:
        raise ValueError('src/: ' + '; '.join(problems))
    if not src_files:
        raise ValueError('src/ has no files')
    cargo_text = (repo / 'Cargo.toml').read_text()
    if (repo / 'build.rs').exists() or re.search(r'(?m)^\s*(build|links)\s*=', cargo_text):
        raise ValueError('a build script (build.rs, `build =` or `links =` in Cargo.toml) is not supported: '
                         'it changes the shipped build but is not extracted')
    for rel, p in src_files.items():
        m = MACROS.search(p.read_bytes().decode('utf-8', 'replace')) if rel.endswith('.rs') else None
        if m:
            raise ValueError(f'src/{rel} uses {m.group(0)}, which reads inputs from outside the staged crate')
    for rel, p in src_files.items():
        (dest / 'src' / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, dest / 'src' / rel)
    if (repo / 'Cargo.toml').is_symlink():
        raise ValueError('Cargo.toml is a symlink')
    cargo = cargo_text
    cargo = strip_dev_dependencies(cargo)
    cargo = normalize_version(cargo)
    (dest / 'Cargo.toml').write_text(cargo)
    (dest / 'hax.toml').write_text(hax_toml(roots, features, extra_rustflags))
    return inputs_sha256(dest)


def inputs_sha256(crate_dir):
    """Digest of the staged crate in CRATE_DIR (src/**, Cargo.toml, hax.toml only)."""
    files, problems = walk_files(crate_dir)
    if problems:
        raise ValueError('; '.join(problems))
    return manifest_sha256({r: p for r, p in files.items() if r.startswith('src/') or r in ('Cargo.toml', 'hax.toml')})


def output_dir_problems(out):
    """Reasons not to extract into OUT: it is a symlink, or it holds a symlink, a special file or any file that is not
    one of the files extraction writes (a stale file would survive and the result would not be the extraction)."""
    out = Path(out)
    if out.is_symlink():
        return [f'{out} is a symlink']
    if not out.exists():
        return []
    files, problems = walk_files(out)
    return problems + [f'{rel} is not a file extraction writes' for rel in sorted(set(files) - set(IMPL_FILES) - {REPORT})]


_AXIOM_NAME = re.compile(r'(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*axiom[ \t]+(\S+)')
_IDENT = re.compile(r"[A-Za-z_\u00C0-\uFFFF][\w.'\u00C0-\uFFFF]*")


def axiom_names(template_text):
    """The names of the `axiom` declarations in the external-functions template text."""
    return [m.group(1).replace('\u00ab', '').replace('\u00bb', '') for m in _AXIOM_NAME.finditer(template_text)]


def _strip_lean(text):
    """TEXT, Lean source, with comments, string literals and character literals replaced by spaces. A real scan from left to
    right, so a `/-` inside a string does not start a comment, a `"` inside a comment does not start a string, block comments
    nest, and a character literal such as '"' does not open a string. Handles raw strings (`r"..."`, `r#"..."#`). An unclosed
    comment or string is kept as code (the conservative direction)."""
    out, i, n = [], 0, len(text)
    def ident_char(c):
        return c.isalnum() or c in "_'.\u00ab\u00bb" or ord(c) > 0x7f
    while i < n:
        c = text[i]
        if text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        elif text.startswith('/-', i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith('/-', j): depth += 1; j += 2
                elif text.startswith('-/', j): depth -= 1; j += 2
                else: j += 1
            if depth:  # unclosed: not valid Lean; keep it as code (the conservative direction) instead of hiding the rest
                out.append(c); i += 1
            else:
                out.append(re.sub(r'[^\n]', ' ', text[i:j])); i = j
        elif c == 'r' and (i == 0 or not ident_char(text[i - 1])) and re.match(r'r#*"', text[i:i + 70]):
            m = re.match(r'r(#*)"', text[i:])
            end = '"' + m.group(1)
            j = text.find(end, i + len(m.group(0)))
            if j < 0:
                out.append(c); i += 1
            else:
                j += len(end)
                out.append(re.sub(r'[^\n]', ' ', text[i:j])); i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            if j >= n:  # unclosed string: keep as code
                out.append(c); i += 1
            else:
                j += 1
                out.append(re.sub(r'[^\n]', ' ', text[i:j])); i = j
        elif c == "'" and (i == 0 or not ident_char(text[i - 1])):
            m = re.match(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'])'", text[i:])
            if m:
                out.append(' ' * len(m.group(0))); i += len(m.group(0))
            else:
                out.append(c); i += 1
        else:
            out.append(c); i += 1
    return ''.join(out)


def _reference_tokens(text):
    """The identifier tokens of Lean TEXT as a set: comments, string and character literals are blanked (_strip_lean), the
    `\u00ab` `\u00bb` escapes are removed (so \u00abx\u00bb is the token x), and a trailing dot is dropped. Prefixes are kept; referenced_axioms
    compares by component."""
    text = _strip_lean(text).replace('\u00ab', '').replace('\u00bb', '')
    return {m.group(0).rstrip('.') for m in _IDENT.finditer(text)}


def referenced_axioms(gen_dir):
    """The axioms declared in the external-functions template of GEN_DIR that any generated file might refer to, sorted.
    Conservative on purpose: an axiom counts as referenced if the LAST COMPONENT of its name appears as a component of any
    identifier token outside the axiom declarations (so any suffix of the name, the bare last component, the full name, a
    `_root_.`- or `Impl.`-qualified or \u00ab\u00bb-escaped spelling, and a name reached through `open`, `namespace`, `export` or
    dot notation all count). The corpus is every file Aeneas generated: Types.lean, Funs.lean and the template with its axiom
    declarations removed (they go together, so a reference between them does not matter). It over-reports (an unrelated
    identifier with the same last component keeps the axiom, and extraction then stops with the list), and never under-reports
    for the spellings above; when in doubt it keeps the declaration, which fails the extraction loudly.

    This detector is defense in depth, not the safety argument. An axiom that is referenced but removed makes Funs.lean fail
    to elaborate (unknown identifier), so the Lean build catches a miss here too; the point of failing early is a precise
    message and a policy that lean/Impl never carries an axiom a function depends on."""
    gen_dir = Path(gen_dir)
    template = gen_dir / 'FunsExternal_Template.lean'
    if not template.exists():
        return []
    ttext = template.read_text(encoding='utf-8')
    names = axiom_names(ttext)
    rest = _AXIOM_BLOCK.sub('', ttext)
    corpus = [rest]
    for name in ('Types.lean', 'Funs.lean'):
        if (gen_dir / name).exists():
            corpus.append((gen_dir / name).read_text(encoding='utf-8'))
    comps = set()
    for c in corpus:
        for tok in _reference_tokens(c):
            comps.update(tok.split('.'))
    return sorted(n for n in names if n.split('.')[-1] in comps or n in comps)


def impl_texts(gen_dir):
    """What extraction writes to lean/Impl, keyed by the name in lean/Impl: the files Aeneas generated in GEN_DIR, with the
    external-functions template cleaned by clean_external (missing files are left out). Discovers the referenced axioms
    itself (referenced_axioms) and passes them to clean_external, so cleaning cannot be asked to ignore a reference.
    Raises ValueError as clean_external."""
    gen_dir = Path(gen_dir)
    referenced = referenced_axioms(gen_dir)
    texts = {}
    for out, gen in IMPL_FILES.items():
        if (gen_dir / gen).exists():
            text = (gen_dir / gen).read_text(encoding='utf-8')
            texts[out] = clean_external(text, referenced) if gen == 'FunsExternal_Template.lean' else text
    return texts


# The zeroize build (lean/ImplZ) has no type definitions of its own: its types are those of the default build. Aeneas
# generates the same Types.lean for both builds, except for the namespace and for the module of the six key types, which the
# zeroize build defines in `api_raw` (src/api.rs is compiled under that name there, and src/api_cleared.rs re-exports them as
# `api`). shared_types checks exactly that; shared_types_funs then points every reference to a type in the zeroize build's
# Funs.lean at the default build's type (`Impl.<name>`, `api_raw.` read as `api.`), so that both builds' functions have the
# same types and a theorem `ImplZ.f = Impl.f` can be stated. Funs.lean imports Impl.Types instead of ImplZ.Types.
_STRUCTURE = re.compile(r'(?m)^structure ([\w.]+)')


def _types_normal(text, ns):
    lines = [l for l in text.splitlines() if 'Source:' not in l]
    out = '\n'.join(lines)
    if ns != 'Impl':
        out = out.replace(ns, 'Impl').replace('api_raw', 'api')
    return out


def shared_types(gen_types, impl_types, ns):
    """{type name in the generated Types.lean of namespace NS: the default build's fully qualified name}. Raises ValueError
    unless GEN_TYPES is IMPL_TYPES (lean/Impl/Types.lean) up to `Source:` lines, the namespace and `api_raw` for `api`."""
    if _types_normal(gen_types, ns) != _types_normal(impl_types, 'Impl'):
        import difflib
        d = '\n'.join(list(difflib.unified_diff(_types_normal(impl_types, 'Impl').splitlines(),
                                                _types_normal(gen_types, ns).splitlines(), lineterm='', n=1))[:40])
        raise ValueError(f'the types of the {ns} extraction differ from lean/Impl/Types.lean (beyond the namespace and '
                         f'api_raw for api):\n{d}')
    return {n: 'Impl.' + n.replace('api_raw.', 'api.') for n in _STRUCTURE.findall(gen_types)}


def shared_types_funs(text, type_map, ns):
    """TEXT (a Funs.lean or FunsExternal file of namespace NS) importing Impl.Types and naming every type of TYPE_MAP by its
    default-build name. Only whole identifier tokens are replaced (`keccak.Shake.absorb`, a function, is not the type
    `keccak.Shake`). Raises ValueError if the import is missing or a type name is left over."""
    imp = f'import {ns}.Types\n'
    if text.count(imp) != 1:
        raise ValueError(f'expected one `{imp.strip()}` line')
    text = text.replace(imp, 'import Impl.Types\n')
    for name in sorted(type_map, key=len, reverse=True):
        pat = re.compile(r"(?<![\w.'\u00ab\u00bb])" + re.escape(name) + r"(?![\w'\u00ab\u00bb]|\.[\w\u00ab])")
        text = pat.sub(type_map[name], text)
    left = _reference_tokens(text) & set(type_map)
    if left:
        raise ValueError(f'type names left after the rewrite: {sorted(left)}')
    # The external-functions files end with `open <ns>`, for the types of their (removed) declarations; the types are in
    # Impl now and the namespace NS does not exist yet when they are elaborated.
    return re.sub(rf'(?m)^open {re.escape(ns)}$', 'open Impl', text)


def generated_sha256s(gen_dir):
    """Hashes of the files extraction writes (impl_texts), keyed by their name in lean/Impl."""
    return {out: hashlib.sha256(text.encode('utf-8')).hexdigest() for out, text in impl_texts(gen_dir).items()}


# The two extracted builds: lean/<namespace> holds the extraction of the crate with these features and roots.
BUILDS = {'Impl': ((), 'scripts/extract-roots.txt'), 'ImplZ': (('zeroize',), 'scripts/extract-roots-zeroize.txt')}


def repo_inputs_sha256(repo, ns='Impl'):
    repo = Path(repo)
    features, roots = BUILDS[ns]
    with tempfile.TemporaryDirectory() as tmp:
        return stage_crate(repo, read_roots(repo / roots), Path(tmp) / 'crate', features)


def check(repo):
    """The problems of both builds (lean/Impl, then lean/ImplZ), as lines."""
    repo = Path(repo)
    for d in ('lean', 'src'):
        if (repo / d).is_symlink():
            return [f'{d} is a symlink']
    selftest = normalizer_selftest()
    if selftest:
        return selftest
    errors = []
    # Cargo builds the crate from the repository root, so only a root-level config or toolchain file applies (the
    # subprojects checkct/, tools/ and fuzz/ have their own).
    for name, why in (('.cargo', 'a .cargo directory'), ('rust-toolchain', 'a toolchain override'),
                      ('rust-toolchain.toml', 'a toolchain override')):
        if (repo / name).exists() or (repo / name).is_symlink():
            errors.append(f'{name}: {why} changes the shipped build but is not part of the extraction inputs')
    for ns in BUILDS:
        errors += check_build(repo, ns)
    return errors


def check_build(repo, ns):
    features, roots_file = BUILDS[ns]
    rel = f'lean/{ns}'
    extract_cmd = 'scripts/extract.py' + (f' --features {",".join(features)}' if features else '')
    redo = f'run {extract_cmd} and commit {rel}'
    if (repo / rel).is_symlink():
        return [f'{rel} is a symlink']
    report_path = repo / rel / REPORT
    if not report_path.is_file():
        return [f'{report_path} not found']
    errors = []
    report = json.loads(report_path.read_text())
    if report.get('namespace') != ns or report.get('features') != list(features):
        errors.append(f'{rel}/{REPORT} records namespace {report.get("namespace")!r} and features '
                      f'{report.get("features")!r}, not {ns!r} and {list(features)!r}')
    recorded = report.get('extract_inputs_sha256')
    try:
        actual = repo_inputs_sha256(repo, ns)
    except ValueError as e:
        actual = None
        errors.append(f'extraction inputs ({rel}): {e}')
    if actual is not None and recorded != actual:
        errors.append(f'the extraction inputs (src/, Cargo.toml, roots, tool pins) of {rel} changed since the last '
                      f'extraction: {redo}\n'
                      f'  digest now:                                 {actual}\n'
                      f'  extract_inputs_sha256 in extract-report.json: {recorded}')
    impl = report.get('impl_sha256')
    present, problems = walk_files(repo / rel)
    present.pop(REPORT, None)
    errors += [f'{rel}/{p}' for p in problems]
    if not isinstance(impl, dict) or not impl:
        errors.append(f'{rel}/{REPORT} records no impl_sha256: {redo}')
    else:
        for name in sorted(set(present) - set(impl)):
            errors.append(f'{rel}/{name} is not in the extraction report (hand-added file?)')
        for name in sorted(set(impl) - set(present)):
            errors.append(f'{rel}/{name} is in the extraction report but missing')
        for name in sorted(set(present) & set(impl)):
            if file_sha256(present[name]) != impl[name]:
                errors.append(f'{rel}/{name} differs from the extraction that was recorded (hand edit?): {redo}')
    if ns != 'Impl':
        # The zeroize build shares the default build's types (shared_types): no Types.lean of its own, and its report says so.
        if 'Types.lean' in present or (isinstance(impl, dict) and 'Types.lean' in impl):
            errors.append(f'{rel}/Types.lean exists: the {ns} build uses the types of lean/Impl/Types.lean')
        if report.get('types_shared_with') != 'lean/Impl/Types.lean':
            errors.append(f'{rel}/{REPORT} does not record that its types are those of lean/Impl/Types.lean: {redo}')
    for name in ('FunsExternal.lean', 'FunsExternal_Template.lean'):
        if name in present:
            text = present[name].read_text(encoding='utf-8')
            try:
                if clean_external(text) != text:
                    errors.append(f'{rel}/{name} still declares axioms: {redo}')
            except ValueError as e:
                errors.append(f'{rel}/{name}: {e}')
    if report.get('rustflags') != RUSTFLAGS_BASE:
        errors.append(f'{rel}/{REPORT} records rustflags {report.get("rustflags")!r}, not {RUSTFLAGS_BASE!r}: {rel} must be '
                      f'the extraction with no extra flags ({extract_cmd} without --rustflags)')
    if report.get('roots') != read_roots(repo / roots_file):
        errors.append(f'{roots_file} differs from the roots in {rel}/{REPORT}: {redo}')
    return errors


def main(argv):
    repo = Path(__file__).resolve().parent.parent
    if len(argv) == 2 and argv[1] == 'inputs-sha256':
        try:
            print(repo_inputs_sha256(repo))
        except ValueError as e:
            print(f'EXTRACT HASH FAIL: extraction inputs: {e}', file=sys.stderr)
            return 1
        return 0
    if len(argv) == 3 and argv[1] == 'tree-sha256':
        try:
            print(tree_sha256(argv[2]))
        except (ValueError, OSError) as e:
            print(f'tree-sha256: {e}', file=sys.stderr)
            return 1
        return 0
    if len(argv) == 2 and argv[1] == 'check':
        errors = check(repo)
        if errors:
            for e in errors:
                print(f'EXTRACT HASH FAIL: {e}', file=sys.stderr)
            return 1
        for ns in BUILDS:
            report = json.loads((repo / 'lean' / ns / REPORT).read_text())
            print(f'extract hash OK: lean/{ns} (features {report["features"]}): extraction inputs sha256 '
                  f'{report["extract_inputs_sha256"]}; {len(report["impl_sha256"])} lean/{ns} files match the report')
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
