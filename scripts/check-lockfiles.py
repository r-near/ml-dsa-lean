#!/usr/bin/env python3
"""The separate workspaces (bench/, checkct/, crosscheck/, crosscheck/fuzz/, fuzz/) depend on this crate by path, and their
committed Cargo.lock files record its version. A release bumps the version in the root Cargo.toml only, so every one of
those lockfiles goes stale: `cargo ... --locked` then fails there and a plain build rewrites a tracked file. This check fails
unless every such lockfile records the root package version; `--fix` rewrites the stale entries (the same edit as
`cargo update -p ml-dsa-lean` in each workspace, without a network or a Rust toolchain).

A release pull request made by release-plz fails this check until the stale lockfiles are refreshed: run `--fix` and push the
result to the release branch (that push is also what starts CI on a pull request opened with the workflow's token).

Usage: python3 -I scripts/check-lockfiles.py [--fix | --self-test]
"""
import re
import sys
import tempfile
import tomllib
from pathlib import Path

NAME = 'ml-dsa-lean'
ENTRY = re.compile(r'(\[\[package\]\]\nname = "' + re.escape(NAME) + r'"\nversion = ")([^"]+)(")')


def lockfiles(repo):
    return sorted(p for p in repo.rglob('Cargo.lock')
                  if p.parent != repo and 'target' not in p.relative_to(repo).parts and '.lake' not in p.parts)


def check(repo, fix=False, quiet=False):
    """List of error strings (after the fix, with FIX). A workspace that does not depend on the crate (checkct/ compiles the
    sources directly) is skipped; finding no lockfile that records the crate at all is an error."""
    want = tomllib.loads((repo / 'Cargo.toml').read_text(encoding='utf-8'))['package']['version']
    files = lockfiles(repo)
    if not files:
        return [f'no Cargo.lock in any separate workspace records {NAME}: the check would pass vacuously']
    errs, seen = [], 0
    for p in files:
        text = p.read_text(encoding='utf-8')
        found = ENTRY.findall(text)
        if not found:
            continue
        seen += 1
        if len(found) != 1:
            errs.append(f'{p.relative_to(repo)}: {len(found)} entries for {NAME}, expected 1')
        elif found[0][1] != want:
            if fix:
                p.write_text(ENTRY.sub(lambda m: m.group(1) + want + m.group(3), text), encoding='utf-8')
                if not quiet:
                    print(f'fixed {p.relative_to(repo)}: {found[0][1]} -> {want}')
            else:
                errs.append(f'{p.relative_to(repo)} records {NAME} {found[0][1]}, Cargo.toml has {want} '
                            f'(run python3 -I scripts/check-lockfiles.py --fix)')
    if not seen:
        errs.append(f'no separate-workspace Cargo.lock records {NAME}: the check would pass vacuously')
    return errs


def self_test():
    errs = []
    lock = '[[package]]\nname = "ml-dsa-lean"\nversion = "{v}"\n\n[[package]]\nname = "zeroize"\nversion = "1.9.1"\n'
    with tempfile.TemporaryDirectory() as d:
        repo = Path(d)
        (repo / 'Cargo.toml').write_text('[package]\nname = "ml-dsa-lean"\nversion = "1.2.3"\n')
        if not check(repo):
            errs.append('self-test: no lockfiles passed')
        (repo / 'fuzz').mkdir()
        (repo / 'fuzz' / 'Cargo.lock').write_text(lock.format(v='1.2.3'))
        (repo / 'bench').mkdir()
        (repo / 'bench' / 'Cargo.lock').write_text(lock.format(v='1.2.2'))
        if not any('bench' in e for e in check(repo)):
            errs.append('self-test: a stale lockfile passed')
        check(repo, fix=True, quiet=True)
        if check(repo) or '1.9.1' not in (repo / 'bench' / 'Cargo.lock').read_text():
            errs.append('self-test: --fix did not fix only the crate entry')
        (repo / 'checkct').mkdir()
        (repo / 'checkct' / 'Cargo.lock').write_text('[[package]]\nname = "other"\nversion = "1.2.3"\n')
        if check(repo):
            errs.append('self-test: a workspace that does not use the crate failed')
        for p in ('fuzz', 'bench'):
            (repo / p / 'Cargo.lock').unlink()
        if not any('vacuously' in e for e in check(repo)):
            errs.append('self-test: no lockfile recording the crate passed')
    return errs


def main(argv):
    args = argv[1:]
    if args not in ([], ['--fix'], ['--self-test']):
        print(__doc__, file=sys.stderr)
        return 2
    errs = self_test()
    if args == ['--self-test'] or errs:
        for e in errs:
            print(f'LOCKFILES FAIL (self-test): {e}', file=sys.stderr)
        if not errs:
            print('check-lockfiles self-test OK')
        return 1 if errs else 0
    repo = Path(__file__).resolve().parent.parent
    errs = check(repo, fix=args == ['--fix'])
    for e in errs:
        print(f'LOCKFILES FAIL: {e}', file=sys.stderr)
    if not errs:
        print('lockfiles OK: every separate-workspace lockfile that uses the crate records the root version')
    return 1 if errs else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
