#!/usr/bin/env python3
"""Decides whether a pull request's CI run needs the slow gate self-tests: the statement-pin and no-decls self-tests inside
scripts/lean-check.sh (about 55 s of the `lean` job) and the cfg-expanded attack self-test (repository check
`cfg-expanded-selftest`, about 140 s).

The gates themselves always run. Their self-tests show that the gate code still catches the audit's attacks; that can change
only when the gate code, its fixtures or what the fixtures are built from changes. So in a pull request run they run only when
the pull request changes a path of their GROUP below; on a push to main (and in the weekly .github/workflows/lean.yml, and in
every local run of scripts/ci.sh or scripts/lean-check.sh) they always run.

    python3 -I scripts/selftest_scope.py --event EVENT GROUP     prints `run=true` or `run=false` (for $GITHUB_OUTPUT)
    python3 -I scripts/selftest_scope.py --self-test

How the change set is found: on `pull_request` the checkout is GitHub's merge commit of the pull request into its base, and
`actions/checkout` with `fetch-depth: 2` fetches its two parents too; `git diff --name-only HEAD^1 HEAD` is then exactly what the
pull request changes relative to the base. Any doubt answers `run=true`: an event other than `pull_request`, a HEAD that is not a
two-parent merge commit, a git error, or an empty change set. Paths matched: a pattern ending in `/` matches everything under it,
any other pattern matches that exact path.

The groups are deliberately broad (all of scripts/ and .github/; for cfg-expanded also src/ and the manifests, because its attack
trees are the repository's own src/ with exact-text edits that must still apply). They leave out the Lean sources: the part of
the no-decls self-test that reads the real tree is the same parse scan the gate itself runs on every pull request.
"""
import subprocess
import sys

GROUPS = {
    'lean-selftests': [
        'scripts/', '.github/',
        'lean/lean-toolchain', 'lean/lakefile.toml', 'lean/lakefile.lean', 'lean/lake-manifest.json',
    ],
    'cfg-expanded-selftest': [
        'scripts/', '.github/',
        'src/', 'Cargo.toml', 'Cargo.lock', 'rust-toolchain', 'rust-toolchain.toml', '.cargo/',
    ],
}


def matches(path, patterns):
    return any(path.startswith(p) if p.endswith('/') else path == p for p in patterns)


def decide(event, group, changed):
    """(run, reason). CHANGED is the list of changed paths, or None when it could not be determined."""
    if event != 'pull_request':
        return True, f'event {event!r} is not a pull request: the self-tests always run'
    if changed is None:
        return True, 'could not determine what the pull request changes: running the self-tests'
    if not changed:
        return True, 'the pull request changes no file relative to its base (unexpected): running the self-tests'
    hits = [p for p in changed if matches(p, GROUPS[group])]
    if hits:
        return True, f'the pull request changes {len(hits)} path(s) the {group} depend on, for example {hits[0]}'
    return False, (f'the pull request changes {len(changed)} path(s), none under {", ".join(GROUPS[group])}: the {group} '
                   'are not run (the gates themselves run)')


def git(*args):
    r = subprocess.run(['git', *args], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def changed_paths():
    parents = git('rev-list', '--parents', '-n', '1', 'HEAD')
    if parents is None or len(parents.split()) != 3:
        return None
    out = git('diff', '--name-only', '--no-renames', 'HEAD^1', 'HEAD')
    return None if out is None else [l for l in out.splitlines() if l]


def self_test():
    cases = [
        ('push always runs', 'push', 'lean-selftests', ['README.md'], True),
        ('schedule always runs', 'schedule', 'cfg-expanded-selftest', ['README.md'], True),
        ('unknown change set runs', 'pull_request', 'lean-selftests', None, True),
        ('empty change set runs', 'pull_request', 'lean-selftests', [], True),
        ('docs-only PR skips Lean self-tests', 'pull_request', 'lean-selftests', ['docs/assurance.md', 'README.md'], False),
        ('proof-only PR skips Lean self-tests', 'pull_request', 'lean-selftests', ['lean/Proofs/NTT.lean'], False),
        ('gate script change runs', 'pull_request', 'lean-selftests', ['docs/x.md', 'scripts/lean/ParseScan.lean'], True),
        ('toolchain bump runs', 'pull_request', 'lean-selftests', ['lean/lean-toolchain'], True),
        ('manifest change runs', 'pull_request', 'lean-selftests', ['lean/lake-manifest.json'], True),
        ('workflow change runs', 'pull_request', 'lean-selftests', ['.github/workflows/ci.yml'], True),
        ('src change runs cfg', 'pull_request', 'cfg-expanded-selftest', ['src/field.rs'], True),
        ('Cargo.lock change runs cfg', 'pull_request', 'cfg-expanded-selftest', ['Cargo.lock'], True),
        ('cfg fixture change runs cfg', 'pull_request', 'cfg-expanded-selftest', ['scripts/cfg-expanded/fixtures.py'], True),
        ('proof-only PR skips cfg', 'pull_request', 'cfg-expanded-selftest', ['lean/Proofs/NTT.lean', 'docs/a.md'], False),
        ('src change does not run Lean self-tests', 'pull_request', 'lean-selftests', ['src/field.rs'], False),
        ('a prefix is not a directory match', 'pull_request', 'cfg-expanded-selftest', ['srcx/a.rs', 'Cargo.toml.bak'], False),
    ]
    bad = 0
    for name, event, group, changed, want in cases:
        got, _ = decide(event, group, changed)
        ok = got == want
        bad += not ok
        print(f'{"ok" if ok else "SELF-TEST FAIL"}: {name}')
    return bad == 0


def main(argv):
    if argv[1:] == ['--self-test']:
        ok = self_test()
        print('SELFTEST SCOPE SELF-TEST ' + ('OK' if ok else 'FAIL'))
        return 0 if ok else 1
    if len(argv) != 4 or argv[1] != '--event' or argv[3] not in GROUPS:
        print(f'usage: {argv[0]} --event EVENT {{{",".join(GROUPS)}}} | --self-test', file=sys.stderr)
        return 2
    event, group = argv[2], argv[3]
    run, reason = decide(event, group, changed_paths() if event == 'pull_request' else [])
    print(f'selftest scope ({group}): {reason}', file=sys.stderr)
    print(f'run={"true" if run else "false"}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
