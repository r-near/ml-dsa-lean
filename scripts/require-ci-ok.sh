#!/usr/bin/env bash
# Release guard: the first step of the `release` job in .github/workflows/release-plz.yml. Nothing may be published unless
# the required check `ci-ok` (which needs the `lean` proof job) passed on exactly the commit that is released.
#
# Usage: scripts/require-ci-ok.sh OWNER/REPO SHA     (needs `gh` with GH_TOKEN, and python3)
#        scripts/require-ci-ok.sh --self-test       (no network: `gh` is replaced by a stub on PATH)
#
# 1. Is SHA a release? With `release_always = false` (release-plz.toml), `release-plz release` publishes only when SHA is
#    associated with a pull request whose branch starts with `release-plz-` (release-plz's `should_release`: the GitHub
#    "pull requests associated with a commit" API, the first match by branch prefix). The guard asks the same API. If no
#    such pull request exists it prints RELEASE GUARD SKIP and writes `release=false` to $GITHUB_OUTPUT; the workflow then
#    skips every later step, release-plz included, so a disagreement between this guard and release-plz can only end in
#    nothing being published. An API error here is a FAIL, never a skip.
# 2. Which commit does release-plz publish? If the release pull request's last commit L (release-plz reads the first page
#    of the pull request's commits, 30 by default) is not SHA but an ancestor of it (a merge-commit merge), release-plz
#    checks L out and publishes L, not SHA. CI on SHA says nothing about L unless both have the same tree. So the guard
#    fails if ANY commit of a release pull request is an ancestor of SHA with a tree other than SHA's (a superset of what
#    release-plz can pick, so a change in how release-plz picks cannot get past it), and writes the commit release-plz
#    will publish to $GITHUB_OUTPUT as `commit` (for the post-publish check). Squash merges never trip this.
# 3. Wait for CI. The release job starts on the same push as ci.yml, and `ci-ok` waits for `lean` (30-45 min, at most
#    170), so the guard polls the check-runs API every GUARD_INTERVAL_SECS (default 60) for at most GUARD_TIMEOUT_SECS
#    (default 10800, 3 h; keep it under the job's timeout-minutes). It counts only check runs named `ci-ok` on SHA from the GitHub Actions app (id 15368, the integration
#    the ruleset on main requires) whose check suite is a `push` run of .github/workflows/ci.yml on main for SHA (another
#    workflow with a job named ci-ok, or a pull_request run, which tests a merge ref, does not count). The latest such run
#    decides: completed with conclusion success is RELEASE GUARD OK (`release=true`); any other conclusion fails at once;
#    queued or in progress, no run yet, or an API error while polling means "not yet". The deadline is a FAIL.
#    Recovery: re-run the failed release job once CI has passed on SHA; it passes on the first poll.
# Final line: `RELEASE GUARD OK: ...`, `RELEASE GUARD SKIP: ...` (exit 0, release=false) or `RELEASE GUARD FAIL: ...`
# (exit 1; exit 2 for bad arguments). `release=true` is written only together with the OK line.
set -euo pipefail
GUARD_SCRIPT="$0" exec python3 -I - "$@" <<'PY'
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path

BRANCH_PREFIX = 'release-plz-'          # release-plz's DEFAULT_BRANCH_PREFIX; release-plz.toml does not change it
RELEASE_PLZ_PAGE = 30                    # release-plz reads the first page of a pull request's commits (GitHub default)
ACTIONS_APP_ID, ACTIONS_APP_SLUG = 15368, 'github-actions'
CI_WORKFLOW, CI_EVENT, CI_BRANCH = '.github/workflows/ci.yml', 'push', 'main'
PAGE = 100


class GhError(Exception):
    pass


class Refused(Exception):
    """SHA is a release, but not one this guard lets through (whatever CI says)."""


def gh(endpoint):
    try:
        out = subprocess.run(['gh', 'api', endpoint], capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise GhError(f'gh api {endpoint}: {e}') from None
    if out.returncode != 0:
        raise GhError(f'gh api {endpoint}: exit {out.returncode}: {out.stderr.strip()[-300:]}')
    try:
        return json.loads(out.stdout)
    except ValueError as e:
        raise GhError(f'gh api {endpoint}: not JSON: {e}') from None


def set_output(**kv):
    path = os.environ.get('GITHUB_OUTPUT')
    if path:
        with open(path, 'a') as f:
            for k, v in kv.items():
                f.write(f'{k}={v}\n')


def fail(msg):
    print(f'RELEASE GUARD FAIL: {msg}')
    return 1


def is_ancestor(repo, commit, sha):
    """True if COMMIT is an ancestor of SHA (or SHA itself), by the compare API (release-plz uses local git)."""
    status = gh(f'repos/{repo}/compare/{commit}...{sha}').get('status')
    if status not in ('ahead', 'identical', 'behind', 'diverged'):
        raise GhError(f'compare {commit}...{sha}: unexpected status {status!r}')
    return status in ('ahead', 'identical')


def release_target(repo, sha):
    """(None, reason) if SHA is not a release; (commit release-plz publishes, None) otherwise. Raises GhError/ValueError."""
    prs = gh(f'repos/{repo}/commits/{sha}/pulls?per_page={PAGE}')
    if not isinstance(prs, list):
        raise ValueError(f'associated pull requests of {sha}: not a list')
    if len(prs) >= PAGE:
        raise ValueError(f'{len(prs)} associated pull requests: more than one page, cannot decide')
    rel = [p for p in prs if str(p['head']['ref']).startswith(BRANCH_PREFIX)]
    if not rel:
        heads = ', '.join(f'#{p["number"]} {p["head"]["ref"]}' for p in prs) or 'none'
        return None, f'no associated pull request has a branch starting with {BRANCH_PREFIX} (associated: {heads})'
    tree = gh(f'repos/{repo}/git/commits/{sha}')['tree']['sha']
    target = None
    for i, pr in enumerate(rel):
        commits = gh(f'repos/{repo}/pulls/{pr["number"]}/commits?per_page={PAGE}')
        if not isinstance(commits, list) or not commits:
            raise ValueError(f'release pull request #{pr["number"]} lists no commits')
        if len(commits) >= PAGE:
            raise ValueError(f'release pull request #{pr["number"]} has {len(commits)}+ commits: cannot check them all')
        ancestors = {}
        for c in commits:
            if c['sha'] != sha and c['commit']['tree']['sha'] != tree:
                ancestors[c['sha']] = is_ancestor(repo, c['sha'], sha)
                if ancestors[c['sha']]:
                    raise Refused(
                        f'commit {c["sha"]} of release pull request #{pr["number"]} is an ancestor of {sha} with another '
                        f'tree ({c["commit"]["tree"]["sha"]} vs {tree}): release-plz may publish it, and CI on {sha} did not '
                        'test it. Merge release pull requests with squash.')
        if i == 0:  # release-plz uses the first release pull request and the last commit of its first page
            last = commits[:RELEASE_PLZ_PAGE][-1]['sha']
            if last != sha and ancestors.get(last, None) is None:
                ancestors[last] = is_ancestor(repo, last, sha)
            target = last if last != sha and ancestors[last] else sha
            print(f'release pull request #{pr["number"]} ({pr["head"]["ref"]}); release-plz publishes {target}')
    return target, None


def ci_state(repo, sha, suites):
    """(state, detail): state is 'success', 'failed', 'pending' or 'none'. SUITES caches check suite id -> qualifies."""
    data = gh(f'repos/{repo}/commits/{sha}/check-runs?check_name=ci-ok&filter=all&per_page={PAGE}')
    runs = data.get('check_runs')
    if not isinstance(runs, list) or data.get('total_count', 0) > len(runs):
        raise GhError(f'check runs of {sha}: {data.get("total_count")} runs, {len(runs or [])} listed')
    ok, ignored = [], []
    for r in runs:
        app = r.get('app') or {}
        if r.get('name') != 'ci-ok' or r.get('head_sha') != sha:
            ignored.append(f'{r.get("id")}: name {r.get("name")!r} on {r.get("head_sha")}')
            continue
        if app.get('id') != ACTIONS_APP_ID or app.get('slug') != ACTIONS_APP_SLUG:
            ignored.append(f'{r.get("id")}: from app {app.get("slug")!r} ({app.get("id")})')
            continue
        suite = (r.get('check_suite') or {}).get('id')
        if suite not in suites:  # one call per check suite: which workflow run made it
            wr = gh(f'repos/{repo}/actions/runs?check_suite_id={suite}').get('workflow_runs') or []
            good = [w for w in wr if w.get('path') == CI_WORKFLOW and w.get('event') == CI_EVENT
                    and w.get('head_branch') == CI_BRANCH and w.get('head_sha') == sha]
            suites[suite] = (len(wr) == 1 and len(good) == 1,
                             ', '.join(f'{w.get("path")} {w.get("event")} {w.get("head_branch")}' for w in wr) or 'none')
        if not suites[suite][0]:
            ignored.append(f'{r.get("id")}: workflow run {suites[suite][1]}, not {CI_WORKFLOW} {CI_EVENT} {CI_BRANCH}')
            continue
        ok.append(r)
    note = f' (ignored: {"; ".join(ignored)})' if ignored else ''
    if not ok:
        return 'none', f'no ci-ok check run of the {CI_EVENT} run of {CI_WORKFLOW} yet{note}'
    latest = max(ok, key=lambda r: r['id'])
    what = f'ci-ok check run {latest["id"]} ({latest.get("html_url") or latest.get("details_url")})'
    if latest.get('status') != 'completed':
        return 'pending', f'{what} is {latest.get("status")}{note}'
    if latest.get('conclusion') == 'success':
        return 'success', f'{what} succeeded{note}'
    return 'failed', f'{what} completed with conclusion {latest.get("conclusion")}{note}'


def guard(repo, sha):
    if not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', repo) or not re.fullmatch(r'[0-9a-f]{40}', sha):
        print(f'RELEASE GUARD FAIL: usage: require-ci-ok.sh OWNER/REPO SHA (40 hex digits); got {repo!r} {sha!r}')
        return 2
    interval = float(os.environ.get('GUARD_INTERVAL_SECS', '60'))
    timeout = float(os.environ.get('GUARD_TIMEOUT_SECS', '10800'))
    try:
        target, why_not = release_target(repo, sha)
    except Refused as e:
        return fail(str(e))
    except (GhError, ValueError, KeyError, TypeError) as e:
        return fail(f'cannot decide whether {sha} is a release: {e}')
    if target is None:
        set_output(release='false')
        print(f'RELEASE GUARD SKIP: {sha} is not a release commit ({why_not}); release-plz would not publish it, and this '
              'job publishes nothing')
        return 0
    deadline = time.monotonic() + timeout
    suites, detail, errors = {}, 'not polled yet', 0
    while True:
        try:
            state, detail = ci_state(repo, sha, suites)
            errors = 0
        except (GhError, KeyError, TypeError, ValueError) as e:
            state, detail, errors = 'pending', f'API error ({errors + 1} in a row): {e}', errors + 1
        print(f'{time.strftime("%H:%M:%S")} {detail}', flush=True)
        if state == 'success':
            set_output(release='true', commit=target)
            print(f'RELEASE GUARD OK: {detail} on exactly {sha}; release-plz publishes {target}')
            return 0
        if state == 'failed':
            return fail(f'{detail} on {sha}: the proofs and checks did not pass on the commit being released')
        if time.monotonic() + interval > deadline:
            return fail(f'ci-ok did not succeed on {sha} within {timeout:.0f} s (last state: {detail}); re-run this job '
                        'once CI has passed on this commit')
        time.sleep(interval)


# ------------------------------------------------------------------------------------------------------------ self-test

STUB = r'''
import json, os, sys
scen = json.load(open(os.environ['GH_STUB_SCENARIO']))
if sys.argv[1:2] != ['api'] or len(sys.argv) != 3:
    print(f'stub: unexpected gh arguments {sys.argv[1:]}', file=sys.stderr); sys.exit(2)
ep = sys.argv[2]
if ep not in scen:
    print(f'stub: unexpected endpoint {ep}', file=sys.stderr); sys.exit(2)
r = scen[ep]
if isinstance(r, dict) and 'seq' in r:
    state = os.environ['GH_STUB_SCENARIO'] + '.count.' + ''.join(c if c.isalnum() else '_' for c in ep)
    n = int(open(state).read()) if os.path.exists(state) else 0
    open(state, 'w').write(str(n + 1))
    r = r['seq'][min(n, len(r['seq']) - 1)]
if isinstance(r, dict) and 'exit' in r:
    print(r.get('stderr', 'HTTP 500'), file=sys.stderr); sys.exit(r['exit'])
print(json.dumps(r))
'''


def self_test():
    repo, sha = 'owner/repo', 'a' * 40
    other, older = 'b' * 40, 'c' * 40
    tree, tree2 = '1' * 40, '2' * 40
    pulls = f'repos/{repo}/commits/{sha}/pulls?per_page=100'
    prc = f'repos/{repo}/pulls/6/commits?per_page=100'
    gcommit = f'repos/{repo}/git/commits/{sha}'
    checks = f'repos/{repo}/commits/{sha}/check-runs?check_name=ci-ok&filter=all&per_page=100'

    def suite_ep(i):
        return f'repos/{repo}/actions/runs?check_suite_id={i}'

    def cmp_ep(c):
        return f'repos/{repo}/compare/{c}...{sha}'

    def run(i, status='completed', conclusion='success', suite=1, app=(ACTIONS_APP_ID, ACTIONS_APP_SLUG)):
        return {'id': i, 'name': 'ci-ok', 'head_sha': sha, 'status': status,
                'conclusion': conclusion if status == 'completed' else None, 'app': {'id': app[0], 'slug': app[1]},
                'check_suite': {'id': suite}, 'html_url': f'https://example.invalid/run/{i}'}

    def runs(*rs):
        return {'total_count': len(rs), 'check_runs': list(rs)}

    def wrun(path=CI_WORKFLOW, event=CI_EVENT, branch=CI_BRANCH):
        return {'workflow_runs': [{'path': path, 'event': event, 'head_branch': branch, 'head_sha': sha}]}

    release_pr = [{'number': 6, 'head': {'ref': 'release-plz-2026-11-12T07-05-32Z'}}]
    squash = {pulls: release_pr, prc: [{'sha': other, 'commit': {'tree': {'sha': tree}}}], gcommit: {'tree': {'sha': tree}},
              cmp_ep(other): {'status': 'diverged'}, suite_ep(1): wrun()}

    def scen(**over):
        s = dict(squash)
        s.update(over)
        return s

    E = {'exit': 1, 'stderr': 'HTTP 502: Bad Gateway'}
    cases = [
        # (name, scenario, expected exit, final-line prefix, needle, expected outputs)
        ('success (squash merge, the 0.2.1 shape)', scen(**{checks: runs(run(1))}), 0, 'RELEASE GUARD OK',
         f'publishes {sha}', {'release': 'true', 'commit': sha}),
        ('failure', scen(**{checks: runs(run(1, conclusion='failure'))}), 1, 'RELEASE GUARD FAIL',
         'conclusion failure', {}),
        ('cancelled', scen(**{checks: runs(run(1, conclusion='cancelled'))}), 1, 'RELEASE GUARD FAIL',
         'conclusion cancelled', {}),
        ('in progress, then success', scen(**{checks: {'seq': [runs(), runs(run(1, status='queued')),
                                                              runs(run(1, status='in_progress')), runs(run(1))]}}),
         0, 'RELEASE GUARD OK', 'succeeded', {'release': 'true', 'commit': sha}),
        ('never completes (timeout)', scen(**{checks: runs(run(1, status='in_progress'))}), 1, 'RELEASE GUARD FAIL',
         'is in_progress', {}),
        ('no ci-ok run at all (timeout)', scen(**{checks: runs()}), 1, 'RELEASE GUARD FAIL', 'no ci-ok check run', {}),
        ('a successful ci-ok from another app only', scen(**{checks: runs(run(1, app=(99, 'other-app')))}), 1,
         'RELEASE GUARD FAIL', "from app 'other-app'", {}),
        ('a successful ci-ok job of another workflow only', scen(**{checks: runs(run(1)),
                                                                    suite_ep(1): wrun(path='.github/workflows/x.yml')}),
         1, 'RELEASE GUARD FAIL', '.github/workflows/x.yml', {}),
        ('a successful ci-ok of a pull_request run only', scen(**{checks: runs(run(1)), suite_ep(1): wrun(event='pull_request')}),
         1, 'RELEASE GUARD FAIL', 'pull_request', {}),
        ('the latest run decides (success, then a failed re-run)',
         scen(**{checks: runs(run(1), run(2, conclusion='failure'))}), 1, 'RELEASE GUARD FAIL', 'conclusion failure', {}),
        ('the latest run decides (failure, then a successful re-run)',
         scen(**{checks: runs(run(1, conclusion='failure'), run(2))}), 0, 'RELEASE GUARD OK', 'run 2', {'release': 'true'}),
        ('API errors while polling are "not yet"', scen(**{checks: {'seq': [E, {'total_count': 1}, runs(run(1))]}}), 0,
         'RELEASE GUARD OK', 'succeeded', {'release': 'true'}),
        ('not a release commit (feature branch)', {pulls: [{'number': 9, 'head': {'ref': 'feature-x'}}]}, 0,
         'RELEASE GUARD SKIP', 'feature-x', {'release': 'false'}),
        ('not a release commit (direct push, no pull request)', {pulls: []}, 0, 'RELEASE GUARD SKIP', 'associated: none',
         {'release': 'false'}),
        ('the associated-pull-requests call fails', {pulls: E}, 1, 'RELEASE GUARD FAIL', 'cannot decide', {}),
        ('merge-commit merge: an ancestor commit with another tree',
         scen(**{prc: [{'sha': older, 'commit': {'tree': {'sha': tree2}}}, {'sha': other, 'commit': {'tree': {'sha': tree}}}],
                 cmp_ep(older): {'status': 'ahead'}, cmp_ep(other): {'status': 'ahead'}, checks: runs(run(1))}),
         1, 'RELEASE GUARD FAIL', 'is an ancestor', {}),
        ('merge-commit merge with the same tree: release-plz publishes the pull request head',
         scen(**{cmp_ep(other): {'status': 'ahead'}, checks: runs(run(1))}), 0, 'RELEASE GUARD OK', f'publishes {other}',
         {'release': 'true', 'commit': other}),
        ('bad SHA argument', {}, 2, 'RELEASE GUARD FAIL', 'usage', {}),
    ]
    script = os.environ['GUARD_SCRIPT']
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / 'bin').mkdir()
        (tmp / 'stub.py').write_text(STUB)
        shim = tmp / 'bin' / 'gh'
        shim.write_text(f'#!/usr/bin/env bash\nexec python3 -I {tmp / "stub.py"} "$@"\n')
        shim.chmod(shim.stat().st_mode | stat.S_IXUSR)
        for i, (name, sc, want_exit, prefix, needle, want_out) in enumerate(cases):
            sp, outp = tmp / f'scen{i}.json', tmp / f'out{i}.txt'
            sp.write_text(json.dumps(sc))
            outp.write_text('')
            env = dict(os.environ, PATH=f'{tmp / "bin"}:{os.environ.get("PATH", "")}', GH_STUB_SCENARIO=str(sp),
                       GITHUB_OUTPUT=str(outp), GUARD_INTERVAL_SECS='0.05',
                       # a short deadline where the case is the deadline, a long one where it must not interfere
                       GUARD_TIMEOUT_SECS='30' if prefix == 'RELEASE GUARD OK' else '0.6')
            arg = 'not-a-sha' if name == 'bad SHA argument' else sha
            p = subprocess.run(['bash', script, repo, arg], capture_output=True, text=True, env=env, timeout=60)
            lines = p.stdout.strip().splitlines()
            final = lines[-1] if lines else ''
            outs = dict(l.split('=', 1) for l in outp.read_text().splitlines() if '=' in l)
            problems = []
            if p.returncode != want_exit:
                problems.append(f'exit {p.returncode}, want {want_exit}')
            if not final.startswith(prefix + ':'):
                problems.append(f'final line {final[:80]!r}, want {prefix}')
            if needle not in p.stdout:
                problems.append(f'needle {needle!r} missing')
            if any(outs.get(k) != v for k, v in want_out.items()):
                problems.append(f'outputs {outs}, want {want_out}')
            if not want_out and outs:
                problems.append(f'outputs {outs} written on a failure')
            if 'stub: unexpected' in p.stdout + p.stderr:  # the guard reprints gh's stderr in its own messages
                problems.append('the guard called an endpoint the scenario does not define')
            bad += bool(problems)
            print(f'{"ok" if not problems else "SELF-TEST FAIL"}: {name}: {final[:150]}'
                  + (f' ({"; ".join(problems)})' if problems else ''))
    return bad == 0


def main(argv):
    if argv == ['--self-test']:
        try:
            ok = self_test()
        except Exception as e:  # a crash is a failure, never an OK
            print(f'SELF-TEST FAIL: {type(e).__name__}: {e}')
            ok = False
        print('RELEASE GUARD SELF-TEST ' + ('OK' if ok else 'FAIL'))
        return 0 if ok else 1
    if len(argv) != 2:
        print('RELEASE GUARD FAIL: usage: require-ci-ok.sh OWNER/REPO SHA | --self-test')
        return 2
    return guard(*argv)


sys.exit(main(sys.argv[1:]))
PY
