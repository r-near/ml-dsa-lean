#!/usr/bin/env python3
"""Gate for the documentation claim that `src/` has changed only in comments since the latest full BINSEC sweep.

Wired as the `ct-sweep-claim` step of scripts/ci.sh (a repository check of .github/workflows/ci.yml), with the record
checkct/results/expanda-x4-v2/src-code.json (before it, checkct/results/zeroize-verify-mont-481ad85/src-code.json, checkct/results/zeroize-stack-c53ee71/src-code.json and, on
main, checkct/results/verify-mont-fa5df5c/src-code.json) and the markers in docs/assurance.md (section 4.1) and docs/limitations.md.

The claim. docs/assurance.md (section 4.1) and docs/limitations.md state the constant-time verdicts of the latest full sweep
(checkct/results/sweep-<commit>/) and say that src/ has changed since only in comments, so the verdicts still describe the
shipped code. Nothing checks that sentence: at 1a898c7 it was false (1d104f4 added the zeroize wipes, and this check
reports code changes in encode.rs, keygen.rs, ntt.rs and sampling.rs since the sweep at 1d8b5c5). The sweep commit is recorded today only in the name of its results directory.

The record. After a sweep, a maintainer writes a machine-readable record of the code the sweep built:

    python3 -I scripts/check-ct-sweep-claim.py --record COMMIT --out checkct/results/sweep-<id>/src-code.json

It holds the commit, the normalization name, and one SHA-256 per file of src/ at that commit after normalization, plus
their combined digest. The files are read with `git archive COMMIT src` (no checkout, no change to the index or refs).

Normalization (`rust-comments-v1`). For a .rs file: every comment is replaced by one space (line comments, doc comments
`///` and `//!`, block comments including nested and `/** */` ones) and every run of whitespace outside a literal becomes
one space. String, raw string (r"..", r#".."#), byte and C string literals and char literals are kept byte for byte, so a
`//` or `/*` inside a literal is code, not a comment; a `'` that does not open a char literal is a lifetime or label.
Any other file under src/ is hashed as raw bytes. The normalization errs toward reporting a change: re-spacing inside a
line (`a+b` vs `a + b`) counts as a change, an unterminated comment or literal is an error, never "unchanged". It is a
statement about source text, not about machine code: when the code did change, the claim has to be re-established by a
new sweep, or by checkct/compare-code.sh (function-by-function machine-code comparison of the driver) followed by a new
record, and the docs sentence must say which.

The check (`--check`, for CI: no git, no network, well under a second). Normalize src/ of the checkout and compare with
the record, file by file. Fails, naming each file, when a file's code changed, a file was added or removed, or the record
is missing, unreadable, empty, for another normalization or not internally consistent. With `--docs FILE...` it also
requires that the claim is anchored: each named document must contain a marker `<!-- ct-sweep-claim: COMMIT -->` naming
the record's commit (a doc that names another sweep, or no marker in any named document, fails: the gate must not go
vacuous when the sentence is reworded). `--verify-record` recomputes the record from git at its commit (needs full
history; run it when the record changes).

Wiring (done for the evidence at 7b5485d, then for the driver comparison at fa5df5c; repeat it for the next sweep):
  1. after the next sweep (or now, for the sweep at the commit the docs name), write the record with --record as above
     and commit it next to the sweep's other results;
  2. put the marker `<!-- ct-sweep-claim: <full commit> -->` next to each sentence that makes the claim (assurance.md
     section 4.1, limitations.md; mid-line, since a Markdown line that starts with `<!--` ends the paragraph), and point the
     sentence at the record file;
  3. point CT_SWEEP_RECORD in scripts/ci.sh at the new record; its step `ct-sweep-claim` runs
       python3 -I scripts/check-ct-sweep-claim.py --check --record-file checkct/results/sweep-<id>/src-code.json \
           --docs docs/assurance.md docs/limitations.md
     and then `--self-test`;
  4. a pull request that changes code in src/ then fails `ct-sweep-claim` until it reruns the sweep (new record), or
     drops or rewords the sentence (and with it the marker and the step).

Final line: `CT SWEEP CLAIM OK: ...` or `CT SWEEP CLAIM FAIL: ...` (`CT SWEEP CLAIM SELF-TEST OK|FAIL` for --self-test),
exit 0 only with OK.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NORMALIZATION = 'rust-comments-v1'
MARKER = re.compile(r'<!--\s*ct-sweep-claim:\s*([0-9a-f]{7,40})\s*-->')
IDENT = re.compile(r'[A-Za-z0-9_]')


class LexError(ValueError):
    pass


def _ident_char(c):
    return bool(c) and (IDENT.match(c) is not None or ord(c) > 127)


def _scan_string(s, i, quote='"'):
    """Index just past the literal whose opening quote is at S[I]; backslash escapes are honored."""
    j = i + 1
    while j < len(s):
        if s[j] == '\\':
            j += 2
            continue
        if s[j] == quote:
            return j + 1
        j += 1
    raise LexError(f'unterminated literal starting at offset {i}')


def _raw_string_at(s, i):
    """If a raw string literal (r"..", r#".."#, br.., cr..) starts at S[I], the index just past it; else None."""
    m = re.compile(r'(?:b|c)?r(#*)"').match(s, i)
    if not m:
        return None
    end = s.find('"' + m.group(1), m.end())
    if end < 0:
        raise LexError(f'unterminated raw string starting at offset {i}')
    return end + 1 + len(m.group(1))


def normalize_rust(s):
    """S with comments replaced by a space and whitespace runs outside literals collapsed to one space."""
    out, i, n = [], 0, len(s)

    def put_space():
        if out and out[-1] != ' ':
            out.append(' ')

    while i < n:
        c = s[i]
        prev = s[i - 1] if i else ''
        if s.startswith('//', i):
            j = s.find('\n', i)
            i = n if j < 0 else j
            put_space()
        elif s.startswith('/*', i):
            depth, j = 1, i + 2
            while depth:
                if j >= n:
                    raise LexError(f'unterminated block comment starting at offset {i}')
                if s.startswith('/*', j):
                    depth, j = depth + 1, j + 2
                elif s.startswith('*/', j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            i = j
            put_space()
        elif c.isspace():
            put_space()
            i += 1
        elif c in 'rbc' and not _ident_char(prev) and _raw_string_at(s, i) is not None:
            j = _raw_string_at(s, i)
            out.append(s[i:j])
            i = j
        elif c in 'bc' and not _ident_char(prev) and s.startswith('"', i + 1):
            j = _scan_string(s, i + 1)
            out.append(s[i:j])
            i = j
        elif c == 'b' and not _ident_char(prev) and s.startswith("'", i + 1):
            j = _scan_string(s, i + 1, "'")
            out.append(s[i:j])
            i = j
        elif c == '"':
            j = _scan_string(s, i)
            out.append(s[i:j])
            i = j
        elif c == "'":
            # A char literal ('x', '\n', '\u{..}', '"', '/') or a lifetime/label ('a, 'static, 'outer:).
            if s.startswith('\\', i + 1):
                j = _scan_string(s, i, "'")
            elif i + 2 < n and s[i + 2] == "'":
                j = i + 3
            else:
                j = i + 1
            out.append(s[i:j])
            i = j
        else:
            out.append(c)
            i += 1
    return ''.join(out).strip()


def file_digest(rel, data):
    if rel.endswith('.rs'):
        try:
            text = data.decode('utf-8')
        except UnicodeDecodeError as e:
            raise LexError(f'{rel}: not UTF-8: {e}') from None
        try:
            data = normalize_rust(text).encode()
        except LexError as e:
            raise LexError(f'{rel}: {e}') from None
    return hashlib.sha256(data).hexdigest()


def combined(files):
    return hashlib.sha256(''.join(f'{d}  {r}\n' for r, d in sorted(files.items())).encode()).hexdigest()


def digests_of_dir(src_dir):
    """{'src/<path>': digest} for every regular file under SRC_DIR. Raises LexError on a symlink or special file."""
    src_dir = Path(src_dir)
    if not src_dir.is_dir() or src_dir.is_symlink():
        raise LexError(f'{src_dir} is not a directory')
    files = {}
    for p in sorted(src_dir.rglob('*')):
        rel = 'src/' + p.relative_to(src_dir).as_posix()
        if p.is_symlink() or not (p.is_file() or p.is_dir()):
            raise LexError(f'{rel} is a symlink or special file')
        if p.is_file():
            files[rel] = file_digest(rel, p.read_bytes())
    if not files:
        raise LexError(f'{src_dir} holds no files')
    return files


def digests_at_commit(repo, commit):
    """(full commit id, digests) of src/ at COMMIT, read with `git archive` (no checkout, no index or ref change)."""
    full = subprocess.run(['git', '-C', str(repo), 'rev-parse', '--verify', f'{commit}^{{commit}}'], capture_output=True,
                          text=True)
    if full.returncode != 0:
        raise LexError(f'unknown commit {commit}: {full.stderr.strip()}')
    full = full.stdout.strip()
    arc = subprocess.run(['git', '-C', str(repo), 'archive', '--format=tar', full, 'src'], capture_output=True)
    if arc.returncode != 0:
        raise LexError(f'git archive {full} src failed: {arc.stderr.decode(errors="replace").strip()}')
    with tempfile.TemporaryDirectory() as tmp:
        import io
        with tarfile.open(fileobj=io.BytesIO(arc.stdout)) as tf:
            tf.extractall(tmp, filter='data')
        return full, digests_of_dir(Path(tmp) / 'src')


def make_record(commit, files):
    return {'commit': commit, 'normalization': NORMALIZATION, 'src_code_sha256': combined(files), 'files': files}


def load_record(path):
    """The record at PATH, or raises LexError if it is missing, unreadable or inconsistent."""
    try:
        rec = json.loads(Path(path).read_text())
    except (OSError, ValueError) as e:
        raise LexError(f'record {path}: {e}') from None
    if not isinstance(rec, dict) or rec.get('normalization') != NORMALIZATION:
        raise LexError(f'record {path}: normalization {rec.get("normalization") if isinstance(rec, dict) else None!r}, '
                       f'this script implements {NORMALIZATION}')
    files = rec.get('files')
    if not isinstance(files, dict) or not files or not re.fullmatch(r'[0-9a-f]{40}', str(rec.get('commit'))):
        raise LexError(f'record {path}: no files or no full commit id')
    if combined(files) != rec.get('src_code_sha256'):
        raise LexError(f'record {path}: src_code_sha256 does not match its files (edited by hand?)')
    return rec


def compare(rec, now):
    errs = []
    for rel in sorted(set(rec['files']) | set(now)):
        if rel not in now:
            errs.append(f'{rel} was removed since the sweep')
        elif rel not in rec['files']:
            errs.append(f'{rel} was added since the sweep')
        elif rec['files'][rel] != now[rel]:
            errs.append(f'{rel}: code changed since the sweep (not only comments or whitespace)')
    return errs


def docs_errors(rec, docs):
    errs, found = [], 0
    for d in docs:
        try:
            text = Path(d).read_text()
        except OSError as e:
            errs.append(f'{d}: {e}')
            continue
        for m in MARKER.finditer(text):
            found += 1
            if not rec['commit'].startswith(m.group(1)):
                errs.append(f'{d}: the claim marker names {m.group(1)}, the record is for {rec["commit"]}')
    if docs and not found:
        errs.append('no `<!-- ct-sweep-claim: COMMIT -->` marker in ' + ', '.join(map(str, docs))
                    + ' (the claim was reworded or removed: move the marker, or drop this check)')
    return errs


def run_check(record_path, src_dir, docs):
    rec = load_record(record_path)
    now = digests_of_dir(src_dir)
    return rec, compare(rec, now) + docs_errors(rec, docs)


# ---------------------------------------------------------------------------------------------------------------- self-test

BASE = '''//! crate doc
/// doc comment
pub fn f<'a>(x: &'a [u8]) -> u8 { // trailing
    let c = '/'; let q = '"'; let e = '\\''; let d = 1 / 2;
    /* block /* nested */ still comment */
    let s = "a // not a comment"; let r = r#"/* not a comment */"#; let b = b"//x";
    let t = "esc \\" // still string"; 'outer: loop { break 'outer; }
    x[0] + d
}
'''


def self_test():
    bad = 0

    def expect(name, ok):
        nonlocal bad
        bad += not ok
        print(f'{"ok" if ok else "SELF-TEST FAIL"}: {name}')

    base = normalize_rust(BASE)
    same = [
        ('line comment edited', BASE.replace('// trailing', '// other words')),
        ('doc comments edited', BASE.replace('/// doc comment', '/// another doc').replace('//! crate doc', '//! x')),
        ('nested block comment edited', BASE.replace('/* nested */ still comment', '/* a /* b */ c */ d')),
        ('indentation and blank lines', BASE.replace('\n    ', '\n\n\t\t')),
        ('comment added after a lifetime', BASE.replace("'outer: loop", "'outer: /* c */ loop")),
    ]
    for name, text in same:
        expect(f'unchanged: {name}', normalize_rust(text) == base)
    changed = [
        ('code edited', BASE.replace('x[0] + d', 'x[0] - d')),
        ('"//" inside a string literal edited', BASE.replace('a // not a comment', 'a // NOT a comment')),
        ('"/*" inside a raw string edited', BASE.replace('/* not a comment */', '/* changed */')),
        ('"//" inside a byte string edited', BASE.replace('b"//x"', 'b"//y"')),
        ('code after a \'/\' char literal edited', BASE.replace('1 / 2', '1 / 3')),
        ('code after a \'"\' char literal edited', BASE.replace("let q = '\"';", "let q = '\"'; let z = 0;")),
        ('text after an escaped quote inside a string edited', BASE.replace('still string', 'STILL string')),
        ('code after a lifetime edited', BASE.replace("break 'outer;", "continue 'outer;")),
        ('re-spacing inside a line (errs toward a change)', BASE.replace('x[0] + d', 'x[0]+d')),
    ]
    for name, text in changed:
        expect(f'changed: {name}', normalize_rust(text) != base)
    for name, text in [('unterminated block comment', BASE + '/* open'), ('unterminated string', BASE + '"open'),
                       ('unterminated raw string', BASE + 'r#"open"')]:
        try:
            normalize_rust(text)
            expect(f'error: {name}', False)
        except LexError:
            expect(f'error: {name}', True)

    commit = '1' * 40
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)

        def tree(name, files):
            d = tmp / name / 'src'
            d.mkdir(parents=True)
            for rel, text in files.items():
                (d / rel).write_text(text)
            return d

        swept = tree('swept', {'lib.rs': BASE, 'a.rs': 'fn a() {}\n'})
        rec_path = tmp / 'record.json'
        rec_path.write_text(json.dumps(make_record(commit, digests_of_dir(swept))))
        doc_ok, doc_other, doc_none = tmp / 'ok.md', tmp / 'other.md', tmp / 'none.md'
        doc_ok.write_text(f'<!-- ct-sweep-claim: {commit[:7]} -->\nsrc/ changed only in comments.\n')
        doc_other.write_text('<!-- ct-sweep-claim: 2222222 -->\nsrc/ changed only in comments.\n')
        doc_none.write_text('src/ changed only in comments.\n')
        cases = [
            ('comment-only change passes', {'lib.rs': BASE.replace('// trailing', '// x'), 'a.rs': 'fn a() {} // y\n'},
             rec_path, [doc_ok], None),
            ('code change fails, naming the file', {'lib.rs': BASE, 'a.rs': 'fn a() { () }\n'}, rec_path, [], 'src/a.rs: code'),
            ('added file fails', {'lib.rs': BASE, 'a.rs': 'fn a() {}\n', 'b.rs': ''}, rec_path, [], 'src/b.rs was added'),
            ('removed file fails', {'lib.rs': BASE}, rec_path, [], 'src/a.rs was removed'),
            ('a doc naming another sweep fails', {'lib.rs': BASE, 'a.rs': 'fn a() {}\n'}, rec_path, [doc_other],
             'names 2222222'),
            ('no claim marker in the docs fails', {'lib.rs': BASE, 'a.rs': 'fn a() {}\n'}, rec_path, [doc_none],
             'no `<!-- ct-sweep-claim'),
            ('a missing record fails', {'lib.rs': BASE, 'a.rs': 'fn a() {}\n'}, tmp / 'missing.json', [], 'record'),
            ('an empty src/ fails', {}, rec_path, [], 'holds no files'),
        ]
        tampered = json.loads(rec_path.read_text())
        tampered['files']['src/a.rs'] = '0' * 64
        (tmp / 'tampered.json').write_text(json.dumps(tampered))
        cases.append(('a hand-edited record fails', {'lib.rs': BASE, 'a.rs': 'fn a() { () }\n'}, tmp / 'tampered.json', [],
                      'does not match its files'))
        for i, (name, files, rp, docs, needle) in enumerate(cases):
            d = tree(f'case{i}', files) if files else (tmp / f'case{i}' / 'src')
            d.mkdir(parents=True, exist_ok=True)
            try:
                _, errs = run_check(rp, d, docs)
            except LexError as e:
                errs = [str(e)]
            ok = (not errs) if needle is None else any(needle in e for e in errs)
            expect(f'check: {name}' + (f' ({"; ".join(errs)[:120]})' if errs else ''), ok)
    return bad == 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--check', action='store_true')
    g.add_argument('--record', metavar='COMMIT', help='write the record for src/ at COMMIT to --out')
    g.add_argument('--verify-record', action='store_true', help='recompute the --record-file from git at its commit')
    g.add_argument('--self-test', action='store_true')
    ap.add_argument('--record-file', metavar='PATH', help='the record (--check, --verify-record)')
    ap.add_argument('--out', metavar='PATH', help='with --record: where to write it')
    ap.add_argument('--src', metavar='DIR', default=str(ROOT / 'src'), help='src/ to check (default: this checkout)')
    ap.add_argument('--docs', metavar='FILE', nargs='*', default=[], help='documents that must carry the claim marker')
    a = ap.parse_args()

    if a.self_test:
        try:
            ok = self_test()
        except Exception as e:  # a crash is a failure, never an OK
            print(f'SELF-TEST FAIL: {type(e).__name__}: {e}')
            ok = False
        print('CT SWEEP CLAIM SELF-TEST ' + ('OK' if ok else 'FAIL'))
        return 0 if ok else 1
    try:
        if a.record:
            if not a.out:
                ap.error('--record needs --out')
            full, files = digests_at_commit(ROOT, a.record)
            Path(a.out).write_text(json.dumps(make_record(full, files), indent=2, sort_keys=True) + '\n')
            print(f'CT SWEEP CLAIM OK: wrote the record of src/ at {full} ({len(files)} files) to {a.out}')
            return 0
        if not a.record_file:
            ap.error('--check and --verify-record need --record-file')
        if a.verify_record:
            rec = load_record(a.record_file)
            full, files = digests_at_commit(ROOT, rec['commit'])
            errs = compare(rec, files)
            ok_msg = f'the record matches src/ at {full}'
        else:
            rec, errs = run_check(a.record_file, a.src, a.docs)
            ok_msg = (f'src/ ({len(rec["files"])} files) is the code swept at {rec["commit"]}, comments and whitespace '
                      'aside' + (f'; the claim markers in {len(a.docs)} document(s) name that sweep' if a.docs else ''))
    except LexError as e:
        errs, ok_msg = [str(e)], ''
    for e in errs:
        print(f'  {e}')
    if errs:
        print(f'CT SWEEP CLAIM FAIL: {len(errs)} problem(s); the docs claim that src/ changed only in comments since the '
              'sweep does not hold')
        return 1
    print(f'CT SWEEP CLAIM OK: {ok_msg}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
