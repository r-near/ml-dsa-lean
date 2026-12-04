#!/usr/bin/env python3
"""Fails if the theorem counts that README.md states differ from the theorem lists they describe.

The README says "N Lean theorems ... (listed in `lean/headline-theorems.txt`), and M more for the 4-way verify
(`lean/fast-verify-theorems.txt`, `lean/keccak4-theorems.txt`)". N is the number of names in headline-theorems.txt and M the
number in the other two lists together. A name is a line that is not blank, not a comment (`#`) and not an `import`.
The lists may grow; the README must follow them in the same commit.

With --assurance it checks section 1 of docs/assurance.md instead (repository check `assurance-counts`): the number of names
in each row of its table of theorem lists, the "README states N and M (A + B)" sentence, and the per-kind counts of the
headline list in the "By name, the N include ..." sentence. Each kind is a rule on the name without its `Proofs.` prefix
(KINDS below); the sentence names the rule ("`*_exact`", "containing `prepared`", ...), so a reworded sentence fails here
until this script follows it. The section is read with its line breaks folded into spaces, so rewrapping does not matter.

Usage: python3 -I scripts/check-readme-counts.py [--self-test] [--assurance [--self-test]]
"""
import re
import sys
from pathlib import Path


def names(path):
    return [l.strip() for l in Path(path).read_text(encoding='utf-8').splitlines()
            if l.strip() and not l.lstrip().startswith(('#', 'import '))]


PATTERN = re.compile(r'(\d+) Lean theorems,[^()]*\(listed in `lean/headline-theorems\.txt`\),\s+and\s+(\d+) more for the 4-way verify\s+'
                     r'\(`lean/fast-verify-theorems\.txt`,\s*`lean/keccak4-theorems\.txt`\)')


def check(readme_text, n_headline, n_more):
    m = PATTERN.search(readme_text)
    if not m:
        return ['README.md no longer has the sentence this gate reads ("N Lean theorems ... and M more for the 4-way verify"): '
                'update scripts/check-readme-counts.py with it']
    errs = []
    if int(m.group(1)) != n_headline:
        errs.append(f'README.md says {m.group(1)} headline theorems; lean/headline-theorems.txt has {n_headline}')
    if int(m.group(2)) != n_more:
        errs.append(f'README.md says {m.group(2)} more for the 4-way verify; fast-verify-theorems.txt + keccak4-theorems.txt have {n_more}')
    return errs


def self_test():
    text = ('- **Proof.** 412 Lean theorems, from the top-level API down to the arithmetic (listed in `lean/headline-theorems.txt`), and\n'
            '  88 more for the 4-way verify (`lean/fast-verify-theorems.txt`, `lean/keccak4-theorems.txt`).\n')
    errs = []
    if check(text, 412, 88):
        errs.append('self-test: a matching README was rejected')
    if not check(text, 412, 108):
        errs.append('self-test: a stale "88 more" was accepted')
    if not check(text, 413, 88):
        errs.append('self-test: a stale headline count was accepted')
    if not check('nothing', 1, 1):
        errs.append('self-test: a README without the sentence was accepted')
    return errs


# ------------------------------------------------------------------------------------------- docs/assurance.md, section 1

# The table of section 1: each row names a list and its size. The code below reads the first three by position; the zeroize
# build's list is appended at the end.
LISTS = ['lean/headline-theorems.txt', 'lean/keccak4-theorems.txt', 'lean/fast-verify-theorems.txt',
         'lean/witness-theorems.txt', 'xspec/headline-theorems.txt', 'lean/headline-theorems-zeroize.txt']


def _short(n):
    return n[len('Proofs.'):] if n.startswith('Proofs.') else n


# The kinds of the "By name" sentence, in its order: (group of BY_NAME, rule on the name without `Proofs.`).
KINDS = [
    ('exact', lambda n: n.endswith('_exact')),
    ('exact_one_shot', lambda n: n.endswith('_exact') and 'prepared' not in n),
    ('exact_prepared', lambda n: n.endswith('_exact') and 'prepared' in n),
    ('div_iff', lambda n: n.endswith('_div_iff')),
    ('partial', lambda n: n.endswith('_partial')),
    ('prepared', lambda n: 'prepared' in n),
    ('correct', lambda n: 'correct' in n),
    ('Corr', lambda n: n.startswith('Corr.')),
    ('optional_checks', lambda n: any(k in n for k in ('well_formed', 'WellFormed', 'SkWF', 'pk_from_sk', 'pk_check',
                                                       'skConsistent'))),
]
BY_NAME = re.compile(
    r'By name, the (?P<total>\d+) include (?P<exact>\d+) `\*_exact` \((?P<exact_one_shot>\d+) for the one-shot functions, '
    r'(?P<exact_prepared>\d+) for prepared keys\), (?P<div_iff>\d+) `\*_div_iff`, (?P<partial>\d+) `\*_partial`, '
    r'(?P<prepared>\d+) containing `prepared`, (?P<correct>\d+) containing `correct`, (?P<Corr>\d+) `Corr\.\*` and '
    r'(?P<optional_checks>\d+) naming one of the two optional checks of 1\.4, that is containing `well_formed`, `WellFormed`, '
    r'`SkWF`, `pk_from_sk`, `pk_check` or `skConsistent`')
SECTIONS = re.compile(r'the `Proofs\.SkWellFormed` and `Proofs\.PkFromSk` sections of the list hold (\d+) names')
SECTION_MODULES = ('Proofs.SkWellFormed', 'Proofs.PkFromSk')


def section_sizes(path):
    """{module of an `import` line: number of names after it, up to the next import} for the theorem list PATH."""
    out, cur = {}, None
    for l in Path(path).read_text(encoding='utf-8').splitlines():
        l = l.strip()
        if l.startswith('import '):
            cur = l.split()[1]
            out.setdefault(cur, 0)
        elif l and not l.startswith('#'):
            out[cur] = out.get(cur, 0) + 1
    return out


README_STATES = re.compile(r'The README states (\d+) and (\d+) \((\d+) \+ (\d+)\)')


def section1(text):
    """Section 1 of docs/assurance.md with line breaks folded into spaces, or None."""
    m = re.search(r'^## 1\. What is proved\n(.*?)^## 2\.', text, re.S | re.M)
    return re.sub(r'\s+', ' ', m.group(1)) if m else None


def check_assurance(text, sizes, headline, n_sections):
    """Errors for section 1 of TEXT; SIZES maps each of LISTS to its number of names, HEADLINE is the headline list and
    N_SECTIONS the number of its names under the imports of SECTION_MODULES."""
    sec = section1(text)
    if sec is None:
        return ['docs/assurance.md has no section "## 1. What is proved" followed by "## 2.": update this script']
    errs = []
    for lst in LISTS:
        rows = re.findall(r'\| `' + re.escape(lst) + r'` \| (\d+) \|', sec)
        if len(rows) != 1:
            errs.append(f'the table of section 1 has {len(rows)} rows for `{lst}` (expected 1)')
        elif int(rows[0]) != sizes[lst]:
            errs.append(f'the table says `{lst}` has {rows[0]} names; it has {sizes[lst]}')
    m = README_STATES.search(sec)
    want = (sizes[LISTS[0]], sizes[LISTS[2]] + sizes[LISTS[1]], sizes[LISTS[2]], sizes[LISTS[1]])
    if not m:
        errs.append('section 1 no longer has the sentence "The README states N and M (A + B)": update this script')
    elif tuple(map(int, m.groups())) != want:
        errs.append(f'section 1 says "The README states {m.group(1)} and {m.group(2)} ({m.group(3)} + {m.group(4)})"; '
                    f'the lists give {want[0]} and {want[1]} ({want[2]} + {want[3]})')
    m = BY_NAME.search(sec)
    if not m:
        errs.append('section 1 no longer has the sentence "By name, the N include ..." in the form this script reads: update '
                    'KINDS and BY_NAME with it')
        return errs
    s = SECTIONS.search(sec)
    if not s:
        errs.append('section 1 no longer says how many names "the `Proofs.SkWellFormed` and `Proofs.PkFromSk` sections of the '
                    'list hold": update SECTIONS with it')
    elif int(s.group(1)) != n_sections:
        errs.append(f'section 1 says the SkWellFormed and PkFromSk sections hold {s.group(1)} names; they hold {n_sections}')
    short = [_short(n) for n in headline]
    if int(m.group('total')) != len(short):
        errs.append(f'section 1 says "By name, the {m.group("total")} include"; the headline list has {len(short)}')
    for kind, rule in KINDS:
        got, n = int(m.group(kind)), sum(1 for x in short if rule(x))
        if got != n:
            errs.append(f'section 1 says {got} headline names of the kind "{kind}"; the list has {n}')
    return errs


def assurance_self_test():
    sizes = {LISTS[0]: 4, LISTS[1]: 1, LISTS[2]: 2, LISTS[3]: 3, LISTS[4]: 5, LISTS[5]: 7}
    headline = ['Proofs.verify_44_exact', 'Proofs.verify_prepared_44_exact', 'Proofs.Corr.x_correct', 'Proofs.pk_from_sk_44_div_iff']
    table = ''.join(f'| `{l}` | {n} | x | y |\n' for l, n in sizes.items())
    good = ('## 1. What is proved\n\n| List | Names |\n|---|---|\n' + table + '\nThe README states 4 and 3 (2 + 1); x. By name, the 4\n'
            'include 2 `*_exact` (1 for the one-shot functions, 1 for prepared keys), 1 `*_div_iff`, 0 `*_partial`, 1 containing\n'
            '`prepared`, 1 containing `correct`, 1 `Corr.*` and 1 naming one of the two optional checks of 1.4, that is\n'
            'containing `well_formed`, `WellFormed`, `SkWF`, `pk_from_sk`, `pk_check` or `skConsistent` (the\n'
            '`Proofs.SkWellFormed` and `Proofs.PkFromSk` sections of the list hold 2 names).\n'
            '## 2. Pins\n')
    errs = []
    if check_assurance(good, sizes, headline, 2):
        errs.append(f'assurance self-test: a matching section was rejected: {check_assurance(good, sizes, headline, 2)}')
    stale = [('a stale table row', good.replace('| `lean/witness-theorems.txt` | 3 |', '| `lean/witness-theorems.txt` | 4 |')),
             ('a missing table row', good.replace('| `xspec/headline-theorems.txt` | 5 | x | y |\n', '')),
             ('a stale zeroize row', good.replace('| `lean/headline-theorems-zeroize.txt` | 7 |', '| `lean/headline-theorems-zeroize.txt` | 6 |')),
             ('a missing zeroize row', good.replace('| `lean/headline-theorems-zeroize.txt` | 7 | x | y |\n', '')),
             ('a stale README sentence', good.replace('states 4 and 3 (2 + 1)', 'states 4 and 4 (3 + 1)')),
             ('a stale total', good.replace('By name, the 4\ninclude', 'By name, the 5\ninclude')),
             ('a stale kind count', good.replace('1 `*_div_iff`', '2 `*_div_iff`')),
             ('a stale split of `*_exact`', good.replace('1 for the one-shot', '2 for the one-shot')),
             ('a stale last kind', good.replace('1 naming one of', '2 naming one of')),
             ('a narrowed last kind', good.replace('`pk_check` or `skConsistent`', '`pk_check`')),
             ('a reworded sentence', good.replace('By name', 'By their names')),
             ('a stale section count', good.replace('hold 2 names', 'hold 3 names')),
             ('no section 1', good.replace('## 1. What is proved', '## 1. Proofs'))]
    for name, text in stale:
        if not check_assurance(text, sizes, headline, 2):
            errs.append(f'assurance self-test: {name} was accepted')
    return errs


def main_assurance(argv):
    errs = assurance_self_test()
    if '--self-test' in argv:
        print('\n'.join(errs) or 'ASSURANCE COUNTS SELF-TEST OK')
        return 1 if errs else 0
    repo = Path(__file__).resolve().parent.parent
    sizes = {l: len(names(repo / l)) for l in LISTS}
    headline = names(repo / LISTS[0])
    secs = section_sizes(repo / LISTS[0])
    n_sections = sum(secs.get(m, 0) for m in SECTION_MODULES)
    errs += check_assurance((repo / 'docs/assurance.md').read_text(encoding='utf-8'), sizes, headline, n_sections)
    for e in errs:
        print(f'ASSURANCE COUNTS FAIL: {e}')
    if errs:
        return 1
    print(f'ASSURANCE COUNTS OK: the table ({", ".join(f"{sizes[l]}" for l in LISTS)}), the README sentence and '
          f'{len(KINDS)} per-kind counts of the {len(headline)} headline names and the {n_sections} names of the SkWellFormed and '
          'PkFromSk sections match the lists (self-test passed)')
    return 0


def main(argv):
    if '--assurance' in argv:
        return main_assurance(argv)
    errs = self_test()
    if '--self-test' in argv:
        print('\n'.join(errs) or 'check-readme-counts self-test OK')
        return 1 if errs else 0
    if errs:
        print('\n'.join(errs), file=sys.stderr)
        return 1
    repo = Path(__file__).resolve().parent.parent
    nh = len(names(repo / 'lean/headline-theorems.txt'))
    nm = len(names(repo / 'lean/fast-verify-theorems.txt')) + len(names(repo / 'lean/keccak4-theorems.txt'))
    errs = check((repo / 'README.md').read_text(encoding='utf-8'), nh, nm)
    for e in errs:
        print(f'README COUNTS FAIL: {e}', file=sys.stderr)
    if errs:
        return 1
    print(f'README counts OK: {nh} headline theorems, {nm} more (fast-verify + keccak4)')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
