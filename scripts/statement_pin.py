#!/usr/bin/env python3
"""Digests of the dump that scripts/lean/StatementPin.lean writes, compared with (or written to) the committed pin file.
Called by scripts/statement-pin.sh; not a gate by itself.

Per theorem two sha256 digests:
  statement  the kernel type of the theorem (and its kind and universe parameters), nothing else;
  closure    the statement plus the digest of every Spec/Proofs/SpecTests/ProofsZ constant the type reaches through definitions
             (a changed `Spec.Verify` or `bytesA` moves it while the statement digest stays put).
and per closure constant one digest of its serialization (type, and value for a definition), so that a closure change
names the definitions that changed.

Pin file (lean/statement-pins.txt), one line each (its header comment still says Spec/Proofs/SpecTests: rewriting it would
change a line of the committed file; ProofsZ constants are pinned the same way):
  thm <name> <statement digest> <closure digest>
  def <constant> <digest>
Check mode fails on any difference, on a theorem missing from either side, on a malformed or truncated dump, and on a dump
whose theorems are not exactly the names the lists give (a dump left from an earlier run with other lists).

Usage: python3 -I statement_pin.py check  DUMP NAMES PINS STAMP CHANGED
       python3 -I statement_pin.py update DUMP NAMES PINS STAMP
       python3 -I statement_pin.py show   PPDUMP
check writes the names whose statement or closure changed to CHANGED (for the pretty-printing pass) and, only when every pin
matches, the sha256 of DUMP to STAMP (scripts/check-api-theorems.py reads the dump only together with that stamp). It prints
`STATEMENT PIN OK: ...` as its last line only on success.
"""
import hashlib
import re
import sys


def h(s):
    return hashlib.sha256(s.encode()).hexdigest()


def fail(msg):
    print(f'PIN FAIL: {msg}')
    raise SystemExit(1)


def load_dump(dump, names_file):
    """(theorems, constants): theorems maps name -> (statement digest, closure digest, closure names), constants maps
    name -> digest. Fails on a malformed or truncated dump, or one whose theorems are not NAMES_FILE's names."""
    consts, roots, trailer = {}, [], None
    with open(dump, encoding='utf-8') as f:
        lines = f.read().split('\n')
    if lines and lines[-1] == '':
        lines.pop()
    for i, line in enumerate(lines):
        fs = line.split('\t')
        if trailer is not None:
            fail(f'dump has lines after its trailer: {line[:120]!r}')
        if fs[0] == 'K' and len(fs) == 5:
            consts[fs[1]] = h('\t'.join(fs[1:]))
        elif fs[0] == 'R' and len(fs) == 8:
            roots.append(fs)
        elif fs[0] == 'I' and len(fs) == 2:
            pass
        elif fs[0] == 'Z' and len(fs) == 3:
            trailer = (int(fs[1]), int(fs[2]))
        else:
            fail(f'malformed dump line {i + 1}: {line[:120]!r}')
    if trailer is None:
        fail('the dump has no trailer line (truncated)')
    if trailer != (len(roots), len(consts)):
        fail(f'the dump trailer says {trailer} theorems/constants, the dump has {(len(roots), len(consts))}')
    with open(names_file, encoding='utf-8') as f:
        want = [l.strip() for l in f if l.strip()]
    got = [r[1] for r in roots]
    if sorted(got) != sorted(want) or len(set(want)) != len(want):
        dup = sorted({n for n in want if want.count(n) > 1})
        fail(f'the dump does not hold exactly the listed theorems (missing {sorted(set(want) - set(got))[:5]}, '
             f'extra {sorted(set(got) - set(want))[:5]}, listed twice {dup[:5]})')
    thms = {}
    for _, name, kind, lps, ser, clos, _uses, _concl in roots:
        stmt = h('\t'.join([kind, lps, ser]))
        names = [c for c in clos.split(',') if c]
        missing = [c for c in names if c not in consts]
        if missing:
            fail(f'{name}: closure constants missing from the dump: {missing[:5]}')
        closure = h(stmt + ''.join(f'\n{c} {consts[c]}' for c in sorted(names)))
        thms[name] = (stmt, closure, names)
    return thms, consts


def load_pins(path):
    thms, defs = {}, {}
    with open(path, encoding='utf-8') as f:
        for i, l in enumerate(f):
            if not l.strip() or l.startswith('#'):
                continue
            fs = l.split()
            if fs[0] == 'thm' and len(fs) == 4:
                thms[fs[1]] = (fs[2], fs[3])
            elif fs[0] == 'def' and len(fs) == 3:
                defs[fs[1]] = fs[2]
            else:
                fail(f'{path}:{i + 1}: malformed pin line {l.strip()[:120]!r}')
    if not thms:
        fail(f'{path} pins no theorem')
    return thms, defs


def write_stamp(dump, stamp):
    with open(dump, 'rb') as f:
        digest = hashlib.sha256(f.read()).hexdigest()
    with open(stamp, 'w', encoding='utf-8') as f:
        f.write(digest + '\n')


def cmd_update(dump, names, pins, stamp):
    thms, consts = load_dump(dump, names)
    used = sorted({c for v in thms.values() for c in v[2]})
    with open(pins, 'w', encoding='utf-8') as f:
        f.write('# Statement pins, written by `scripts/statement-pin.sh --update`; checked by scripts/statement-pin.sh.\n'
                '# thm <name> <sha256 of the kernel type> <sha256 of the type and every Spec/Proofs/SpecTests definition it reaches>\n'
                '# def <constant> <sha256 of its type and value>\n'
                '# A change here is a change of what a listed theorem states: review it like the theorem itself.\n')
        for n in sorted(thms):
            f.write(f'thm {n} {thms[n][0]} {thms[n][1]}\n')
        for c in used:
            f.write(f'def {c} {consts[c]}\n')
    write_stamp(dump, stamp)
    print(f'PIN UPDATED: {len(thms)} theorems and {len(used)} closure constants written to {pins}')


def cmd_check(dump, names, pins, stamp, changed_out):
    thms, consts = load_dump(dump, names)
    want, want_defs = load_pins(pins)
    bad, changed = [], []
    for n in sorted(set(want) | set(thms)):
        if n not in thms:
            bad.append(f'{n}: pinned but not in the theorem lists')
        elif n not in want:
            bad.append(f'{n}: in the theorem lists but not pinned')
            changed.append(n)
        elif thms[n][0] != want[n][0]:
            bad.append(f'{n}: STATEMENT changed')
            changed.append(n)
        elif thms[n][1] != want[n][1]:
            defs = [c for c in thms[n][2] if want_defs.get(c) != consts[c]]
            new = [c for c in defs if c not in want_defs]
            moved = [c for c in defs if c in want_defs]
            what = []
            if moved:
                what.append(f'changed: {", ".join(moved[:8])}{" ..." if len(moved) > 8 else ""}')
            if new:
                what.append(f'newly reached: {", ".join(new[:8])}{" ..." if len(new) > 8 else ""}')
            if not what:
                what.append('a definition it reached before is no longer reached')
            bad.append(f'{n}: a Spec/Proofs definition the statement uses changed ({"; ".join(what)})')
            changed.append(n)
    reached = {c for v in thms.values() for c in v[2]}
    gone = sorted(set(want_defs) - reached)
    if gone and not bad:
        bad.append(f'pinned definitions no longer reached by any statement: {", ".join(gone[:8])}')
    with open(changed_out, 'w', encoding='utf-8') as f:
        f.write(''.join(f'{n}\n' for n in changed))
    nclos = sum(len(v[2]) for v in thms.values())
    print(f'statement pins: {len(thms)} theorems checked, {len(reached)} closure constants, {nclos} closure references')
    for b in bad:
        print(f'PIN FAIL: {b}')
    if bad:
        return 1
    write_stamp(dump, stamp)
    print(f'STATEMENT PIN OK: {len(thms)} theorem statements and {len(reached)} Spec/Proofs definitions they reach match '
          f'{pins}')
    return 0


def cmd_show(ppdump):
    with open(ppdump, encoding='utf-8') as f:
        for line in f:
            fs = line.rstrip('\n').split('\t')
            if len(fs) != 3 or fs[0] != 'P':
                continue
            text = re.sub(r'\\(.)', lambda m: {'n': '\n', 't': '\t'}.get(m.group(1), m.group(1)), fs[2])
            print(f'--- new statement of {fs[1]}:')
            for l in text.split('\n'):
                print(f'    {l}')
    return 0


def main(argv):
    try:
        if len(argv) == 7 and argv[1] == 'check':
            return cmd_check(*argv[2:])
        if len(argv) == 6 and argv[1] == 'update':
            cmd_update(*argv[2:])
            return 0
        if len(argv) == 3 and argv[1] == 'show':
            return cmd_show(argv[2])
    except OSError as e:
        print(f'PIN FAIL: {e}')
        return 1
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
