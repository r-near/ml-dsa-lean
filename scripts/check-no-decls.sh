#!/usr/bin/env bash
# Fails if any `axiom`, `opaque`, `sorry`, `admit`, `native_decide`, `implemented_by` or `extern` exists anywhere in lean/Impl,
# lean/Spec or lean/Proofs, in the zeroize build's lean/ImplZ and lean/ProofsZ, or in their root modules (lean/Impl.lean,
# lean/Spec.lean, lean/Proofs.lean, lean/ImplZ.lean, lean/ProofsZ.lean), or any construct that could add a declaration the
# kernel never checked. The axiom gate (check-axioms.sh) looks only at the dependencies of the
# declarations it is told about; this step looks at everything the five directories and their roots declare, in two
# independent ways:
#   * text (parse scan): scripts/lean/ParseScan.lean parses every .lean file of the five directories and the roots, built or
#     not (the unbuilt Proofs.TopWitness* included), with Lean's own parser, and checks the syntax trees against allowlists of
#     command kinds, attributes and `set_option` names, and against forbidden syntax (`sorry`, `admit`, `native_decide`,
#     `run_tac`, `#eval`, `elab`, `macro`, `syntax`, `export`, `partial`, `unsafe`, ...) and identifiers (`sorryAx`,
#     `admitGoal`, `addDeclCore`, `setEnv`, `skipKernelTC`, ...). A parse error fails. This is the only check that sees the
#     kernel-bypass constructs (`set_option debug.skipKernelTC`, meta code adding unchecked declarations): the environment
#     they produce looks clean to the Lean half and to the axiom gate. Reviewed exceptions: scripts/lean/parse-exceptions/
#     (exact command text; a stale one fails);
#   * Lean (environment scan): scripts/lean/NoDecls.lean imports every module of the five directories and their roots and
#     walks the environment's constants for the modules it imports (axiomInfo, opaqueInfo, implemented_by, extern, direct use
#     of a non-standard axiom, and the transitive closure's axioms). It selects by module, not by constant name.
# scripts/no_decls_text.py (a regex scan, comments and strings removed) is the Lean-free pre-filter: `--prefilter` runs it alone
# (scripts/ci.sh's repo checks, where no Lean build exists). It is not part of the default run, which has the parse scan.
# Scope. A source file with no built .olean cannot be scanned by the Lean half. Every module of the five directories and
# the roots must be built, with these exceptions, which are named in the output and left to the parse scan:
#   * the TopWitness* modules: built only by scripts/witness-check.sh, which runs this script after building them (with
#     --all-built when it built every set, in the default mode for a one-set run, where the other sets' modules stay
#     excused), so there the environment scan covers the modules it built;
#   * Proofs.Vacuity.PreparedKeys (tens of minutes of kernel evaluation): built only by the weekly vacuity run, which runs
#     this script with --vacuity-built after building the three Proofs.Vacuity modules. The other two, Proofs.Vacuity.Outcomes
#     and Proofs.Vacuity.MixedBounds, are built by scripts/lean-check.sh and scripts/witness-check.sh (through
#     scripts/vacuity-witness-files.sh) before they run this script, so its environment scan covers them;
#   * Impl.FunsExternal_Template while it is byte-identical to FunsExternal (nothing imports the template), and the same for
#     ImplZ.
# So each excused module gets the environment scan in the job that builds it, and the parse scan covers all of them. Which of
# them a run excuses (one pattern per mode, UNBUILT_OK below; the Vacuity modules are named one by one, so a new file under
# Proofs/Vacuity/ is excused by no mode until it is added here, and the self-test checks each pattern against named modules):
#   default          (scripts/lean-check.sh)    the TopWitness* modules and Proofs.Vacuity.PreparedKeys;
#   --all-built      (scripts/witness-check.sh) only the three named Proofs.Vacuity modules, which that job need not build;
#   --vacuity-built  (the weekly vacuity run)   only the TopWitness* modules.
# Any other module without a built .olean (a file nobody imports, such as a stray Proofs/Unbuilt.lean) is a failure: it
# would be skipped by the environment scan, so either import it from the root or delete it.
# Needs the Lean libraries built (scripts/lean-check.sh builds them first), except --prefilter.
# Usage: scripts/check-no-decls.sh [--all-built|--vacuity-built] [--env-only|--text-only|--prefilter]
#        scripts/check-no-decls.sh --self-test    injects declarations into a scanned directory and builds a fixture tree with a
#                                                 compiled root module holding an axiom and an unbuilt module holding a
#                                                 `partial def` (each must fail the environment scan), then runs ONE parse
#                                                 scan over the real tree (must be clean), that fixture tree, the audit's hole
#                                                 files (scripts/lean/parse-fixtures/), and no_decls_text.py's self-test
#                                                 cases, each with its expected finding; and each mode's excusal
#                                                 pattern against named modules it must and must not excuse
# The last line is `NO-DECLS GATE OK` (or `no-decls self-test OK: ...`) only on success.
set -uo pipefail
SCRIPTS="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPTS/../lean" || exit 1
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p .lake
DIRS=(Impl Spec Proofs ImplZ ProofsZ)
# Modules that may stay unbuilt (named in the output, parse scan only); everything else must have an .olean. One pattern per
# mode (see the header); the Vacuity modules are listed by name.
OK_DEFAULT='^Proofs\.(TopWitness|Vacuity\.PreparedKeys$)'
OK_ALL_BUILT='^Proofs\.Vacuity\.(Outcomes|MixedBounds|PreparedKeys)$'
OK_VACUITY_BUILT='^Proofs\.TopWitness'
UNBUILT_OK="$OK_DEFAULT"
EXCEPTIONS="$SCRIPTS/lean/parse-exceptions/exceptions.tsv"
FIXTURES="$SCRIPTS/lean/parse-fixtures"
BASE=.
MODE=all
for a in "$@"; do
  case "$a" in
    --all-built) UNBUILT_OK="$OK_ALL_BUILT" ;;
    --vacuity-built) UNBUILT_OK="$OK_VACUITY_BUILT" ;;
    --env-only) MODE=env ;;
    --text-only) MODE=text ;;
    --prefilter) MODE=prefilter ;;
    --self-test) MODE=self-test ;;
    *) echo "usage: $0 [--all-built|--vacuity-built] [--env-only|--text-only|--prefilter|--self-test]" >&2; exit 2 ;;
  esac
done

# Modules of the five directories (every .lean file) and their root modules (Impl.lean, ..., ProofsZ.lean), as Lean
# names. BASE is the directory that holds them (lean/, or a fixture tree in the self-test).
modules() {
  for d in "${DIRS[@]}"; do
    (cd "$BASE" && { [ -f "$d.lean" ] && echo "$d.lean"; find "$d" -name '*.lean' | sort; })
  done | sed -e 's/\.lean$//' -e 's#/#.#g'
}

# source_files: the .lean files of the five directories and their roots under BASE (relative to lean/ for the real tree).
source_files() {
  local d
  for d in "${DIRS[@]}"; do
    [ -f "$BASE/$d.lean" ] && echo "$BASE/$d.lean"
    [ -d "$BASE/$d" ] && find "$BASE/$d" -name '*.lean' | sort
  done | sed 's#^\./##'
}

# env_scan: write the driver file, run it, print its output; returns 1 on a violation or a Lean error (and, with --all-built,
# on a module without a built .olean).
env_scan() {
  local drv=.lake/no-decls-check.lean out=.lake/no-decls-check.out m libdir built=() unbuilt=() excused=()
  libdir="${LIBDIR:-$PWD/.lake/build/lib/lean}"
  if [ ! -d "$libdir" ]; then echo "NODECLS FAIL (env): $libdir does not exist: build the Lean libraries first (scripts/lean-check.sh)"; return 1; fi
  for m in $(modules); do
    if [ -f "$libdir/$(echo "$m" | tr . /).olean" ]; then built+=("$m")
    # Impl/FunsExternal_Template.lean is the file Aeneas generates; extraction copies it to Impl/FunsExternal.lean, which is the
    # module Funs.lean imports. Nothing imports the template, so it has no .olean; while it is byte-identical to the scanned
    # FunsExternal it adds no constant the scan has not seen.
    elif [ "$m" = Impl.FunsExternal_Template ] && cmp -s "$BASE/Impl/FunsExternal.lean" "$BASE/Impl/FunsExternal_Template.lean"; then :
    elif [ "$m" = ImplZ.FunsExternal_Template ] && cmp -s "$BASE/ImplZ/FunsExternal.lean" "$BASE/ImplZ/FunsExternal_Template.lean"; then :
    elif [[ "$m" =~ $UNBUILT_OK ]]; then excused+=("$m")
    else unbuilt+=("$m"); fi
  done
  if [ "${#unbuilt[@]}" -gt 0 ]; then
    printf 'NODECLS FAIL (env): module %s has no built .olean and is not an allowed unbuilt module (import it from its root or delete it)\n' "${unbuilt[@]}"
    return 1
  fi
  if [ "${#excused[@]}" -gt 0 ]; then
    echo "note: ${#excused[@]} allowed unbuilt module(s) get the parse scan only here (TopWitness*: built and scanned by scripts/witness-check.sh; Proofs.Vacuity.*: by the weekly vacuity run with --vacuity-built, Outcomes and MixedBounds also by scripts/lean-check.sh): ${excused[*]}"
  fi
  rm -f "$out"
  { echo 'import Lean'; for m in "${built[@]}"; do echo "import $m"; done; cat "$SCRIPTS/lean/NoDecls.lean"; } > "$drv"
  if [ -n "${LIBDIR:-}" ]; then
    # Fixture tree (self-test): its modules must shadow the real ones of the same name, but `lake env` puts the workspace
    # first, so put the fixture library first on the search path and run `lean` directly.
    LEAN_PATH="$LIBDIR:$(lake env printenv LEAN_PATH)" timeout 1800 lean "$drv" > "$out" 2>&1
  else
    timeout 1800 lake env lean "$drv" > "$out" 2>&1
  fi
  local rc=$?
  cat "$out"
  [ "$rc" -eq 0 ] && grep -q '^NODECLS ENV OK' "$out"
}

# parse_scan FILELIST EXCEPTIONS OUT: one Lean process that parses every file of FILELIST in an environment of every built
# module of lean/ (the real tree, so every notation and tactic the sources use is known). Leaves its output in OUT; returns
# Lean's exit status.
parse_scan() {
  local list="$1" exc="$2" out="$3" drv=.lake/parse-scan-driver.lean libdir="$PWD/.lake/build/lib/lean" m
  rm -f "$out" "$drv"
  [ -d "$libdir" ] || { echo "PARSESCAN FAIL: $libdir does not exist: build the Lean libraries first (scripts/lean-check.sh)" > "$out"; return 1; }
  { echo 'import Lean'
    for m in $(BASE=. modules); do [ -f "$libdir/$(echo "$m" | tr . /).olean" ] && echo "import $m"; done
    cat "$SCRIPTS/lean/ParseScan.lean"
    echo "#eval ParseScan.run \"$list\" \"$exc\" false"; } > "$drv"
  timeout 1800 lake env lean "$drv" > "$out" 2>&1
}

# text_scan: the parse scan of every source file under BASE, with the reviewed exceptions.
text_scan() {
  local list=.lake/parse-scan-files.txt out=.lake/parse-scan.out rc
  source_files > "$list"
  [ -s "$list" ] || { echo "PARSESCAN FAIL: no .lean files under $BASE"; return 1; }
  parse_scan "$PWD/$list" "$EXCEPTIONS" "$out"; rc=$?
  grep -v '^PARSESCAN FILE ' "$out"
  [ "$rc" -eq 0 ] && [ "$(tail -n1 "$out")" = "PARSESCAN OK" ] && ! grep -qE '(^|[^a-z])error:' "$out"
}

prefilter() {
  local args=() d
  for d in "${DIRS[@]}"; do args+=("$BASE/$d"); [ -f "$BASE/$d.lean" ] && args+=("$BASE/$d.lean"); done
  python3 -I "$SCRIPTS/no_decls_text.py" "${args[@]}"
}

if [ "$MODE" = prefilter ]; then
  prefilter && python3 -I "$SCRIPTS/no_decls_text.py" --self-test && { echo "NO-DECLS PREFILTER OK (regex scan only; the parse scan and the environment scan run in scripts/lean-check.sh)"; exit 0; }
  echo "NO-DECLS PREFILTER FAIL"; exit 1
fi

if [ "$MODE" = self-test ]; then
  python3 -I "$SCRIPTS/no_decls_text.py" --self-test || exit 1
  # Inject a module into a scanned directory, compile it to an .olean in the build directory, and expect the environment scan
  # to fail on it; the same text is in the parse-scan fixture tree below.
  libdir="$PWD/.lake/build/lib/lean"
  [ -d "$libdir" ] || { echo "SELF-TEST FAIL: $libdir does not exist"; exit 1; }
  inj=Impl/ZZNoDeclsInjected.lean
  olean="$libdir/Impl/ZZNoDeclsInjected.olean"
  fx="$(mktemp -d)"
  cleanup() { rm -f "$inj" "$olean" "${olean%.olean}.ilean" "${olean%.olean}.trace" ".lake/no-decls-selftest.out"; rm -rf "$fx"; }
  trap cleanup EXIT
  INJECTED='import Lean
axiom zzInjectedAxiom : False
opaque zzInjectedOpaque : Nat
def zzImplTarget : Nat := 1
@[implemented_by zzImplTarget] def zzInjectedImpl : Nat := 2
@[extern "zz_c"] def zzInjectedExtern : Nat := 3
theorem zzInjectedSorry : 1 = 2 := sorry
theorem zzInjectedNative : 2 + 2 = 4 := by native_decide'
  printf '%s\n' "$INJECTED" > "$inj"
  lake env lean -o "$olean" "$inj" > .lake/no-decls-selftest.out 2>&1 || { cat .lake/no-decls-selftest.out; echo "SELF-TEST FAIL: could not compile the injected module"; exit 1; }
  rc=0
  out="$(env_scan 2>&1)" && { echo "$out"; echo "SELF-TEST FAIL: the Lean scan passed with injected declarations"; rc=1; }
  for want in "axiom zzInjectedAxiom" "opaque zzInjectedOpaque" "implemented_by on zzInjectedImpl" "extern/export on zzInjectedExtern" \
              "zzInjectedSorry uses axiom sorryAx" "zzInjectedNative uses axiom"; do
    echo "$out" | grep -qF "NODECLS FAIL (env): $want" || { echo "SELF-TEST FAIL: the Lean scan did not report: $want"; rc=1; }
  done
  rm -f "$inj" "$olean" "${olean%.olean}.ilean" "${olean%.olean}.trace"
  # The two coverage holes of the environment scan, on a fixture tree (never the real roots): a compiled root module
  # Proofs.lean that holds an axiom, and a module that nothing imports (so it has no .olean) holding a `partial def`.
  mkdir -p "$fx/env/Impl" "$fx/env/Spec" "$fx/env/Proofs" "$fx/env/ImplZ" "$fx/env/ProofsZ" "$fx/env/lib"
  echo 'def zzImplRoot := 1' > "$fx/env/Impl.lean"; echo 'def zzSpecRoot := 1' > "$fx/env/Spec.lean"
  printf 'axiom zzRootAxiom : False\ndef zzProofsRoot := 1\n' > "$fx/env/Proofs.lean"
  echo 'def zzImplZRoot := 1' > "$fx/env/ImplZ.lean"
  printf 'axiom zzZRootAxiom : False\ndef zzProofsZRoot := 1\n' > "$fx/env/ProofsZ.lean"
  echo 'partial def zzUnbuilt (n : Nat) : Nat := zzUnbuilt n' > "$fx/env/Proofs/Unbuilt.lean"
  # The parse-scan fixture tree: the same root and unbuilt modules, plus the injected module's text.
  cp -R "$fx/env" "$fx/text"; rm -rf "$fx/text/lib"; printf '%s\n' "$INJECTED" > "$fx/text/Impl/ZZNoDeclsInjected.lean"
  for r in Impl Spec Proofs ImplZ ProofsZ; do
    lake env lean -R "$fx/env" -o "$fx/env/lib/$r.olean" "$fx/env/$r.lean" > .lake/no-decls-selftest.out 2>&1 || { cat .lake/no-decls-selftest.out; echo "SELF-TEST FAIL: could not compile the fixture root $r"; exit 1; }
  done
  (
    BASE="$fx/env"; LIBDIR="$fx/env/lib"
    r=0
    [ "$(modules | tr '\n' ' ')" = "Impl Spec Proofs Proofs.Unbuilt ImplZ ProofsZ " ] || { echo "SELF-TEST FAIL: the module inventory of the fixture is: $(modules | tr '\n' ' ')"; r=1; }
    out="$(env_scan 2>&1)" && { echo "$out"; echo "SELF-TEST FAIL: the Lean scan passed a fixture with an axiom in a compiled root module and an unbuilt module"; r=1; }
    echo "$out" | grep -qF "NODECLS FAIL (env): module Proofs.Unbuilt has no built .olean and is not an allowed unbuilt module" || { echo "SELF-TEST FAIL: the unbuilt module was not reported"; r=1; }
    # Without the unbuilt module the Lean scan must find the axiom in the root.
    rm "$fx/env/Proofs/Unbuilt.lean"
    out="$(env_scan 2>&1)" && { echo "$out"; echo "SELF-TEST FAIL: the Lean scan passed an axiom in a compiled root module"; r=1; }
    echo "$out" | grep -qF "NODECLS FAIL (env): axiom zzRootAxiom (module Proofs)" || { echo "SELF-TEST FAIL: the axiom in the root module was not reported: $out"; r=1; }
    echo "$out" | grep -qF "NODECLS FAIL (env): axiom zzZRootAxiom (module ProofsZ)" || { echo "SELF-TEST FAIL: the axiom in the zeroize root module was not reported: $out"; r=1; }
    exit "$r"
  ) || rc=1
  # ONE parse scan over: the real tree (every file clean, every reviewed exception used), the fixture tree (its file list comes
  # from the same source_files the gate uses, so the roots and the unbuilt module must be in it), the hole fixtures, and the
  # 26 bad and 8 clean cases of no_decls_text.py, each with its expectation.
  mkdir -p "$fx/cases" "$fx/exc"
  python3 -I - "$SCRIPTS" "$fx" "$FIXTURES" "$EXCEPTIONS" "$PWD" <<'PY' || exit 1
import shutil, subprocess, sys
from pathlib import Path
scripts, fx, fixtures, exceptions, lean = (Path(a) for a in sys.argv[1:])
sys.path.insert(0, str(scripts))
import no_decls_text as t
# The finding each bad case of no_decls_text.py must produce in the parse scan (a new case without an entry fails here).
NEEDLE = {
    'axiom': 'Command.axiom', 'private axiom': 'Command.axiom', 'attributed axiom': 'Command.axiom',
    'opaque': 'Command.opaque', 'sorry': 'tacticSorry', 'admit': 'tacticAdmit', 'native_decide': 'nativeDecide',
    'decide +native': 'decide +native', 'implemented_by': 'attribute simple:implemented_by',
    'extern': 'attribute Lean.Parser.Attr.extern', 'partial def': 'modifier partial', 'private partial def': 'modifier partial',
    'attributed partial def': 'modifier partial', 'unsafe def': 'modifier unsafe', 'initialize': 'Command.initialize',
    'run_cmd': 'Lean.runCmd', 'addDecl': 'identifier Lean.addDecl',
    'axiom after a char literal quote': 'Command.axiom', 'axiom after an escaped char literal': 'Command.axiom',
    'axiom after a raw string with a quote': 'Command.axiom', 'axiom after an unclosed string': 'parse error',
    'axiom after an unclosed comment': 'parse error', 'axiom mid-line': 'Command.axiom', 'opaque mid-line': 'Command.opaque',
    'attribute command implemented_by': 'attribute simple:implemented_by',
    'attribute command extern': 'attribute Lean.Parser.Attr.extern',
}
missing = sorted(set(t.SELF_CASES) - set(NEEDLE))
if missing:
    print(f'SELF-TEST FAIL: no parse-scan needle for the no_decls_text.py case(s) {missing}')
    sys.exit(1)
expect = []   # (path, needle or '' for clean)
# The real tree: built before the fixtures, with the gate's own file list.
real = subprocess.run(['bash', '-c', f'cd {lean} && for d in Impl Spec Proofs ImplZ ProofsZ; do [ -f $d.lean ] && echo $d.lean; find $d -name "*.lean" | sort; done'],
                      capture_output=True, text=True, check=True).stdout.split()
expect += [(p, '') for p in real]
text = fx / 'text'
for rel, needle in [('Impl.lean', ''), ('Spec.lean', ''), ('Proofs.lean', 'Command.axiom'),
                    ('Proofs/Unbuilt.lean', 'modifier partial'), ('Impl/ZZNoDeclsInjected.lean', 'Command.axiom'),
                    ('Impl/ZZNoDeclsInjected.lean', 'Command.opaque'), ('Impl/ZZNoDeclsInjected.lean', 'simple:implemented_by'),
                    ('Impl/ZZNoDeclsInjected.lean', 'Attr.extern'), ('Impl/ZZNoDeclsInjected.lean', 'Term.sorry'),
                    ('Impl/ZZNoDeclsInjected.lean', 'nativeDecide'), ('ImplZ.lean', ''), ('ProofsZ.lean', 'Command.axiom')]:
    expect.append((str(text / rel), needle))
for i, (name, src) in enumerate(t.SELF_CASES.items()):
    p = fx / 'cases' / f'bad{i:02d}.lean'
    p.write_text(src, encoding='utf-8')
    expect.append((str(p), NEEDLE[name]))
for i, src in enumerate(t.SELF_CLEAN):
    p = fx / 'cases' / f'clean{i:02d}.lean'
    p.write_text(src, encoding='utf-8')
    expect.append((str(p), ''))
for line in (fixtures / 'expect.tsv').read_text(encoding='utf-8').splitlines():
    if line and not line.startswith('#'):
        f, _, needle = line.partition('\t')
        expect.append((str(fixtures / f), needle))
# Exceptions: the reviewed ones, plus a fixture exception that excuses a command and one that matches nothing (stale).
exc = fx / 'exc'
idx = []
for line in exceptions.read_text(encoding='utf-8').splitlines():
    if line and not line.startswith('#'):
        p, f = line.split('\t')
        shutil.copy(exceptions.parent / f, exc / f)
        idx.append(f'{p}\t{f}')
for name in ('x_excused', 'x_stale'):
    shutil.copy(fixtures / f'{name}.cmd', exc / f'{name}.cmd')
    idx.append(f'{fixtures / (name + ".lean")}\t{name}.cmd')
(exc / 'exceptions.tsv').write_text('\n'.join(idx) + '\n', encoding='utf-8')
files = list(dict.fromkeys(p for p, _ in expect))
(fx / 'files.txt').write_text('\n'.join(files) + '\n', encoding='utf-8')
import json
(fx / 'expect.json').write_text(json.dumps(expect), encoding='utf-8')
print(f'parse-scan self-test: {len(files)} files ({len(real)} of the real tree), {len(expect)} expectations')
PY
  # The fixture tree's file list must come out of source_files with the roots and the unbuilt module in it.
  got="$(BASE="$fx/text" source_files | sed "s#^$fx/text/##" | tr '\n' ' ')"
  [ "$got" = "Impl.lean Impl/ZZNoDeclsInjected.lean Spec.lean Proofs.lean Proofs/Unbuilt.lean ImplZ.lean ProofsZ.lean " ] || { echo "SELF-TEST FAIL: the parse-scan file list of the fixture tree is: $got"; rc=1; }
  parse_scan "$fx/files.txt" "$fx/exc/exceptions.tsv" "$fx/scan.out"
  python3 -I - "$fx/scan.out" "$fx/expect.json" "$fx/files.txt" <<'PY' || rc=1
import json, sys
out = open(sys.argv[1], encoding='utf-8').read().splitlines()
expect = json.load(open(sys.argv[2], encoding='utf-8'))
files = [l for l in open(sys.argv[3], encoding='utf-8').read().splitlines() if l]
findings, counts, errs = {}, {}, []
for l in out:
    if l.startswith('PARSESCAN FINDING '):
        body = l[len('PARSESCAN FINDING '):]
        f = next((p for p in sorted(files, key=len, reverse=True) if body.startswith(p + ':')), None)
        findings.setdefault(f, []).append(body)
    elif l.startswith('PARSESCAN FILE '):
        f, n = l[len('PARSESCAN FILE '):].rsplit(' ', 1)
        counts[f] = int(n)
summary = [l for l in out if l.startswith('parse scan: ')]
if not summary or not summary[-1].startswith(f'parse scan: {len(files)} files'):
    errs.append(f'the scan did not finish over all {len(files)} files (summary {summary[-1:]}); tail: {out[-5:]}')
if set(counts) != set(files):
    errs.append(f'files without a result line: {sorted(set(files) - set(counts))[:5]}')
if findings.get(None):
    errs.append(f'findings for no listed file: {findings[None][:3]}')
for f, needle in expect:
    got = findings.get(f, [])
    if needle == '' and got:
        errs.append(f'{f}: expected clean, got {got[:3]}')
    elif needle and not any(needle in g for g in got):
        errs.append(f'{f}: expected a finding containing {needle!r}, got {got[:3]}')
    elif needle and '/parse-fixtures/' in f:
        # The audit's hole and lead files: show the finding that now fails each one.
        print(f'parse-scan self-test: caught {f.rsplit("/", 1)[1]}: {next(g for g in got if needle in g).rsplit("/", 1)[1]}')
for e in errs:
    print(f'SELF-TEST FAIL (parse scan): {e}')
n_bad = sum(1 for f, n in expect if n)
print(f'parse-scan self-test: {len(files)} files in one process, {n_bad} expected findings, {len(errs)} problem(s)')
sys.exit(1 if errs else 0)
PY
  cleanup; trap - EXIT
  # Each mode's excusal pattern, against named modules: (pattern, label, modules it must excuse, modules it must not).
  pat_check() {
    local pat="$1" label="$2" yes="$3" no="$4" m
    for m in $yes; do [[ "$m" =~ $pat ]] || { echo "SELF-TEST FAIL ($label): $m is not excused"; rc=1; }; done
    for m in $no; do [[ "$m" =~ $pat ]] && { echo "SELF-TEST FAIL ($label): $m would be excused from the environment scan"; rc=1; }; done
    return 0
  }
  pat_check "$OK_DEFAULT" default "Proofs.TopWitnessCorrect Proofs.TopWitness65 Proofs.Vacuity.PreparedKeys" \
    "Proofs.Vacuity.Outcomes Proofs.Vacuity.MixedBounds Proofs.Vacuity.PreparedKeysX Proofs.Vacuity.New Proofs.Unbuilt Impl.Funs Spec.Sign ProofsZ.Eq ImplZ.Funs"
  pat_check "$OK_ALL_BUILT" --all-built "Proofs.Vacuity.Outcomes Proofs.Vacuity.MixedBounds Proofs.Vacuity.PreparedKeys" \
    "Proofs.TopWitnessCorrect Proofs.TopWitness65 Proofs.Vacuity.New Proofs.Vacuity.PreparedKeysX Proofs.Unbuilt Impl.Funs Spec.Sign ProofsZ.Eq"
  pat_check "$OK_VACUITY_BUILT" --vacuity-built "Proofs.TopWitnessCorrect Proofs.TopWitnessKA Proofs.TopWitness87" \
    "Proofs.Vacuity.Outcomes Proofs.Vacuity.MixedBounds Proofs.Vacuity.PreparedKeys Proofs.Unbuilt Impl.Funs Spec.Sign ProofsZ.Eq"
  [ "$rc" -eq 0 ] || exit 1
  echo "no-decls self-test OK: the Lean scan reported axiom, opaque, implemented_by, extern, sorry and native_decide in an injected Impl module and an axiom in a compiled root module (Proofs and ProofsZ), and refused an unbuilt module; one parse scan found the clean tree clean (every exception used) and each hole fixture, each no_decls_text.py bad case, the fixture root and unbuilt modules and a stale exception, and passed every clean case; and each mode (default, --all-built, --vacuity-built) excuses exactly its named modules"
  exit 0
fi

rc=0
if [ "$MODE" != env ]; then text_scan || { echo "PARSESCAN FAIL"; rc=1; }; fi
[ "$MODE" = text ] || env_scan || rc=1
if [ "$rc" -ne 0 ]; then echo "NO-DECLS GATE FAIL"; exit 1; fi
echo "NO-DECLS GATE OK"
