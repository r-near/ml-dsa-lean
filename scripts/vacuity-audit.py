#!/usr/bin/env python3
"""Classify the output of scripts/vacuity-audit.sh (VAC / VACROOT JSON lines) for the vacuity audit
(bench/results/2026-12-08-vacuity-audit.md).

Usage: python3 -I scripts/vacuity-audit.py AUDIT_JSONL [--witnessed FILE] [--witness WITNESS_JSONL ...] [--detail]
       python3 -I scripts/vacuity-audit.py --gate AUDIT_JSONL [GATE OPTIONS]            (the PR gate; scripts/vacuity-gate.sh)
       python3 -I scripts/vacuity-audit.py --gate-self-test AUDIT_JSONL FIXTURE_JSONL [GATE OPTIONS]
       python3 -I scripts/vacuity-audit.py --witness-file FILE LOG RC [--manifest M] [--witnessed W]
                                                                                       (scripts/vacuity-witness-files.sh)
       python3 -I scripts/vacuity-audit.py --witness-file-self-test
       python3 -I scripts/vacuity-audit.py --weekly WITNESS_JSONL ... --expected-ok FILE (scripts/vacuity-weekly.sh)
       python3 -I scripts/vacuity-audit.py --weekly-self-test
GATE OPTIONS: --lean-dir DIR (where the list files are; default lean), --lists F ... (default the four lists),
  --allow FILE (scripts/vacuity-audit.trivial), --witnessed FILE, --expected-ok FILE, --fixture-list FILE,
  --witness-list FILE (default lean/witness-theorems.txt: the weekly kernel witnesses a --witnessed line may credit).

Statement classes (by the binder telescope of the statement, no unfolding):
  A   no hypothesis at all, top level or inside a conjunct of the conclusion;
  A*  no top-level hypothesis, but a conjunct of the conclusion is an implication (`*_exact`: `∀ F b, Spec… = some b → …`);
  B   every hypothesis is a precondition on inputs: a bound, length, canonical/`Repr*` relation, `Params.Std`/`StdParams`,
      `SignBuf` (the κ budget), a loop invariant;
  C   some hypothesis is about the result of another computation: an equation at type `Option _` or `RustM _`, `Exhausted`,
      `dspec`, `ShakeAbs`/`ShakeSqz` (the sponge state is the abstract sponge's), or another result-shaped predicate.
Evidence for a B/C statement:
  (a)  a kernel-checked witness: an automatic one (`VACWIT ok` in a --witness file from scripts/vacuity-audit.sh --witness),
       a premise-free theorem of the lists that states exactly its hypotheses (satisfiableBy), a name in --witnessed (one per
       line: `<theorem> <witness>`; lean/witness-theorems.txt and lean/Proofs/Vacuity/), or, for a theorem whose only
       hypothesis is `api.verifying_key_NN pk = ok vk` / `api.signing_key_NN sk = ok ssk`, lean/Proofs/Vacuity/PreparedKeys.lean;
  (b)  reached (constant walk of the proof terms) from a premise-free `*_exact` theorem and no hypothesis is a result equation:
       "reached, liveness not shown" (the walk cannot see a use on a dead branch);
  (c)  neither.
"""
import json
import os
import re
import sys
import tempfile
from collections import Counter, defaultdict

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# The default build's three lists and the zeroize build's (lean/ImplZ, lean/ProofsZ). A name in more than one list is analyzed
# once, under the first list that names it (scripts/vacuity-audit.lean, `listedNames`).
DEFAULT_LISTS = ["headline-theorems.txt", "fast-verify-theorems.txt", "keccak4-theorems.txt", "headline-theorems-zeroize.txt"]
# The conclusion flags the gate checks (scripts/vacuity-audit.lean), top level and per conjunct `conj<i>:<flag>`.
TOP_FLAGS = ("isTrue", "reflEq", "defeqHyp", "closesTrivial", "closesSimpAllOnly", "closesOmega")
CONJ_FLAGS = ("postTrivial", "postIgnoresResult")
# The prepared-key premise (lean/Proofs/Vacuity/PreparedKeys.lean), as the hypothesis prints; the namespace of `RustM.ok`
# depends on what the driver has open.
PREP = re.compile(r"^Impl\.api\.(verifying|signing)_key_(44|65|87) \S+ = (?:Aeneas\.Std\.)?RustM\.ok \S+$")

PARAMS = {"Proofs.Params.Std", "Proofs.Params.Valid", "Proofs.StdParams", "Proofs.StdGamma2", "Proofs.StdSig",
          "Proofs.Sign.SignBuf"}
INVARIANT = {"Proofs.LaneInv", "Proofs.GInv", "Proofs.GInv3", "Proofs.GoodA", "Proofs.Rows", "Proofs.LazyBounded",
             "Proofs.Canonical"}
RESULT_HEADS = {"Proofs.Sign.Exhausted", "Aeneas.Std.WP.dspec", "Aeneas.Std.WP.spec", "Proofs.ShakeAbs", "Proofs.ShakeSqz"}
BOUND_HEADS = {"LT.lt", "LE.le", "Ne", "Not", "GT.gt", "GE.ge"}


def hyp_shape(h):
    head, consts = h["head"], set(h["consts"])
    if h["resultEq"] or head in RESULT_HEADS:
        if any(c.startswith(("Impl.", "ImplZ.")) for c in consts) and not any(c.startswith("Spec.") for c in consts):
            return "result:rust"
        if head == "Proofs.Sign.Exhausted":
            return "result:exhausted"
        if head in ("Proofs.ShakeAbs", "Proofs.ShakeSqz"):
            return "result:sponge"
        return "result:spec"
    if head in PARAMS or consts & PARAMS:
        return "params"
    if head.startswith("Proofs.Repr"):
        return "repr"
    if head in INVARIANT:
        return "invariant"
    if head in BOUND_HEADS:
        return "bound"
    if head == "Eq":
        return "eq:value"   # an equation on values (lengths, `zp = z·2³²/q`, field relations), not at Option/RustM
    if head in ("And", "Or", "Exists", "Iff"):
        return "compound"
    return "other:" + head


def main():
    args = sys.argv[1:]
    detail = "--detail" in args
    witnessed = {}
    if "--witnessed" in args:
        for line in open(args[args.index("--witnessed") + 1]):
            line = line.split("#")[0].strip()
            if line:
                t, w = line.split(None, 1)
                witnessed.setdefault(t, []).append(w)
    auto = {}
    files = []
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--witnessed":
            i += 2
            continue
        if a == "--witness":
            i += 1
            while i < len(args) and not args[i].startswith("--"):
                for line in open(args[i]):
                    p = line.split(None, 3)
                    if len(p) >= 3 and p[0] == "VACWIT" and p[1] in ("ok", "fail", "crash"):
                        if auto.get(p[2], ("",))[0] == "ok":
                            continue
                        if p[1] == "crash" and p[2] in auto:
                            continue
                        auto[p[2]] = (p[1], p[3].strip() if len(p) > 3 else "")
                i += 1
            continue
        if not a.startswith("--"):
            files.append(a)
        i += 1
    path = files[0]
    prep = PREP
    rows, roots = [], {}
    for line in open(path):
        if line.startswith("VAC {"):
            rows.append(json.loads(line[4:]))
        elif line.startswith("VACROOT "):
            j = json.loads(line[8:])
            roots[j["root"]] = j["reaches"]
    exact = {r for r in roots if r.endswith("_exact")}
    lists = Counter(r["list"] for r in rows)
    out = defaultdict(list)
    shapes = Counter()
    shape_by_thm = {}
    triv = []
    for r in rows:
        n = r["name"]
        hs = [hyp_shape(h) for h in r["hyps"]]
        shape_by_thm[n] = hs
        for s in set(hs):
            shapes[s] += 1
        if not hs:
            cls = "A" if r["nInner"] == 0 else "A*"
        elif any(s.startswith("result") for s in hs):
            cls = "C"
        else:
            cls = "B"
        r["cls"] = cls
        c = r["concl"]
        flags = [k for k in ("isTrue", "reflEq", "defeqHyp", "closesTrivial", "closesSimpAllOnly", "closesOmega") if c[k]]
        flags += [f"conj{i}:{k}" for i, cj in enumerate(c["conjuncts"]) for k in ("postTrivial", "postIgnoresResult") if cj[k]]
        if c["partialForm"]:
            flags.append("partialForm(dspec)")
        r["flags"] = flags
        if flags and flags != ["partialForm(dspec)"]:
            triv.append((n, cls, flags))
        if cls in ("B", "C"):
            reached = [x for x in r["reachedBy"] if x in exact]
            hpp = [h["pp"] for h in r["hyps"]]
            if hpp and all(prep.match(h) for h in hpp):
                m = prep.match(hpp[0])
                witnessed.setdefault(n, []).append(f"Proofs.Vacuity.{m.group(1)}_key_{m.group(2)}_ok")
            r["auto"] = auto.get(n, ("none", ""))
            if r["satisfiableBy"] or n in witnessed or r["auto"][0] == "ok":
                ev = "a"
            elif reached and cls == "B":
                ev = "b"
            else:
                ev = "c"
            r["ev"] = ev
            r["reachedExact"] = reached
            out[(cls, ev)].append(r)
    print(f"statements: {len(rows)}  by list: {dict(lists)}")
    cls_count = Counter(r["cls"] for r in rows)
    print(f"classes: A (no hypothesis) {cls_count['A']}, A* (premise-free, implication conjuncts) {cls_count['A*']}, "
          f"B (input preconditions only) {cls_count['B']}, C (a hypothesis on another computation's result) {cls_count['C']}")
    for lst in sorted(lists):
        cc = Counter(r["cls"] for r in rows if r["list"] == lst)
        print(f"  {lst}: " + ", ".join(f"{k} {cc[k]}" for k in ("A", "A*", "B", "C")))
    print("hypothesis shapes (theorems with at least one):", dict(shapes.most_common()))
    for key in sorted(out):
        print(f"class {key[0]} evidence ({key[1]}): {len(out[key])}")
    print("conclusion flags (excluding dspec-only):")
    for n, cls, f in triv:
        print(f"  {n} [{cls}] {f}")
    print("partial-correctness (dspec) conclusions:", sum(1 for r in rows if r["concl"]["partialForm"]))
    if detail:
        for key in sorted(out):
            print(f"\n## class {key[0]} evidence {key[1]}")
            for r in out[key]:
                extra = r["satisfiableBy"] or witnessed.get(r["name"], []) or (["auto"] if r["auto"][0] == "ok" else []) \
                    or r["reachedExact"][:2]
                why = "" if key[1] == "a" else f"  auto={r['auto'][0]}: {r['auto'][1][:160]}"
                print(f"  {r['name']}  shapes={sorted(set(shape_by_thm[r['name']]))}  via={extra}{why}")
    if auto:
        a_ok = sum(1 for r in rows if r.get("auto", ("",))[0] == "ok")
        a_fail = sum(1 for r in rows if r.get("auto", ("",))[0] == "fail")
        a_crash = sum(1 for r in rows if r.get("auto", ("",))[0] == "crash")
        print(f"automatic witnesses: ok {a_ok}, fail {a_fail}, crash (memory) {a_crash}")
    json.dump({r["name"]: {k: r.get(k) for k in ("cls", "ev", "flags", "list", "reachedExact", "satisfiableBy", "auto")} |
               {"shapes": shape_by_thm[r["name"]], "hyps": [h["pp"] for h in r["hyps"]], "concl": r["concl"]["pp"]}
               for r in rows}, open(path + ".classified.json", "w"), indent=1)


# ---------------------------------------------------------------------------------------------------------------------
# The PR gate (scripts/vacuity-gate.sh): inventory and conclusion probes.

def read_list(path):
    """The names of a theorem list, parsed as scripts/vacuity-audit.lean's readList does (strip; skip empty, `#`, `import`)."""
    out = []
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#") or line.startswith("import "):
            continue
        out.append(line)
    return out


def read_allow(path):
    """scripts/vacuity-audit.trivial: `<name> <flag>[,<flag>...] <reason>`; `#` starts a comment line. Returns
    ({name: set(flags)}, [problems])."""
    allow, problems = {}, []
    for i, line in enumerate(open(path, encoding="utf-8"), 1):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        p = line.split(None, 2)
        if len(p) < 3 or not p[2].strip():
            problems.append(f"{os.path.basename(path)}:{i}: an entry needs a name, its flags and a one-line reason")
            continue
        if p[0] in allow:
            problems.append(f"{os.path.basename(path)}:{i}: {p[0]} is listed twice")
        allow[p[0]] = set(p[1].split(","))
    return allow, problems


def read_witnessed(path):
    witnessed = {}
    if path and os.path.exists(path):
        for line in open(path, encoding="utf-8"):
            line = line.split("#")[0].strip()
            if line:
                t, w = line.split(None, 1)
                witnessed.setdefault(t, []).append(w.strip())
    return witnessed


def read_names(path):
    if not path or not os.path.exists(path):
        return set()
    return {l.split("#")[0].strip() for l in open(path, encoding="utf-8") if l.split("#")[0].strip()}


def row_flags(r):
    c = r["concl"]
    flags = [k for k in TOP_FLAGS if c.get(k)]
    flags += [f"conj{i}:{k}" for i, cj in enumerate(c.get("conjuncts", [])) for k in CONJ_FLAGS if cj.get(k)]
    return flags





def gate(lines, list_paths, allow_path, witnessed_path=None, expected_ok_path=None, witness_list_path=None):
    """Returns (failures, warnings, summary). `lines` are the lines of scripts/vacuity-audit.sh's output. A weekly kernel
    witness (`Proofs.TopWitness*`) that `witnessed_path` credits must be named in `witness_list_path` (lean/witness-theorems.txt,
    whose names scripts/witness-check.sh builds and checks for standard axioms); the Proofs.Vacuity ones are checked by
    scripts/vacuity-witness-files.sh."""
    fail, warn = [], []
    entries = []
    for lp in list_paths:
        if not os.path.exists(lp):
            fail.append(f"list file {lp} not found")
            continue
        entries += [(n, os.path.basename(lp)) for n in read_list(lp)]
    want = {n for n, _ in entries}
    rows, done = [], None
    for line in lines:
        if line.startswith("VAC {"):
            rows.append(json.loads(line[4:]))
        elif line.startswith("VACERR "):
            fail.append(f"VACERR: {line[7:].strip()[:300]}")
        elif line.startswith("VACMISSING "):
            fail.append(f"VACMISSING: {line[11:].strip()} (a listed name the Lean environment does not have)")
        elif line.startswith("VACDONE "):
            done = int(line.split()[1])
    got = [r["name"] for r in rows]
    if done is None:
        fail.append("no VACDONE line: the Lean run did not finish")
    elif done != len(rows):
        fail.append(f"VACDONE says {done} statements but there are {len(rows)} VAC lines")
    # each distinct listed name exactly once (a name in two lists is analyzed under the first)
    if len(rows) != len(want) or len(set(got)) != len(got) or set(got) != want:
        fail.append(f"analyzed count {len(rows)} ({len(set(got))} distinct) differs from the lists: {len(entries)} entries, "
                    f"{len(want)} distinct names; not analyzed: {sorted(want - set(got))[:10]}, "
                    f"not listed: {sorted(set(got) - want)[:10]}")
    allow, problems = read_allow(allow_path)
    fail += problems
    flagged, timeouts = {}, {}
    for r in rows:
        if "timeouts" not in r:
            fail.append(f"{r['name']}: no `timeouts` field (output of an older scripts/vacuity-audit.lean)")
            continue
        f = row_flags(r)
        # Lean records `<probe>:timeout` / `<probe>:error`; the allowlist spells them `timeout:<probe>` / `error:<probe>`
        t = [f"{x.rsplit(':', 1)[1]}:{x.rsplit(':', 1)[0]}" for x in r["timeouts"]]
        if r.get("forcedTimeout"):
            t.append("timeout:forced")
        if f:
            flagged[r["name"]] = set(f)
        if t:
            timeouts[r["name"]] = set(t)
    for n in sorted(set(flagged) | set(timeouts)):
        raised = flagged.get(n, set()) | timeouts.get(n, set())
        new = raised - allow.get(n, set())
        for x in sorted(new):
            if x.startswith(("timeout:", "error:")):
                kind, probe_ = x.split(":", 1)
                fail.append(f"{n}: probe {probe_} ended in a {kind} (an unknown answer is not a pass; allowlist "
                            f"`{x}` in {os.path.basename(allow_path)} only with a reason)")
            else:
                fail.append(f"{n}: new conclusion flag {x} not in {os.path.basename(allow_path)}")
    for n, a in sorted(allow.items()):
        if n not in want:
            fail.append(f"stale allowlist entry {n}: not in the lists")
            continue
        raised = flagged.get(n, set()) | timeouts.get(n, set())
        for x in sorted(a - raised):
            fail.append(f"stale allowlist entry {n} {x}: the probes no longer raise it")
    # warnings: class C statements with no witness of any kind
    witnessed = read_witnessed(witnessed_path)
    if witness_list_path:
        weekly_names = set(read_list(witness_list_path)) if os.path.exists(witness_list_path) else set()
        for t, ws in sorted(witnessed.items()):
            for w in ws:
                if w.startswith("Proofs.TopWitness") and w not in weekly_names:
                    fail.append(f"{os.path.basename(witnessed_path)} credits {t} to {w}, which "
                                f"{os.path.basename(witness_list_path)} does not name (no weekly check covers it)")
    auto_ok = read_names(expected_ok_path)
    n_c, c_unw = 0, []
    for r in rows:
        hs = [hyp_shape(h) for h in r["hyps"]]
        if not any(s.startswith("result") for s in hs):
            continue
        n_c += 1
        hpp = [h["pp"] for h in r["hyps"]]
        prep = bool(hpp) and all(PREP.match(h) for h in hpp)
        if not (r.get("satisfiableBy") or r["name"] in witnessed or r["name"] in auto_ok or prep):
            c_unw.append(r["name"])
    for n in c_unw:
        warn.append(f"class C without a witness: {n}")
    for t in sorted(set(witnessed) - want):
        warn.append(f"{os.path.basename(witnessed_path)} names {t}, which is not in the lists")
    n_lists = len(list_paths)
    summary = (f"{len(rows)} statements ({len(want)} distinct names in {n_lists} lists), "
               f"{sum(len(v) for v in flagged.values())} conclusion flags on {len(flagged)} names, all allowlisted"
               f", {sum(len(v) for v in timeouts.values())} probe timeouts on {len(timeouts)} names, all allowlisted"
               f" ({len(allow)} entries in all); "
               f"{len(c_unw)} of {n_c} class C statements without a witness (warnings)")
    return fail, warn, summary


def gate_opts(args):
    def opt(k, d=None):
        return args[args.index(k) + 1] if k in args else d
    lean_dir = opt("--lean-dir", "lean")
    lists = [os.path.join(lean_dir, l) for l in DEFAULT_LISTS]
    if "--lists" in args:
        i = args.index("--lists") + 1
        lists = []
        while i < len(args) and not args[i].startswith("--"):
            lists.append(args[i] if os.path.isabs(args[i]) else os.path.join(lean_dir, args[i]))
            i += 1
    return dict(lists=lists, allow=opt("--allow", "scripts/vacuity-audit.trivial"),
                witnessed=opt("--witnessed", "scripts/vacuity-audit.witnessed"),
                expected_ok=opt("--expected-ok", "scripts/vacuity-expected-ok.txt"), fixture_list=opt("--fixture-list"),
                witness_list=opt("--witness-list", os.path.join(lean_dir, "witness-theorems.txt")))


def run_gate(args):
    o = gate_opts(args)
    fail, warn, summary = gate(open(args[1], encoding="utf-8").read().splitlines(), o["lists"], o["allow"], o["witnessed"],
                               o["expected_ok"], o["witness_list"])
    for w in warn:
        print(f"VACUITY GATE WARN: {w}")
    for f in fail:
        print(f"VACUITY GATE FAIL: {f}")
    if fail:
        print(f"VACUITY GATE FAIL: {len(fail)} problems")
        return 1
    print(f"VACUITY GATE OK: {summary}")
    return 0


def vac_name(line):
    """The statement name of a `VAC {json}` line (Lean's Json.compress sorts the keys, so `name` is not first)."""
    return json.loads(line[4:])["name"] if line.startswith("VAC {") else None


def run_gate_self_test(args):
    """Inject faults and check that each one fails the gate with its own reason; the clean run must pass. The fixture
    output comes from a Lean run of scripts/vacuity-audit.sh on scripts/vacuity-fixture.txt (two trivially true fixture
    theorems, a name that does not exist, and a real statement whose probes are forced to time out)."""
    o = gate_opts(args)
    clean = open(args[1], encoding="utf-8").read().splitlines()
    fix = open(args[2], encoding="utf-8").read().splitlines()
    fixrows = {json.loads(l[4:])["name"]: l for l in fix if l.startswith("VAC {")}
    bad = []

    def check(name, cond, what):
        if not cond:
            bad.append(f"{name}: {what}")

    # The Lean side of the fixture run: the probes flag the fixture theorems, the missing name and the forced timeout.
    tri = {n: set(row_flags(json.loads(l[4:]))) for n, l in fixrows.items()}
    check("fixture", {"defeqHyp", "closesTrivial"} <= tri.get("VacuityFixture.trivial_hyp", set()),
          f"Lean did not flag VacuityFixture.trivial_hyp: {tri.get('VacuityFixture.trivial_hyp')}")
    check("fixture", "isTrue" in tri.get("VacuityFixture.trivial_true", set()),
          f"Lean did not flag VacuityFixture.trivial_true: {tri.get('VacuityFixture.trivial_true')}")
    check("fixture", any(l.startswith("VACMISSING VacuityFixture.does_not_exist") for l in fix),
          "no VACMISSING line for VacuityFixture.does_not_exist")
    forced = [json.loads(l[4:]) for n, l in fixrows.items() if n == "Proofs.mul_shoup_spec"]
    check("fixture", bool(forced) and forced[0].get("forcedTimeout") and forced[0].get("timeouts"),
          f"the forced probes of Proofs.mul_shoup_spec did not time out: {forced[0].get('timeouts') if forced else None}")
    ran = [0]
    with tempfile.TemporaryDirectory() as tmp:
        def write(name, lines):
            path = os.path.join(tmp, name)
            with open(path, "w", encoding="utf-8") as f:
                f.write("\n".join(lines) + "\n")
            return path

        def case(name, lines, lists, allow, expect, witnessed=None):
            ran[0] += 1
            fail, _, _ = gate(lines, lists, allow, witnessed or o["witnessed"], o["expected_ok"], o["witness_list"])
            hit = [f for f in fail if expect in f]
            if not fail:
                bad.append(f"{name}: the gate passed")
            elif not hit:
                bad.append(f"{name}: the gate failed, but not with `{expect}`: {fail[:3]}")
            else:
                print(f"VACUITY SELF-TEST: {name}: the gate fails: {hit[0][:200]}")

        fail, _, summary = gate(clean, o["lists"], o["allow"], o["witnessed"], o["expected_ok"], o["witness_list"])
        if fail:
            bad.append(f"clean: the gate fails on the clean run: {fail[:3]}")
        else:
            print(f"VACUITY SELF-TEST: clean run passes: {summary}")
        done = [l for l in clean if l.startswith("VACDONE ")]
        body = [l for l in clean if not l.startswith("VACDONE ")]
        n = int(done[0].split()[1]) if done else 0

        def with_done(ls, k):
            return ls + [f"VACDONE {k}"]
        # 1. a trivially true theorem (through Lean): its VAC lines from the fixture run, and a fixture list naming it
        for t in ("VacuityFixture.trivial_hyp", "VacuityFixture.trivial_true"):
            if t in fixrows:
                lst = write(f"{t}.txt", [t])
                case(f"trivial fixture theorem {t}", with_done(body + [fixrows[t]], n + 1), o["lists"] + [lst], o["allow"],
                     f"{t}: new conclusion flag")
        # 2. a missing name (through Lean): the VACMISSING line, and the list naming it
        miss = [l for l in fix if l.startswith("VACMISSING ")]
        lst = write("missing.txt", ["VacuityFixture.does_not_exist"])
        case("missing name", with_done(body + miss, n), o["lists"] + [lst], o["allow"], "VACMISSING: VacuityFixture.does_not_exist")
        # 3. a forced probe timeout (through Lean): the clean line of Proofs.mul_shoup_spec replaced by the forced one
        if "Proofs.mul_shoup_spec" in fixrows:
            swapped = [fixrows["Proofs.mul_shoup_spec"] if vac_name(l) == "Proofs.mul_shoup_spec" else l for l in body]
            check("timeout", swapped != body, "no clean VAC line for Proofs.mul_shoup_spec to replace")
            case("forced probe timeout", with_done(swapped, n), o["lists"], o["allow"], "Proofs.mul_shoup_spec: probe ")
        # 4. stale allowlist entries: a name the probes do not flag, and a name not in the lists
        allow_txt = open(o["allow"], encoding="utf-8").read().splitlines()
        a1 = write("allow1.trivial", allow_txt + ["Proofs.ntt_correct closesOmega injected stale entry"])
        case("stale allowlist entry (not flagged)", clean, o["lists"], a1, "stale allowlist entry Proofs.ntt_correct")
        a2 = write("allow2.trivial", allow_txt + ["Proofs.no_such_theorem isTrue injected stale entry"])
        case("stale allowlist entry (not listed)", clean, o["lists"], a2, "stale allowlist entry Proofs.no_such_theorem")
        # 5. an allowlisted name that gains a flag it is not allowlisted for
        if any(vac_name(l) == "Proofs.k_le_8_44" for l in body):
            k = next(i for i, l in enumerate(body) if vac_name(l) == "Proofs.k_le_8_44")
            r = json.loads(body[k][4:])
            r["concl"]["isTrue"] = True
            gained = body[:k] + ["VAC " + json.dumps(r)] + body[k + 1:]
            case("allowlisted name with a new flag", with_done(gained, n), o["lists"], o["allow"],
                 "Proofs.k_le_8_44: new conclusion flag isTrue")
        # 6. the analyzed count: one statement dropped, and the Lean run cut short (no VACDONE)
        first_vac = next(i for i, l in enumerate(body) if l.startswith("VAC {"))
        dropped = body[:first_vac] + body[first_vac + 1:]
        case("analyzed count", with_done(dropped, n - 1), o["lists"], o["allow"], "analyzed count")
        case("no VACDONE", body, o["lists"], o["allow"], "no VACDONE")
        # 7. a VACERR line
        case("VACERR", clean + ["VACERR Proofs.ntt_correct injected error"], o["lists"], o["allow"], "VACERR: Proofs.ntt_correct")
        # 8. a weekly witness that lean/witness-theorems.txt does not name
        w1 = write("witnessed1", open(o["witnessed"], encoding="utf-8").read().splitlines()
                   + ["Proofs.verify_65_correct Proofs.TopWitness65.no_such_witness"])
        case("uncovered weekly witness", clean, o["lists"], o["allow"], "Proofs.TopWitness65.no_such_witness", witnessed=w1)
    if ran[0] != 11:
        bad.append(f"{ran[0]} fault cases ran, expected 11 (a fixture line or a clean line was not found)")
    if bad:
        for b in bad:
            print(f"VACUITY SELF-TEST FAIL: {b}")
        return 1
    print(f"VACUITY SELF-TEST OK: {ran[0]} injected faults each failed the gate with its own reason, and the clean run passed")
    return 0


# ---------------------------------------------------------------------------------------------------------------------
# Hand-written witness files (scripts/vacuity-witness-files.sh): the output of `lake build <module>`.

AX_LINE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
NOAX_LINE = re.compile(r"'([^']+)' does not depend on any axioms")


def check_witness_file(src_text, log_text, rc, expected, witnessed_names):
    """Problems with one file's run. `expected`: the declarations the manifest names for this file."""
    probs = []
    if rc != 0:
        probs.append(f"lake build exited {rc}" + (" (137: killed, probably out of memory)" if rc == 137 else ""))
    for l in log_text.splitlines():
        if re.search(r"(^|[^a-z])error:", l):
            probs.append(f"error line: {l.strip()[:200]}")
        if "declaration uses 'sorry'" in l:
            probs.append(f"sorry: {l.strip()[:200]}")
    printed = re.findall(r"^#print axioms +(\S+)", src_text, re.M)
    declared = set(re.findall(r"^(?:theorem|lemma|def|abbrev|instance) +(\S+)", src_text, re.M))
    axioms = {}
    for m in AX_LINE.finditer(log_text):
        axioms[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in NOAX_LINE.finditer(log_text):
        axioms[m.group(1)] = set()
    for d in expected:
        if d not in printed:
            probs.append(f"{d}: no `#print axioms {d}` in the file")
        if d.split(".")[-1] not in declared:
            probs.append(f"{d}: not declared in the file")
        if d not in axioms:
            probs.append(f"{d}: no `depends on axioms` line in the output")
    for d, ax in axioms.items():
        extra = ax - STD_AXIOMS
        if extra:
            probs.append(f"{d}: depends on {sorted(extra)} (only propext, Classical.choice, Quot.sound are allowed)")
    for d in printed:
        if d not in expected:
            probs.append(f"{d}: `#print axioms` in the file but not in the manifest")
    for w in witnessed_names:
        if w not in expected:
            probs.append(f"{w}: named in the witnessed map but not checked here (add it to the manifest)")
    return probs, len(axioms)


def read_manifest(path):
    m = defaultdict(list)
    for line in open(path, encoding="utf-8"):
        line = line.split("#")[0].strip()
        if line:
            f, d = line.split()
            m[f].append(d)
    return m


def run_witness_file(args):
    f, log, rc = args[1], args[2], int(args[3])
    man = args[args.index("--manifest") + 1] if "--manifest" in args else "scripts/vacuity-witness-files.txt"
    wit = args[args.index("--witnessed") + 1] if "--witnessed" in args else "scripts/vacuity-audit.witnessed"
    lean_dir = args[args.index("--lean-dir") + 1] if "--lean-dir" in args else "lean"
    manifest = read_manifest(man)
    expected = manifest.get(f, [])
    src = open(os.path.join(lean_dir, f), encoding="utf-8").read()
    if not expected:
        print(f"VACUITY WITNESS FILE FAIL: {f}: no declarations for it in {man}")
        return 1
    # Every Proofs.Vacuity witness the audit credits must be checked by some file of the manifest: otherwise deleting a
    # declaration, its `#print axioms` and its manifest line together would leave a stale credit in the witnessed map.
    in_manifest = {d for ds in manifest.values() for d in ds}
    stale = sorted({w for ws in read_witnessed(wit).values() for w in ws
                    if w.startswith("Proofs.Vacuity.") and w not in in_manifest})
    for w in stale:
        print(f"VACUITY WITNESS FILE FAIL: {os.path.basename(wit)} credits {w}, which no file of {os.path.basename(man)} checks")
    if stale:
        return 1
    # witnessed-map entries that point at a declaration of this file
    ns = set(re.findall(r"^namespace +(\S+)", src, re.M))
    declared = set(re.findall(r"^(?:theorem|lemma|def|abbrev) +(\S+)", src, re.M))
    wnames = sorted({w for ws in read_witnessed(wit).values() for w in ws
                     if any(w == f"{n}.{d}" for n in ns for d in declared)})
    probs, n = check_witness_file(src, open(log, encoding="utf-8", errors="replace").read(), rc, expected, wnames)
    for p in probs:
        print(f"VACUITY WITNESS FILE FAIL: {f}: {p}")
    if probs:
        return 1
    print(f"VACUITY WITNESS FILE OK: {f}: {len(expected)} declarations, each with only standard axioms "
          f"({len(wnames)} of them named in {os.path.basename(wit)})")
    return 0


def run_witness_file_self_test():
    src = "namespace P\ntheorem a : True := trivial\ntheorem b : True := trivial\nend P\n#print axioms P.a\n#print axioms P.b\n"
    good = ("'P.a' depends on axioms: [propext, Classical.choice, Quot.sound]\n'P.b' does not depend on any axioms\n")
    cases = [
        ("clean", src, good, 0, None),
        ("missing axioms line", src, good.splitlines()[0], 0, "P.b: no `depends on axioms` line"),
        ("sorryAx", src, good.replace("[propext,", "[sorryAx, propext,"), 0, "depends on ['sorryAx']"),
        ("nonstandard axiom", src, good.replace("Quot.sound]", "Quot.sound, P.ax]"), 0, "depends on ['P.ax']"),
        ("error line", src, good + "f.lean:3:0: error: unknown identifier\n", 1, "error line"),
        ("sorry warning", src, good + "f.lean:2:8: warning: declaration uses 'sorry'\n", 0, "sorry:"),
        ("deleted #print", src.replace("#print axioms P.b\n", ""), good.splitlines()[0], 0, "no `#print axioms P.b`"),
        ("exit 137", src, good, 137, "137"),
    ]
    bad = []
    for name, s, log, rc, expect in cases:
        probs, _ = check_witness_file(s, log, rc, ["P.a", "P.b"], ["P.a"])
        if expect is None:
            if probs:
                bad.append(f"{name}: clean case fails: {probs}")
        elif not any(expect in p for p in probs):
            bad.append(f"{name}: expected `{expect}`, got {probs}")
    for b in bad:
        print(f"VACUITY WITNESS FILE SELF-TEST FAIL: {b}")
    if bad:
        return 1
    print(f"VACUITY WITNESS FILE SELF-TEST OK: {len(cases) - 1} injected faults each failed, the clean case passed")
    return 0


# ---------------------------------------------------------------------------------------------------------------------
# The weekly witness check (scripts/vacuity-weekly.sh).

def weekly(shard_texts, expected_ok):
    """Returns (failures, notes, summary) for the `VACWIT` lines of the shards."""
    fail, notes = [], []
    status, n_ok_lines = {}, 0
    for k, text in enumerate(shard_texts):
        lines = text.splitlines()
        if not any(l.startswith("VACWITDONE ") for l in lines):
            fail.append(f"shard {k}: no VACWITDONE line (the run did not reach the end)")
        for l in lines:
            p = l.split(None, 3)
            if len(p) < 3 or p[0] != "VACWIT" or p[1] not in ("ok", "fail", "crash", "missing"):
                continue
            if p[1] == "missing":
                fail.append(f"VACWIT missing {p[2]}")
            if p[1] == "ok":
                n_ok_lines += 1
                rest = p[3] if len(p) > 3 else ""
                m = re.search(r"axioms=\[([^\]]*)\]", rest)
                ax = {a.strip() for a in m.group(1).split(",") if a.strip()} if m else None
                if ax is None:
                    fail.append(f"{p[2]}: ok line without an axioms list")
                elif ax - STD_AXIOMS:
                    fail.append(f"{p[2]}: ok with axioms {sorted(ax - STD_AXIOMS)}")
                if "sorryAx" in rest:
                    fail.append(f"{p[2]}: sorryAx on an ok line")
            prev = status.get(p[2])
            if prev == "ok":
                continue
            if p[1] == "crash" and prev is not None:
                continue
            status[p[2]] = p[1]
    ok = {n for n, s in status.items() if s == "ok"}
    for n in sorted(expected_ok - ok):
        fail.append(f"{n}: expected ok, got {status.get(n, 'no line')}")
    for n in sorted(ok - expected_ok):
        notes.append(f"newly ok (not in the expected-ok list; add it if it stays ok): {n}")
    counts = Counter(status.values())
    summary = (f"{len(expected_ok & ok)} of {len(expected_ok)} expected-ok statements ok with standard axioms; "
               f"{counts['ok']} ok, {counts['fail']} fail, {counts['crash']} crash over {len(status)} statements; "
               f"{len(ok - expected_ok)} newly ok")
    return fail, notes, summary


def run_weekly(args):
    files, i = [], 1
    while i < len(args) and not args[i].startswith("--"):
        files.append(args[i])
        i += 1
    exp = read_names(args[args.index("--expected-ok") + 1])
    if not exp:
        print("VACUITY WEEKLY FAIL: the expected-ok list is empty or missing")
        return 1
    fail, notes, summary = weekly([open(f, encoding="utf-8").read() for f in files], exp)
    for n in notes:
        print(f"VACUITY WEEKLY NOTE: {n}")
    for f in fail:
        print(f"VACUITY WEEKLY FAIL: {f}")
    if fail:
        print(f"VACUITY WEEKLY FAIL: {len(fail)} problems")
        return 1
    print(f"VACUITY WEEKLY WITNESSES OK: {summary}")
    return 0


def run_weekly_self_test():
    ok = "VACWIT ok P.{} Spec.ML_DSA_44/nat=0 axioms=[propext, Classical.choice, Quot.sound] hyps=1"
    base = "\n".join([ok.format("a"), ok.format("b"), "VACWIT fail P.c x", "VACWITDONE ok=2 fail=1 shard=0/1"])
    cases = [
        ("clean", [base], {"P.a", "P.b"}, None),
        ("expected-ok name fails", [base.replace(ok.format("b"), "VACWIT fail P.b boom")], {"P.a", "P.b"}, "P.b: expected ok"),
        ("expected-ok name crashes", [base.replace(ok.format("b"), "VACWIT crash P.b (attempt 1: Killed)")], {"P.a", "P.b"},
         "P.b: expected ok, got crash"),
        ("expected-ok name absent", [base], {"P.a", "P.b", "P.d"}, "P.d: expected ok, got no line"),
        ("sorryAx", [base.replace("[propext,", "[sorryAx, propext,", 1)], {"P.a", "P.b"}, "sorryAx"),
        ("nonstandard axiom", [base.replace("Quot.sound]", "Quot.sound, P.ax]", 1)], {"P.a", "P.b"}, "['P.ax']"),
        ("shard cut short", [base.replace("VACWITDONE", "XX")], {"P.a", "P.b"}, "no VACWITDONE"),
    ]
    bad = []
    for name, texts, exp, expect in cases:
        fail, notes, _ = weekly(texts, exp)
        if expect is None:
            if fail:
                bad.append(f"{name}: clean case fails: {fail}")
        elif not any(expect in f for f in fail):
            bad.append(f"{name}: expected `{expect}`, got {fail}")
    fail, notes, _ = weekly([base], {"P.a"})
    if fail or not any("P.b" in n for n in notes):
        bad.append(f"newly ok: expected a note and no failure, got {fail} {notes}")
    for b in bad:
        print(f"VACUITY WEEKLY SELF-TEST FAIL: {b}")
    if bad:
        return 1
    print(f"VACUITY WEEKLY SELF-TEST OK: {len(cases) - 1} injected faults each failed, a newly ok name is only reported")
    return 0


if __name__ == "__main__":
    a = sys.argv[1:]
    mode = a[0] if a else ""
    if mode == "--gate":
        sys.exit(run_gate(a))
    if mode == "--gate-self-test":
        sys.exit(run_gate_self_test(a))
    if mode == "--witness-file":
        sys.exit(run_witness_file(a))
    if mode == "--witness-file-self-test":
        sys.exit(run_witness_file_self_test())
    if mode == "--weekly":
        sys.exit(run_weekly(a))
    if mode == "--weekly-self-test":
        sys.exit(run_weekly_self_test())
    main()
