#!/usr/bin/env python3
"""Proof mutation harness: plant each bug of scripts/mutants/mutants.toml in a scratch copy of a built lean/ tree, build
the modules that hold the mutated function's spec theorems, and classify the result. See scripts/mutants/run.sh for the
usage, the kill rule and the measurements. Standard library only (Python 3.11 or later, for tomllib)."""

from __future__ import annotations

import argparse
import concurrent.futures
import difflib
import glob
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent

# ---------------------------------------------------------------------------------------------------------------------
# Manifest
# ---------------------------------------------------------------------------------------------------------------------


@dataclass
class Edit:
    file: str
    search: str
    replace: str
    count: int
    scope: str | None = None
    role: str = "mutation"


@dataclass
class Mutant:
    id: str
    origin: str
    description: str
    src: str
    build: list[str]
    targets: list[tuple[str, str]]  # (file relative to lean/, declaration name)
    edits: list[Edit] = field(default_factory=list)
    allow_survive: str | None = None


def load_manifest(path: Path) -> list[Mutant]:
    data = tomllib.loads(path.read_text())
    out: list[Mutant] = []
    seen: set[str] = set()
    for m in data.get("mutant", []):
        mid = m["id"]
        if mid in seen or mid == "control":
            raise SystemExit(f"manifest: duplicate or reserved id {mid}")
        seen.add(mid)
        targets = []
        for t in m["targets"]:
            f, _, name = t.partition(":")
            if not f.endswith(".lean") or not name:
                raise SystemExit(f"manifest: {mid}: target {t!r} is not File.lean:declaration")
            targets.append((f, name))
        edits = [
            Edit(file=e["file"], search=e["search"], replace=e["replace"], count=int(e["count"]),
                 scope=e.get("scope"), role=e.get("role", "mutation"))
            for e in m.get("edit", [])
        ]
        if not any(e.role == "mutation" for e in edits):
            raise SystemExit(f"manifest: {mid}: no mutation edit")
        for e in edits:
            if e.role not in ("mutation", "companion"):
                raise SystemExit(f"manifest: {mid}: bad role {e.role}")
        out.append(Mutant(id=mid, origin=m["origin"], description=m["description"], src=m.get("src", ""),
                          build=list(m["build"]), targets=targets, edits=edits,
                          allow_survive=m.get("allow_survive")))
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Applying edits
# ---------------------------------------------------------------------------------------------------------------------

# A top-level declaration (or something that ends the previous one) at column 0.
TOP = re.compile(r"^(/--|/-!|@\[|def |theorem |lemma |private |protected |noncomputable |partial |abbrev |instance |"
                 r"example|structure |inductive |class |opaque |axiom |end\b|namespace |section |open |set_option |"
                 r"variable |mutual\b|#)")
IDCHAR = re.compile(r"[A-Za-z0-9_.'!?«»]")


def scope_span(text: str, scope: str) -> tuple[int, int]:
    """Character span of the declaration whose first line starts with `scope` (one match required)."""
    scope = scope.rstrip("\n")
    lines = text.split("\n")
    offs, pos = [], 0
    for ln in lines:
        offs.append(pos)
        pos += len(ln) + 1
    hits = []
    for i, ln in enumerate(lines):
        if ln.startswith(scope):
            rest = ln[len(scope):]
            if rest and IDCHAR.match(scope[-1]) and IDCHAR.match(rest[0]):
                continue  # `def a.b` must not match `def a.b_loop`
            hits.append(i)
    if len(hits) != 1:
        raise ValueError(f"scope {scope!r} matches {len(hits)} lines")
    i = hits[0]
    j = i + 1
    while j < len(lines) and not TOP.match(lines[j]):
        j += 1
    end = offs[j] if j < len(lines) else len(text)
    return offs[i], end


def apply_edits(root: Path, edits: list[Edit], write: bool) -> tuple[list[str], str]:
    """Apply the edits under `root`. Returns (problems, unified diff). Nothing is written if there is a problem."""
    problems: list[str] = []
    new_text: dict[str, str] = {}
    orig_text: dict[str, str] = {}
    for e in edits:
        p = root / e.file
        if e.file not in new_text:
            if not p.is_file():
                problems.append(f"{e.file}: no such file")
                continue
            orig_text[e.file] = new_text[e.file] = p.read_text()
        text = new_text[e.file]
        try:
            lo, hi = scope_span(text, e.scope) if e.scope else (0, len(text))
        except ValueError as ex:
            problems.append(f"{e.file}: {ex}")
            continue
        seg = text[lo:hi]
        n = seg.count(e.search)
        if n != e.count:
            where = f" in scope {e.scope!r}" if e.scope else ""
            problems.append(f"{e.file}: {e.search!r} matches {n} times{where}, expected {e.count}")
            continue
        new_text[e.file] = text[:lo] + seg.replace(e.search, e.replace) + text[hi:]
    diff = []
    for f, t in new_text.items():
        if t == orig_text[f]:
            problems.append(f"{f}: unchanged after the edits")
        diff.extend(difflib.unified_diff(orig_text[f].splitlines(keepends=True), t.splitlines(keepends=True),
                                         fromfile=f"a/{f}", tofile=f"b/{f}", n=2))
    if write and not problems:
        for f, t in new_text.items():
            (root / f).write_text(t)
    return problems, "".join(diff)


def src_lines(root: Path, m: Mutant) -> str:
    """The `Source:` line of each scoped definition in lean/Impl (Charon's pointer back to src/)."""
    out = []
    for e in m.edits:
        if not e.file.startswith("Impl/") or not e.scope:
            continue
        text = (root / e.file).read_text()
        try:
            lo, _ = scope_span(text, e.scope)
        except ValueError:
            continue
        head = text[max(0, lo - 600):lo]
        mm = re.findall(r"Source: '([^']+)', lines (\S+?)(?: -/|\n|$)", head)
        if mm:
            s = f"{mm[-1][0]}:{mm[-1][1]}"
            if s not in out:
                out.append(s)
    return "; ".join(out)


# ---------------------------------------------------------------------------------------------------------------------
# Parsing a Lake log and classifying
# ---------------------------------------------------------------------------------------------------------------------

LINE_PREFIX = r"(?:\d+:)?"  # tolerate `grep -n` prefixes (the spike's saved logs)
POS_ERR = re.compile(rf"^{LINE_PREFIX}error: (?:\./)*(\S+?\.lean):(\d+):(\d+): ?(.*)$")
ANY_ERR = re.compile(rf"^{LINE_PREFIX}error: ?(.*)$")
MSG_END = re.compile(rf"^{LINE_PREFIX}(error|warning|info|trace):|^{LINE_PREFIX}[✖✔⚠ℹ] |^{LINE_PREFIX}Some required targets"
                     rf"|^{LINE_PREFIX}Build completed")
FAILED_MOD = re.compile(rf"^{LINE_PREFIX}✖ \[\d+/\d+\] Building (\S+)")

RESOURCE = re.compile(r"maximum number of heartbeats|maxRecDepth|maximum recursion depth|deterministic timeout|"
                      r"\(kernel\) deep recursion|exited with code 137|exited with code 124|out of memory|"
                      r"Killed|stack overflow|(?:^|\s)timeout", re.I)
# Unprovable goal or type mismatch (strong, if inside a target theorem). Everything else is a shape failure (weak).
GOAL = re.compile(r"unsolved goals|type mismatch|omega could not prove the goal|proved that the proposition|"
                  r"linarith failed|scalar_tac failed to prove the goal", re.I)

DECIDE_FALSE = re.compile(r"(?:proved|evaluated) that the proposition")

# Faults the self-test must catch (MUTANTS_INJECT=<name>; scripts/mutants/run.sh --self-test must then print
# "MUTANTS SELF-TEST FAIL"). Each breaks one clause of the kill rule or of the verdict:
#   ignore-targets   no declaration counts as a target (strong kills read as weak).
#   resource-kill    the resource clause is skipped: a heartbeat, recursion, OOM or timeout error is classified like any
#                    other error (so a limit hit in a target can read as a kill).
#   shape-strong     every message counts as an unprovable goal (a proof-script break in a target reads as strong).
#   survivor-killed  a clean build is classified weak instead of survived.
#   no-ill-typed     the ill-typed clause is skipped (an error in the mutated file itself reads as a kill).
#   survivor-ok      the verdict ignores survivors.     resource-ok   the verdict ignores resource results.
INJECTIONS = ("ignore-targets", "resource-kill", "shape-strong", "survivor-killed", "no-ill-typed", "survivor-ok",
              "resource-ok")
INJECT = ""


def goal_failure(e: "LeanError") -> bool:
    """An unprovable goal or a type mismatch, judged on the first line of the message only (a `motive is not type
    correct` message quotes an inner type mismatch further down, which must not count). For `decide`, whose verdict is on
    a later line: only `Tactic `decide` proved that the proposition ... is false` (the instance reduced to `isFalse`)
    counts. `Tactic `decide` failed for proposition ... did not reduce to isTrue or isFalse` does not: it says the
    reduction got stuck, not that the proposition is false (Lean v4.31.0, src/lean/Lean/Elab/Tactic/Decide.lean)."""
    if INJECT == "shape-strong":
        return True
    if e.head.lower().startswith("tactic `decide`") or e.head.lower().startswith("tactic 'decide'"):
        return bool(DECIDE_FALSE.search(e.block))
    return bool(GOAL.search(e.head))


DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|example|opaque|structure|inductive|axiom)\b\s*([^\s:({\[⦃]*)")


@dataclass
class LeanError:
    file: str
    line: int
    col: int
    head: str      # the first line of the message
    block: str     # the first lines of the message (for multi-line patterns)


def norm_path(p: str, root: Path | None) -> str:
    if root is not None and os.path.isabs(p):
        try:
            return str(Path(p).resolve().relative_to(root.resolve()))
        except ValueError:
            pass
    return p.lstrip("./") if p.startswith("./") else p


def parse_log(log: str, root: Path | None) -> tuple[list[LeanError], list[str], list[str]]:
    """(positional errors in log order, other error lines, failed modules in log order)."""
    lines = log.split("\n")
    errs: list[LeanError] = []
    other: list[str] = []
    failed: list[str] = []
    for i, ln in enumerate(lines):
        m = FAILED_MOD.match(ln)
        if m and m.group(1) not in failed:
            failed.append(m.group(1))
        m = POS_ERR.match(ln)
        if m:
            body = [m.group(4)]
            for nxt in lines[i + 1:i + 12]:
                if MSG_END.match(nxt):
                    break
                body.append(nxt)
            errs.append(LeanError(norm_path(m.group(1), root), int(m.group(2)), int(m.group(3)), m.group(4),
                                  "\n".join(body)))
            continue
        m = ANY_ERR.match(ln)
        if m:
            other.append(m.group(1))
    return errs, other, failed


def enclosing_decl(path: Path, line: int) -> str:
    try:
        lines = path.read_text().split("\n")
    except OSError:
        return "?"
    for i in range(min(line, len(lines)) - 1, -1, -1):
        m = DECL.match(lines[i])
        if m:
            return m.group(2) or m.group(1)
    return "<top>"


def module_of(f: str) -> str:
    return f[:-5].replace("/", ".") if f.endswith(".lean") else f


@dataclass
class Verdict:
    cls: str
    first_module: str = ""
    target_reached: str = ""
    first_error: str = ""
    decl: str = ""
    decl_is_target: str = ""
    note: str = ""


def classify(m: Mutant, log: str, rc: int, timed_out: bool, root: Path, reached: dict[str, bool]) -> Verdict:
    errs, other, failed = parse_log(log, root)
    tset: dict[str, set[str]] = {}
    for f, n in ([] if INJECT == "ignore-targets" else m.targets):
        tset.setdefault(f, set()).add(n)
    tfiles = {f for f, _ in m.targets}

    def first_in(f: str) -> LeanError | None:
        es = [e for e in errs if e.file == f]
        return min(es, key=lambda e: (e.line, e.col)) if es else None

    def fmt(e: LeanError) -> str:
        return f"{e.file}:{e.line}:{e.col}: {e.head.strip()}"[:160]

    err_mods = []
    for e in errs:
        if module_of(e.file) not in err_mods:
            err_mods.append(module_of(e.file))
    first_mod = failed[0] if failed else (err_mods[0] if err_mods else "")
    reach = ",".join(f"{module_of(f)}={'yes' if (reached.get(f) or first_in(f)) else 'no'}" for f in sorted(tfiles))

    # 1. Resource: never a kill.
    res = [e for e in errs if RESOURCE.search(e.head)] + [o for o in other if RESOURCE.search(o)]
    if INJECT != "resource-kill" and (timed_out or rc in (124, 137) or res):
        why = "timeout" if timed_out else (f"exit {rc}" if rc in (124, 137) else "")
        if res:
            r0 = res[0]
            why = (why + "; " if why else "") + (fmt(r0) if isinstance(r0, LeanError) else r0[:160])
        return Verdict("resource", first_mod, reach, why, note="rerun to decide")
    # An error inside a file the mutation edited: the mutant itself does not elaborate (or a sanity `example` there needs
    # a companion edit). That is a broken mutant, not a kill; it voids the run like `not-applied`.
    mfiles = {e.file for e in m.edits if e.role == "mutation"}
    own = [e for e in errs if e.file in mfiles]
    if own and INJECT != "no-ill-typed":
        e = min(own, key=lambda x: (x.line, x.col))
        return Verdict("ill-typed", module_of(e.file), reach, fmt(e), enclosing_decl(root / e.file, e.line), "no",
                       "the mutated file itself fails to elaborate")
    # 2. Survived.
    if rc == 0 and not errs:
        if INJECT == "survivor-killed":
            return Verdict("weak", "", reach, note="injected fault")
        return Verdict("survived", "", reach)
    if not errs:
        return Verdict("resource", first_mod, reach, (other[0] if other else f"exit {rc}")[:160],
                       note="build failed without a positional Lean error")
    # 3. Strong: the first error (by position) of a target module lies in a target theorem and is a goal failure.
    for f in sorted(tfiles):
        e = first_in(f)
        if e is None:
            continue
        d = enclosing_decl(root / f, e.line)
        if d in tset.get(f, set()) and goal_failure(e):
            return Verdict("strong", first_mod, reach, fmt(e), d, "yes")
    # 4. Weak: every other failure. Report the first error of a reached target module, else of the first failing one.
    e = None
    for f in sorted(tfiles):
        e = e or first_in(f)
    if e is None:
        fm_file = next((x.file for x in errs if module_of(x.file) == first_mod), errs[0].file)
        e = first_in(fm_file)
    d = enclosing_decl(root / e.file, e.line)
    is_t = "yes" if d in tset.get(e.file, set()) else "no"
    note = "shape failure in a target theorem" if is_t == "yes" else (
        "first error outside the target theorems" if e.file in tfiles else "target module not reached")
    return Verdict("weak", first_mod, reach, fmt(e), d, is_t, note)


# ---------------------------------------------------------------------------------------------------------------------
# Running
# ---------------------------------------------------------------------------------------------------------------------


@dataclass
class Result:
    m: Mutant
    v: Verdict
    rc: int = 0
    build_s: float = 0.0
    total_s: float = 0.0
    maxrss_kb: int = 0
    srcline: str = ""
    attempts: list[str] = field(default_factory=list)


def make_copy(tree: Path, dst: Path) -> None:
    """Copy the lean/ sources and .lake/build; share .lake/packages through a symlink."""
    lean = dst / "lean"
    (lean / ".lake").mkdir(parents=True)
    for p in tree.iterdir():
        if p.name == ".lake":
            continue
        if p.is_dir():
            shutil.copytree(p, lean / p.name, symlinks=True)
        else:
            shutil.copy2(p, lean / p.name)
    for sub in ("build", "config"):
        s = tree / ".lake" / sub
        if s.exists():
            subprocess.run(["cp", "-a", str(s), str(lean / ".lake" / sub)], check=True)
    pk = tree / ".lake" / "packages"
    if pk.exists():
        os.symlink(os.path.realpath(pk), lean / ".lake" / "packages")


def olean_newer(lean: Path, mod: str, stamp: float) -> bool:
    rel = mod.replace(".", "/") + ".olean"
    cands = [lean / ".lake" / "build" / "lib" / "lean" / rel] + [Path(p) for p in glob.glob(str(lean / ".lake" / "build" / "**" / rel), recursive=True)]
    return any(c.is_file() and c.stat().st_mtime > stamp for c in cands)


def run_one(m: Mutant, args, outdir: Path) -> Result:
    t0 = time.time()
    scratch = Path(tempfile.mkdtemp(prefix=f"mut-{m.id}-", dir=args.scratch))
    log_path = outdir / f"{m.id}.log"
    try:
        make_copy(args.tree, scratch)
        lean = scratch / "lean"
        srcl = src_lines(lean, m)
        problems, diff = apply_edits(lean, m.edits, write=True)
        if problems:
            log_path.write_text("NOT APPLIED\n" + "\n".join(problems) + "\n")
            return Result(m, Verdict("not-applied", note="; ".join(problems)), total_s=time.time() - t0, srcline=srcl)
        stamp = time.time()
        time.sleep(1.1)  # mtime granularity
        env = dict(os.environ)
        env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
        if args.threads:
            env["LEAN_NUM_THREADS"] = str(args.threads)
        rss_file = scratch / "time.txt"
        cmd = ["timeout", "-k", "30", str(args.timeout), "lake", "build", *m.build]
        if os.path.exists("/usr/bin/time") and subprocess.run(["/usr/bin/time", "-v", "true"], capture_output=True).returncode == 0:
            cmd = ["/usr/bin/time", "-v", "-o", str(rss_file)] + cmd
        b0 = time.time()
        p = subprocess.run(cmd, cwd=lean, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        build_s = time.time() - b0
        log = p.stdout
        rc = p.returncode
        maxrss = 0
        if rss_file.exists():
            t = rss_file.read_text()
            mm = re.search(r"Maximum resident set size \(kbytes\): (\d+)", t)
            maxrss = int(mm.group(1)) if mm else 0
            mm = re.search(r"Exit status: (\d+)", t)
            if mm:
                rc = int(mm.group(1))
            elif "Command terminated by signal 9" in t:
                rc = 137
        timed_out = rc == 124 or (rc == 137 and build_s >= args.timeout)
        reached = {f: olean_newer(lean, module_of(f), stamp) for f, _ in m.targets}
        v = classify(m, log, rc, timed_out, lean, reached)
        log_path.write_text(f"# mutant {m.id} ({m.origin}): {m.description}\n# build: lake build {' '.join(m.build)}\n"
                            f"# exit {rc}, {build_s:.1f} s\n{diff}\n{log}")
        return Result(m, v, rc, build_s, time.time() - t0, maxrss, srcl)
    finally:
        if not args.keep:
            shutil.rmtree(scratch, ignore_errors=True)


def control_mutant(ms: list[Mutant]) -> Mutant:
    build: list[str] = []
    for m in ms:
        for b in m.build:
            if b not in build:
                build.append(b)
    return Mutant("control", "control", "no mutation: the copy must build every target of the run", "", build, [], [])


def run_control(c: Mutant, args, outdir: Path) -> tuple[bool, str, float]:
    t0 = time.time()
    scratch = Path(tempfile.mkdtemp(prefix="mut-control-", dir=args.scratch))
    try:
        make_copy(args.tree, scratch)
        env = dict(os.environ)
        env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
        if args.threads:
            env["LEAN_NUM_THREADS"] = str(args.threads)
        p = subprocess.run(["timeout", "-k", "30", str(args.timeout), "lake", "build", *c.build], cwd=scratch / "lean",
                           env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        (outdir / "control.log").write_text(f"# control: lake build {' '.join(c.build)}\n# exit {p.returncode}\n{p.stdout}")
        ok = p.returncode == 0 and "Build completed successfully" in p.stdout and not POS_ERR.search(p.stdout)
        tail = [ln for ln in p.stdout.splitlines() if "Build completed" in ln or ln.startswith("error")]
        return ok, (tail[-1] if tail else f"exit {p.returncode}"), time.time() - t0
    finally:
        if not args.keep:
            shutil.rmtree(scratch, ignore_errors=True)


def shown(p: Path) -> str:
    """A path for printing: relative to the current directory if inside it, else with the home directory as ~."""
    try:
        return os.path.relpath(p) if not os.path.relpath(p).startswith("..") else str(p).replace(str(Path.home()), "~", 1)
    except ValueError:
        return str(p).replace(str(Path.home()), "~", 1)


def md_escape(s: str) -> str:
    return s.replace("|", "\\|").replace("\n", " ")


def write_tables(results: list[Result], outdir: Path) -> None:
    cols = ["id", "origin", "class", "edit", "src", "build", "targets", "first_failing_module", "target_reached",
            "first_error", "decl", "decl_is_target", "note", "exit", "build_s", "total_s", "max_rss_kb", "attempts"]
    rows = []
    for r in results:
        m = r.m
        mut = [e for e in m.edits if e.role == "mutation"]
        edit = "; ".join(f"{e.file}" + (f" [{e.scope.strip()}]" if e.scope else "") for e in mut)
        comp = [e for e in m.edits if e.role == "companion"]
        if comp:
            edit += f" (+{len(comp)} companion)"
        rows.append([m.id, m.origin, r.v.cls, edit, m.src + (f" ({r.srcline})" if r.srcline else ""), " ".join(m.build),
                     " ".join(f"{f}:{n}" for f, n in m.targets), r.v.first_module, r.v.target_reached, r.v.first_error,
                     r.v.decl, r.v.decl_is_target, r.v.note, str(r.rc), f"{r.build_s:.0f}", f"{r.total_s:.0f}",
                     str(r.maxrss_kb), " -> ".join(r.attempts)])
    with open(outdir / "results.tsv", "w") as f:
        f.write("\t".join(cols) + "\n")
        for row in rows:
            f.write("\t".join(x.replace("\t", " ") for x in row) + "\n")
    show = ["id", "origin", "class", "edit", "src", "first_error", "decl", "decl_is_target", "build_s"]
    idx = [cols.index(c) for c in show]
    with open(outdir / "results.md", "w") as f:
        f.write("| " + " | ".join(show) + " |\n|" + "---|" * len(show) + "\n")
        for row in rows:
            f.write("| " + " | ".join(md_escape(row[i]) for i in idx) + " |\n")


def cmd_run(args) -> int:
    ms = load_manifest(args.manifest)
    if args.only:
        want = [x for x in args.only.split(",") if x]
        unknown = [x for x in want if x not in {m.id for m in ms}]
        if unknown:
            print(f"unknown mutant ids: {' '.join(unknown)}")
            return 2
        ms = [m for m in ms if m.id in want]
    # A copy without the packages would make Lake clone and build Mathlib in every copy (a dangling packages symlink, for
    # example in a container that does not mount its target, looks like a missing directory). Refuse instead.
    if not (args.tree / ".lake" / "packages").is_dir() or not (args.tree / ".lake" / "build").is_dir():
        print(f"MUTANTS VOID: {shown(args.tree)} has no .lake/build or no .lake/packages (a dangling symlink?); "
              "build the default targets first")
        return 1
    outdir = args.out
    outdir.mkdir(parents=True, exist_ok=True)
    args.scratch.mkdir(parents=True, exist_ok=True)
    t_all = time.time()
    c = control_mutant(ms)
    print(f"control: lake build {' '.join(c.build)}", flush=True)
    ok, tail, cs = run_control(c, args, outdir)
    print(f"control: {'ok' if ok else 'FAILED'} ({tail}; {cs:.0f} s)", flush=True)
    if not ok:
        print("MUTANTS VOID: the unmutated copy does not build (see control.log)")
        return 1
    results: dict[str, Result] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = {ex.submit(run_one, m, args, outdir): m for m in ms}
        for fu in concurrent.futures.as_completed(futs):
            r = fu.result()
            r.attempts.append(r.v.cls)
            results[r.m.id] = r
            print(f"{r.m.id:6} {r.v.cls:11} {r.build_s:7.0f} s  {r.v.first_error or r.v.note}", flush=True)
    # Rerun resource results one at a time (less contention): a limit hit under load is not a result.
    for _ in range(args.retries):
        again = [results[m.id] for m in ms if results[m.id].v.cls == "resource"]
        for old in again:
            r = run_one(old.m, args, outdir)
            r.attempts = old.attempts + [r.v.cls]
            results[r.m.id] = r
            print(f"{r.m.id:6} {r.v.cls:11} {r.build_s:7.0f} s  (rerun) {r.v.first_error or r.v.note}", flush=True)
    ordered = [results[m.id] for m in ms]
    write_tables(ordered, outdir)
    n = {k: sum(1 for r in ordered if r.v.cls == k) for k in ("strong", "weak", "survived", "resource", "not-applied",
                                                                "ill-typed")}
    wall = time.time() - t_all
    print(f"tables: {shown(outdir / 'results.md')} and {shown(outdir / 'results.tsv')}; logs: {shown(outdir)}/<id>.log")
    print(f"MUTANTS DONE: {n['strong']} strong, {n['weak']} weak, {n['survived']} survived, {n['resource']} resource, "
          f"{n['not-applied']} not-applied, {n['ill-typed']} ill-typed ({len(ordered)} mutants, control ok, {wall:.0f} s wall, "
          f"-j {args.jobs})")
    lines, ok = verdict_lines(ordered)
    for ln in lines:
        print(ln)
    return 0 if ok else 1


def verdict_lines(ordered: list[Result]) -> tuple[list[str], bool]:
    """The closing lines of a run after MUTANTS DONE, and whether the run passed: "MUTANTS OK" only if every mutant applied
    and elaborated, none is left with a resource result and none survived (except with `allow_survive`)."""
    survivors = [r.m.id for r in ordered if r.v.cls == "survived" and not r.m.allow_survive]
    allowed = [f"{r.m.id} ({r.m.allow_survive})" for r in ordered if r.v.cls == "survived" and r.m.allow_survive]
    of = lambda c: [r.m.id for r in ordered if r.v.cls == c]  # noqa: E731
    bad = []
    if survivors and INJECT != "survivor-ok":
        bad.append("survived: " + " ".join(survivors))
    if of("not-applied"):
        bad.append("not applied: " + " ".join(of("not-applied")))
    if of("ill-typed"):
        bad.append("ill-typed: " + " ".join(of("ill-typed")))
    if of("resource") and INJECT != "resource-ok":
        bad.append("resource (no result): " + " ".join(of("resource")))
    out = ["allowlisted survivors: " + "; ".join(allowed)] if allowed else []
    if bad:
        return out + ["MUTANTS FAIL: " + "; ".join(bad)], False
    return out + ["MUTANTS OK"], True


def cmd_check(args) -> int:
    """Validate the manifest against the tree without building: every edit applies with its count, every build module
    and every target declaration exists (in the mutated text), and no companion edit touches a target theorem."""
    ms = load_manifest(args.manifest)
    bad = 0
    with tempfile.TemporaryDirectory() as td:
        for m in ms:
            root = Path(td) / m.id
            files = {e.file for e in m.edits} | {f for f, _ in m.targets}
            for f in files:
                (root / f).parent.mkdir(parents=True, exist_ok=True)
                if (args.tree / f).is_file():
                    shutil.copy2(args.tree / f, root / f)
            probs, diff = apply_edits(root, m.edits, write=True)
            for b in m.build:
                if not (args.tree / (b.replace(".", "/") + ".lean")).is_file():
                    probs.append(f"build module {b} has no source file")
            for f, n in m.targets:
                if not (root / f).is_file():
                    probs.append(f"target file {f} missing")
                    continue
                names = [mm.group(2) for ln in (root / f).read_text().split("\n") if (mm := DECL.match(ln))]
                if n not in names:
                    probs.append(f"target {f}:{n} not declared")
                if module_of(f) not in m.build:
                    probs.append(f"target module {module_of(f)} not in build")
            for e in m.edits:
                if e.role == "companion" and e.scope:
                    sc = e.scope.split()
                    if len(sc) >= 2 and (e.file, sc[1]) in m.targets:
                        probs.append(f"companion edit touches target {sc[1]}")
            if probs:
                bad += 1
                print(f"{m.id}: " + "; ".join(probs))
            elif args.verbose:
                print(f"{m.id}: ok\n{diff}")
    if bad:
        print(f"MUTANTS CHECK FAIL: {bad} of {len(ms)} mutants")
        return 1
    print(f"MUTANTS CHECK OK: {len(ms)} mutants apply to {shown(args.tree)} with their expected counts; build modules and "
          "targets exist")
    return 0


def cmd_self_test(args) -> int:
    """Classifier self-test: the spike's 14 saved logs (scripts/mutants/selftest/) and synthetic logs, each with its
    expected class, classified against a scratch copy of the tree's sources with the mutant's edits applied."""
    ms = {m.id: m for m in load_manifest(args.manifest)}
    exp_path = HERE / "selftest" / "expected.tsv"
    fails = 0
    total = 0
    with tempfile.TemporaryDirectory() as td:
        for ln in exp_path.read_text().splitlines():
            if not ln.strip() or ln.startswith("#"):
                continue
            mid, logname, rc_s, expect = ln.split("\t")[:4]
            total += 1
            m = ms[mid]
            root = Path(td) / f"{mid}-{logname}"
            for d in ("Impl", "ImplZ", "Spec", "Proofs", "ProofsZ"):
                if (args.tree / d).is_dir():
                    shutil.copytree(args.tree / d, root / d)
            probs, _ = apply_edits(root, m.edits, write=True)
            if probs:
                print(f"{mid}: edits do not apply: {probs}")
                fails += 1
                continue
            log = (HERE / "selftest" / logname).read_text()
            rc = int(rc_s)
            v = classify(m, log, rc, rc == 124, root, {})
            ok = v.cls == expect
            fails += 0 if ok else 1
            print(f"{'ok  ' if ok else 'FAIL'} {mid:5} {logname:22} expected {expect:9} got {v.cls:9} {v.first_error} [{v.decl}]")
    # The verdict: a run with a survivor, a resource result, an ill-typed or a not-applied mutant must fail; one where every
    # mutant is killed (strong or weak) must pass.
    any_m = next(iter(ms.values()))
    vcases = [("all killed", ["strong", "weak"], True), ("a survivor", ["strong", "survived"], False),
              ("a resource result", ["weak", "resource"], False), ("ill-typed", ["strong", "ill-typed"], False),
              ("not applied", ["weak", "not-applied"], False)]
    vfails = 0
    for name, classes, want in vcases:
        _, got = verdict_lines([Result(any_m, Verdict(c)) for c in classes])
        ok = got == want
        vfails += 0 if ok else 1
        print(f"{'ok  ' if ok else 'FAIL'} verdict: {name:18} expected {'OK' if want else 'FAIL':4} got {'OK' if got else 'FAIL'}")
    if fails or vfails:
        print(f"MUTANTS SELF-TEST FAIL: {fails} of {total} logs misclassified, {vfails} of {len(vcases)} verdicts wrong"
              + (f" (MUTANTS_INJECT={INJECT})" if INJECT else ""))
        return 1
    print(f"MUTANTS SELF-TEST OK: {total} logs classified as expected, {len(vcases)} verdicts as expected")
    return 0


def cmd_fault_test(args) -> int:
    """Run the self-test once per fault of INJECTIONS, each in its own process: every fault must make it print
    "MUTANTS SELF-TEST FAIL" and exit 1. A self-test that a fault cannot fail does not test that clause."""
    missed = []
    for f in INJECTIONS:
        env = dict(os.environ, MUTANTS_INJECT=f)
        p = subprocess.run([sys.executable, "-I", str(Path(__file__).resolve()), "--self-test", "--tree", str(args.tree),
                            "--manifest", str(args.manifest)], env=env, capture_output=True, text=True)
        tail = [ln for ln in p.stdout.splitlines() if "SELF-TEST" in ln]
        caught = p.returncode == 1 and bool(tail) and tail[-1].startswith("MUTANTS SELF-TEST FAIL")
        print(f"{'ok  ' if caught else 'MISS'} fault {f:16} exit {p.returncode}: {tail[-1] if tail else p.stderr.strip()[-160:]}")
        if not caught:
            missed.append(f)
    if missed:
        print(f"MUTANTS FAULT-TEST FAIL: the self-test passes with {' '.join(missed)}")
        return 1
    print(f"MUTANTS FAULT-TEST OK: each of the {len(INJECTIONS)} injected faults makes the self-test fail")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tree", type=Path, default=REPO / "lean", help="built lean/ tree (default: the repo's lean/)")
    ap.add_argument("--manifest", type=Path, default=HERE / "mutants.toml")
    ap.add_argument("--out", type=Path, default=None, help="results directory (default: <tree>/.lake/mutants/out)")
    ap.add_argument("--scratch", type=Path, default=None, help="where the copies go (default: <tree>/.lake/mutants/scratch)")
    ap.add_argument("-j", "--jobs", type=int, default=1, help="mutants built at once (default 1)")
    ap.add_argument("--threads", type=int, default=0, help="LEAN_NUM_THREADS for each build (default: inherit)")
    ap.add_argument("--timeout", type=int, default=5400, help="seconds per build (default 5400)")
    ap.add_argument("--retries", type=int, default=1, help="reruns of a resource result (default 1)")
    ap.add_argument("--only", default="", help="comma-separated mutant ids")
    ap.add_argument("--keep", action="store_true", help="keep the scratch copies")
    ap.add_argument("--check", action="store_true", help="validate the manifest only (no build)")
    ap.add_argument("--self-test", action="store_true", help="classifier self-test on saved logs (no build)")
    ap.add_argument("--fault-test", action="store_true", help="the self-test under each injected fault must fail")
    ap.add_argument("--list", action="store_true", help="list the mutants")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()
    args.tree = args.tree.resolve()
    args.out = (args.out or args.tree / ".lake" / "mutants" / "out").resolve()
    args.scratch = (args.scratch or args.tree / ".lake" / "mutants" / "scratch").resolve()
    global INJECT
    INJECT = os.environ.get("MUTANTS_INJECT", "")
    if INJECT and INJECT not in INJECTIONS:
        print(f"MUTANTS_INJECT={INJECT}: unknown fault (one of {', '.join(INJECTIONS)})")
        return 2
    if INJECT and not args.self_test:
        print(f"MUTANTS_INJECT={INJECT} is for --self-test only")
        return 2
    if args.list:
        for m in load_manifest(args.manifest):
            print(f"{m.id:5} {m.origin:45} {' '.join(m.build):24} {m.description}")
        return 0
    if args.check:
        return cmd_check(args)
    if args.self_test:
        return cmd_self_test(args)
    if args.fault_test:
        return cmd_fault_test(args)
    return cmd_run(args)


if __name__ == "__main__":
    sys.exit(main())
