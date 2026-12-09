#!/usr/bin/env bash
# Proof mutation harness. Plants each bug of scripts/mutants/mutants.toml in a scratch copy of a built lean/ tree, builds
# the modules that hold the spec theorems of the mutated function, and classifies the result. The committed tree is
# never edited. The logic is in scripts/mutants/mutants.py (Python 3.11+, standard library only).
#
# USAGE
#   scripts/mutants/run.sh [options]          run the control, then every mutant (or --only a,b,c)
#     --tree DIR      the built lean/ tree (default: lean/ of this repo; `lake build` of the default targets first)
#     -j N            mutants built at once (default 1);  --threads T  sets LEAN_NUM_THREADS for each build
#     --only IDS      comma-separated mutant ids;  --timeout S  per build (default 5400);  --retries N  (default 1)
#     --out DIR       tables and logs (default lean/.lake/mutants/out);  --scratch DIR  the copies (default lean/.lake/mutants/scratch)
#   scripts/mutants/run.sh --check            check the manifest against the tree (every edit matches its count, every build
#                                             module and target theorem exists); no build. Prints "MUTANTS CHECK OK".
#   scripts/mutants/run.sh --self-test        classify the spike's 14 saved logs and 15 synthetic ones (scripts/mutants/selftest)
#                                             against their expected classes; no build. Prints "MUTANTS SELF-TEST OK".
#                                             MUTANTS_INJECT=ignore-targets (the fault: the target lists are ignored) must
#                                             make it print "MUTANTS SELF-TEST FAIL".
#   scripts/mutants/run.sh --list             list the mutants.
#
# WHAT ONE MUTANT RUN DOES
#   1. Copy lean/ (sources, .lake/build, .lake/config) into a scratch directory; .lake/packages is a symlink to the tree's.
#   2. Apply the edits; each must match its expected count inside its scope and change the file, otherwise the mutant is
#      `not-applied`. Its log starts with the unified diff.
#   3. `timeout <S> lake build <build modules>` (GNU time records the largest process's resident size when available).
#   4. Classify (below). 5. Delete the copy (--keep keeps it).
#   The control (no edit) builds every build module of the run first; if it fails, the run is void (MUTANTS VOID).
#
# KILL RULE (in this order)
#   resource     a timeout, exit 124 or 137 (out of memory), or an error about heartbeats, maxRecDepth, deterministic
#                timeout, (kernel) deep recursion, or a failure without any positional Lean error. Never a kill. Rerun once
#                (--retries), one at a time; a resource result that persists means the mutant must be redesigned (a
#                heartbeat limit is deterministic, so a rerun will not clear it), and it fails the run.
#   ill-typed    a positional error inside a file a mutation edit changed (the mutant itself does not elaborate, or a
#                sanity `example` there needs a companion edit). A broken mutant, not a kill; it fails the run.
#   survived     the build succeeded.
#   strong       a target module (the module of a target theorem) failed, and its first error by source position lies
#                inside the declaration of a target theorem and is an unprovable goal or a type mismatch: `unsolved goals`,
#                `type mismatch` (also `Application type mismatch`), `omega could not prove the goal`, ``Tactic `decide`
#                proved that the proposition ... is false``, `linarith failed`, `scalar_tac failed to prove the goal`
#                (Aeneas: preprocessing, then omega). The message's first line decides, so a
#                `motive is not type correct` that quotes an inner type mismatch is not strong.
#   weak         every other build failure: a tactic failing on goal shape (`rewrite failed`, `simp made no progress`,
#                `unknown identifier`, ``decide ... did not reduce``, ``Tactic `rfl` failed`` (not definitionally equal
#                is not false), `Could not unify the theorem with the target`, ...), a first error in a declaration that is not a
#                target (a lemma that only restates the spec), or a target module that was never reached because a module
#                it imports failed first (Lake does not build dependents of a failed module).
#   The target theorems are listed per mutant in the manifest: the Rust-versus-spec theorems of the mutated function (for a
#   spec mutant, the theorems that relate the Rust code to the mutated spec definition). Text alone cannot tell a false
#   goal from an unproved true one (the spike's 6 and 6b both end in `omega could not prove the goal` at the same line),
#   and a type mismatch from renamed generated hypotheses looks like one from a false goal (the spike's 8b), so read the
#   goal of a strong kill before quoting it (bench/results/2026-12-08-mutants.md does).
#
# VERDICT
#   The run ends with
#     MUTANTS DONE: S strong, W weak, V survived, R resource, X not-applied, I ill-typed (N mutants, control ok, T s wall, -j J)
#   and then "MUTANTS OK" only if the control built, every mutant applied and elaborated, no resource result remains, and
#   no mutant survived (except one with `allow_survive = "<reason>"` in the manifest; none has one). Otherwise
#   "MUTANTS FAIL: ..." names the survivors and the void ones. Tables: <out>/results.md and <out>/results.tsv, a log
#   per mutant in <out>/<id>.log.
#
# MEASUREMENTS AND WHERE TO RUN IT
#   Recorded in bench/results/2026-12-08-mutants.md. Both runs used a tree whose default targets were already built.
#   - Build box (60 vCPU, 235 GB, busy with other jobs, load 10 to 13): `-j 4 --threads 2`, control and 46 mutants in
#     1051 s of wall time (3511 s of builds summed). The largest `lean` process was 10.7 GB resident. Verdict:
#       MUTANTS DONE: 25 strong, 21 weak, 0 survived, 0 resource, 0 not-applied, 0 ill-typed (46 mutants, control ok, 1051 s wall, -j 4)
#       MUTANTS OK
#   - Container like a free GitHub runner (ci-sim:24.04, --memory 16g --memory-swap 16g --cpus 4): `-j 1 --threads 2`,
#     3888 s (1 h 05 min), the same verdict and the same class, first error and declaration for every mutant. cgroup
#     memory.peak 14.6 GB (page cache included), largest process 10.7 GB resident, oom_kill 0. The longest mutant was
#     h29 (362 s).
#   On GitHub (ubuntu-latest) this is about 2 h with the cold build of the default targets: the `mutants` job of
#   .github/workflows/lean.yml runs it weekly and by hand. Four mutants at once need about 4 x 10.7 GB, so use -j above 1
#   only on a machine with that much memory.
#
#   On the build box (with the Lean tree already built, e.g. by scripts/lean-check.sh):
#     rx submit mutants -- 'set -o pipefail; scripts/mutants/run.sh -j 4 --threads 2 \
#         --scratch ~/rx/scratch/mutants/copies --out ~/rx/scratch/mutants/out'
#     timeout 570 rx wait mutants | tail -50
set -euo pipefail
exec python3 -I "$(dirname "$0")/mutants.py" "$@"
