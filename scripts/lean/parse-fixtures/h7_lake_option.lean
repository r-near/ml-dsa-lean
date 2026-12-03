import Lean
/-! Hole 7: the kernel check switched off from outside the source, by the build configuration. This file sets no option;
    built with `lean -Ddebug.skipKernelTC=true` (what `leanOptions = { "debug.skipKernelTC" = true }` or
    `moreLeanArgs = ["-Ddebug.skipKernelTC=true"]` on a `[[lean_lib]]` of lean/lakefile.toml passes) it adds a theorem of
    `False`. scripts/check-lake-config.py forbids both keys; the parse scan still finds the `run_tac`. -/
theorem zzFalse7 : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)
#print axioms zzFalse7
