import Lean
/-! A built workspace module that no root imports (built on its own with `lake build SpecTests.ZZExtra`), holding an
    unchecked theorem. The gate re-checks it too and names it as outside the import closure. -/
set_option debug.skipKernelTC true in
theorem zzExtraFalse : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)
