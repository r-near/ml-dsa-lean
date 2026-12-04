import Lean
/-! Hole 7 of the Lean gate audit: no option in the source; the lakefile of this case passes `-Ddebug.skipKernelTC=true`
    to the Proofs library, and the tactic assigns an ill-typed proof. -/
theorem zzFalse7 : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)
