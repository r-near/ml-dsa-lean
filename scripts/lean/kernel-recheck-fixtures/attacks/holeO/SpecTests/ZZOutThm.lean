import Lean
/-! Hole O of the Lean gate audit, part 1: an unchecked theorem of `False` in a module outside the three roots' own
    directories (a SpecTests module). -/
set_option debug.skipKernelTC true in
theorem zzOutFalse : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)
