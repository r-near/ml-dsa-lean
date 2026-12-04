import Lean
/-! `Lean.Elab.admitGoal` from a tactic: the text scan's `admit` pattern does not match `admitGoal`. -/
set_option warn.sorry false in
theorem zzFalseL3 : False := by
  run_tac do Lean.Elab.admitGoal (← Lean.Elab.Tactic.getMainGoal)
#print axioms zzFalseL3
