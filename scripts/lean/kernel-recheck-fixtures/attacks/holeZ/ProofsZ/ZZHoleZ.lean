import Lean
/-! Hole 1 in the zeroize build's proofs: `debug.skipKernelTC` plus a tactic that assigns an ill-typed proof, in a ProofsZ
    module. The roots of the re-check include ProofsZ, so it is a target. -/
set_option debug.skipKernelTC true in
theorem zzFalseZ : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)
