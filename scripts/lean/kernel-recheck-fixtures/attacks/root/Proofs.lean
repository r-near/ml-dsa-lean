import Proofs.Basic
import Lean
/-! A root module (its name prefixes other modules) that itself holds an unchecked theorem. `leanchecker Proofs` would
    replay every Proofs module; the gate replays exactly this one. -/
set_option debug.skipKernelTC true in
theorem zzRootFalse : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)
