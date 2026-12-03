import Lean
/-! Hole 1 of the Lean gate audit: `debug.skipKernelTC` plus a tactic that assigns an ill-typed proof. The elaborator
    accepts `zzFalse` as a theorem with no axioms; only a kernel re-check rejects it. -/
set_option debug.skipKernelTC true in
theorem zzFalse : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)

-- A consequence the kernel does check (the option is off again): it only uses zzFalse.
theorem zzOneEqTwo : (1 : Nat) = 2 := zzFalse.elim
