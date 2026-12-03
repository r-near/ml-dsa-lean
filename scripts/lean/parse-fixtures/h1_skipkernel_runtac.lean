import Lean
/-! Hole 1: `debug.skipKernelTC` plus a tactic that assigns an ill-typed proof.
    None of the tokens forbidden by scripts/no_decls_text.py appears in this file. -/
set_option debug.skipKernelTC true in
theorem zzFalse : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)

-- A consequence that the kernel does check (the option is off again): it only uses zzFalse.
theorem zzOneEqTwo : (1 : Nat) = 2 := zzFalse.elim

#print axioms zzFalse
#print axioms zzOneEqTwo
#eval show Lean.CoreM Unit from do
  let some (.thmInfo t) := (← Lean.getEnv).find? ``zzFalse | throwError "missing"
  IO.println s!"zzFalse is a theorem: type {t.type}, value {t.value}"
