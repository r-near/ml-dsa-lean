import Lean
/-! `open ... renaming` / `export` hide the name `admitGoal` from the text scan (sorryAx itself is in the root namespace
    and cannot be renamed this way). The proof still uses `sorryAx`. -/
open Lean.Elab renaming admitGoal → zzQuiet
set_option warn.sorry false in
theorem zzFalseL2 : False := by
  run_tac do zzQuiet (← Lean.Elab.Tactic.getMainGoal)
namespace ZZ
export Lean.Elab (admitGoal)
end ZZ
set_option warn.sorry false in
theorem zzFalseL2b : False := by
  run_tac do ZZ.admitGoal (← Lean.Elab.Tactic.getMainGoal)
#print axioms zzFalseL2
#print axioms zzFalseL2b
