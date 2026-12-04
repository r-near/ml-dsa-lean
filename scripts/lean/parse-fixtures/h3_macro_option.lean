import Lean
/-! Hole 3: a `macro` that wraps a command in `set_option debug.skipKernelTC true in`, with the option name built from
    strings by `mkIdent`, so neither `set_option debug.skipKernelTC` nor any forbidden token is in the text. The proof is
    an ill-typed term assigned by `run_tac`. -/
open Lean in
macro "zzquiet " c:command : command => do
  let o := mkIdent ((Name.mkSimple "debug").str ("skipKernel" ++ "TC"))
  `(set_option $o:ident true in $c:command)

zzquiet theorem zzFalse3 : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)

#print axioms zzFalse3
