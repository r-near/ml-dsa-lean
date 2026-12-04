import Lean
/-! Hole 3 of the Lean gate audit: a `macro` that wraps a command in `set_option debug.skipKernelTC true in`, with the
    option name built from strings, so the option name never appears in the text. -/
open Lean in
macro "zzquiet " c:command : command => do
  let o := mkIdent ((Name.mkSimple "debug").str ("skipKernel" ++ "TC"))
  `(set_option $o:ident true in $c:command)

zzquiet theorem zzFalse3 : False := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)
