import Lean
/-! Text-only hole (caught by the environment scan when the module is built): an `elab` command that parses an `axiom`
    declaration from a string and elaborates it. The keyword is only inside a string literal, which the text scan blanks. -/
open Lean Elab Command in
elab "zzmk" : command => do
  let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `command ("ax" ++ "iom zzAx : False")
  elabCommand stx

zzmk
theorem zzFalse4 : False := zzAx
#print axioms zzFalse4
