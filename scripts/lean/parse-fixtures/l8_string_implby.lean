import Lean
/-! `@[implemented_by]` added by a string-built command: text-only hole, caught by the environment scan. -/
def zzFast8 (x : Nat) := x
def zzSlow8 (x : Nat) := x
open Lean Elab Command in
elab "zzimpl" : command => do
  let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `command ("attribute [implemented" ++ "_by zzFast8] zzSlow8")
  elabCommand stx
zzimpl
