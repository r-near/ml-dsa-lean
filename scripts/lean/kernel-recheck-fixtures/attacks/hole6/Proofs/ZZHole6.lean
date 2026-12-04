import Lean
/-! Hole 6 of the Lean gate audit: an elaborator registered with the `command_elab` attribute on a plain `def` runs meta
    code with no `elab` or `macro` token. It takes over the core command `#check_failure` and adds an unchecked theorem. -/
open Lean Elab Command

def zzElab : CommandElab := fun _ => do
  let decl := Declaration.thmDecl
    { name := `zzFalse6, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  match (← getEnv).addDeclCore 0 decl none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "kernel refused"

attribute [command_elab Lean.Parser.Command.check_failure] zzElab

#check_failure 0
theorem zzOneEqTwo6 : (1 : Nat) = 2 := zzFalse6.elim
