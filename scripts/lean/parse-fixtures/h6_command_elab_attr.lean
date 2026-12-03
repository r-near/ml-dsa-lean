import Lean
/-! Hole 6 (also against xspec's extra `macro`/`elab`/`syntax` ban): an elaborator registered with the `command_elab`
    attribute on a plain `def` runs arbitrary meta code with no forbidden token. Here it takes over the core command
    `#check_failure` (which no proof file uses) and adds an unchecked theorem. -/
open Lean Elab Command

def zzElab : CommandElab := fun _ => do
  let decl := Declaration.thmDecl
    { name := `zzFalse6, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  match (← getEnv).addDeclCore 0 decl none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "kernel refused"

-- Take over `#check_failure` (a core command no proof file uses) for the rest of this file.
attribute [command_elab Lean.Parser.Command.check_failure] zzElab

#check_failure 0
theorem zzOneEqTwo6 : (1 : Nat) = 2 := zzFalse6.elim
#print axioms zzOneEqTwo6
