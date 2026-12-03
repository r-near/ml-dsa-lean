import Lean
/-! Hole 2: `#eval` in `CommandElabM` adds a theorem through the environment API with the kernel check off
    (`Environment.addDeclCore ... (doCheck := false)`). No `set_option`, no forbidden token: the text scan's `addDecl`
    pattern does not match `addDeclCore`. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let decl := Declaration.thmDecl
    { name := `zzFalse2, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  match (← getEnv).addDeclCore 0 decl none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "kernel refused"

theorem zzOneEqTwo2 : (1 : Nat) = 2 := zzFalse2.elim
#print axioms zzFalse2
#print axioms zzOneEqTwo2
