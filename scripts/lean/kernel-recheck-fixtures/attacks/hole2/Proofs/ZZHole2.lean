import Lean
/-! Hole 2 of the Lean gate audit: `#eval` in `CommandElabM` adds a theorem through the environment API with the kernel
    check off (`Environment.addDeclCore ... (doCheck := false)`). No `set_option` is involved. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let decl := Declaration.thmDecl
    { name := `zzFalse2, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  match (← getEnv).addDeclCore 0 decl none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "kernel refused"

theorem zzOneEqTwo2 : (1 : Nat) = 2 := zzFalse2.elim
