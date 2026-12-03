import Lean
/-! The environment API named directly, with no forbidden command around it: the identifier rule must fire. -/
def zzEnvEdit : Lean.CoreM Unit := Lean.modifyEnv id
