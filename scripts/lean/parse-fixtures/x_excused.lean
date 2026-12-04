/-! A forbidden command excused by a fixture exception (its text equals x_excused.cmd): the file must scan clean. The scan
    does not elaborate the macro, so nothing in this file uses it. -/
macro "zzom" : tactic => `(tactic| omega)
theorem zzExcused (n : Nat) : n + 0 = n := by omega
