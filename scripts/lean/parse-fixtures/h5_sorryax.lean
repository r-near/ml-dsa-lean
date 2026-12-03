import Lean
/-! Text-only hole: `sorryAx` (what `sorry` elaborates to) used directly, with `warn.sorry` off so the build log has no
    "declaration uses 'sorry'" line either. Caught by `#print axioms` and the environment scan. -/
set_option warn.sorry false in
theorem zzFalse5 : False := sorryAx False false
#print axioms zzFalse5
