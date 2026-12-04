/-- `zeroize_def_eq% Proofs.d`: the proof that `zeroize_def% Proofs.d` is the body of `Proofs.d`. -/
elab "zeroize_def_eq% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  return (← transferDef n).2
