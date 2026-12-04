/-- `zeroize_def% Proofs.d`: the body of `Proofs.d` about the zeroize build. -/
elab "zeroize_def% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  return (← transferDef n).1
