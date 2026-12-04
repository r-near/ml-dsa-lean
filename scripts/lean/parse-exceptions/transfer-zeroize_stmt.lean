/-- `zeroize_stmt% Proofs.T`: the statement of `Proofs.T` about the zeroize build. -/
elab "zeroize_stmt% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  return (← transferThm n).1
