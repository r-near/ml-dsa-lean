elab "zeroize_pf_core% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  return (← transferThm n).2
