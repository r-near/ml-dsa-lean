/-- `zeroize_shared T₁ …`: each statement mentions no function of `Impl`, directly or through a definition of
lean/Proofs, so it is about the specification only and holds for both builds as it stands. -/
elab "zeroize_shared " ids:ident* : command => do
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let env ← getEnv
    let ty := (← getConstInfo n).type
    let funs := ty.getUsedConstants.filter (isImplFun env)
    let deps := implDependents env {} ty
    unless funs.isEmpty && deps.isEmpty do
      throwError "{n} is not about the specification only: it mentions {funs.toList ++ deps.toList}"
