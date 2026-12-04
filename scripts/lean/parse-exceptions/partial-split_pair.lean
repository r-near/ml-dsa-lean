/-- `split_pair`: destructure the most recent *anonymous* local of product type (the result `(_, s1)` of a call
whose first component the Rust code ignores). Aeneas' `step` introduces it but, for `div`-triples, leaves the
`let (_, s1) := _✝` match unreduced. Follow it with `rename_i a b` to name the two components. -/
elab "split_pair" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let lctx ← Lean.getLCtx
  let mut found : Option Lean.FVarId := none
  for d in lctx do
    if d.isImplementationDetail then continue
    if d.userName.hasMacroScopes || d.userName.isInaccessibleUserName || d.userName == `_ then
      let ty ← Lean.Meta.whnf d.type
      if ty.isAppOf ``Prod then found := some d.fvarId
  match found with
  | none => Lean.throwError "split_pair: no anonymous pair in the context"
  | some fv =>
    let subgoals ← g.cases fv
    Lean.Elab.Tactic.replaceMainGoal (subgoals.toList.map (·.mvarId))

