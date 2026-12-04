import Lean
import ProofsZ.Into

/-!
# Transferring theorems about the default build to the zeroize build

For a theorem `Proofs.T` about the default build (`Impl`),

    theorem ProofsZ.T : zeroize_stmt% Proofs.T := zeroize_pf% Proofs.T

declares `ProofsZ.T`: the same statement with every function of `Impl` replaced by its counterpart in the zeroize build
(`ImplZ`), proved from `Proofs.T` and the equations below (by `Eq.mpr` and `congrArg`, one function at a time). The two
term elaborators compute the statement and the proof; the `theorem` command declares it, and the kernel checks it like
any other: a wrong replacement fails to typecheck, it cannot prove something false.

The counterpart of a function `Impl.g` is given by an equation in the environment:
- `ZEq.f : @ImplZ.f = @Impl.g` (lean/ProofsZ/Eq): `ImplZ.f`. For a function of `src/api.rs`, which has several (the
  wrapper `ImplZ.api.f`, its shim and `ImplZ.api_raw.f`), the one with the same name (the public wrapper `ImplZ.api.f`),
  and otherwise the re-exported `ImplZ.api_raw.f`.
- `ZInto.g : t = @Impl.g` (lean/ProofsZ/Into), for the by-value functions the zeroize build does not have: the term `t`
  over its in-place or `_into` replacement.
- `ZDef.d : @ProofsZ.d = @Proofs.d` (lean/ProofsZ/Defs), for a definition `Proofs.d` whose body uses functions of
  `Impl`: `ProofsZ.d := zeroize_def% Proofs.d` is its body with those functions replaced, and
  `ZDef.d := zeroize_def_eq% Proofs.d` proves it equal the same way.

The types (`Impl.*` structures, their constructors and projections) are shared by the two builds and stay.

`zeroize_stmt%` fails if the statement mentions no function of `Impl`, or one without a counterpart, or a definition of
lean/Proofs that uses one and was not transferred. `zeroize_shared T` checks that the
statement of `T` mentions no function of `Impl` (directly or through such a definition): it is about the specification
only and holds for both builds as it stands. `zeroize_excluded T "reason"` checks that `T` cannot be transferred (and
records why, for the reader).
-/

open Lean Meta Elab Command

namespace ProofsZ.Transfer

/-- `g ↦ (counterpart, proof of counterpart = g)` for every `ZEq.*`, `ZInto.*` and `ZDef.*` equation. -/
def counterparts (env : Environment) : NameMap (Expr × Name) := Id.run do
  let mut m : NameMap (Expr × Name) := {}
  let rel (x : Name) (ns : Name) := x.replacePrefix ns .anonymous
  -- The equations live in the imported modules of lean/ProofsZ: read their constants, not the whole environment.
  let mut names : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]!.getRoot == `ProofsZ then names := names ++ env.header.moduleData[i]!.constNames
  for n in names do
    let some ci := env.find? n | continue
    if (`ZEq).isPrefixOf n then
      let some (_, .const z _, .const d _) := ci.type.eq? | continue
      unless (`ImplZ).isPrefixOf z && (`Impl).isPrefixOf d do continue
      let same := rel z `ImplZ == rel d `Impl
      match m.find? d with
      | some (.const z' _, _) =>
        -- keep the one with the same name; else keep api_raw over the shim
        let same' := rel z' `ImplZ == rel d `Impl
        if !same' && (same || (`ImplZ.api_raw).isPrefixOf z) then m := m.insert d (mkConst z, n)
      | _ => m := m.insert d (mkConst z, n)
    else if (`ZInto).isPrefixOf n || (`ZDef).isPrefixOf n then
      let some (_, t, .const d _) := ci.type.eq? | continue
      if (m.find? d).isNone then m := m.insert d (t, n)
  return m

/-- Is `c` a function of `Impl` (not a type, constructor, projection or recursor, which the builds share)? -/
def isImplFun (env : Environment) (c : Name) : Bool :=
  (`Impl).isPrefixOf c && !(env.isProjectionFn c) &&
    match env.find? c with
    | some (.defnInfo _) => true
    | some (.opaqueInfo _) => true
    | _ => false

/-- The definitions of lean/Proofs that `e` uses, that have no counterpart in `m` and whose bodies use a function of
`Impl` (directly or through such definitions). -/
def implDependentsAux (env : Environment) (m : NameMap (Expr × Name)) : Nat → Expr → Array Name
  -- Out of depth: report it as a dependency, so that the caller fails rather than passes.
  | 0, _ => #[`«(walk depth exceeded)»]
  | fuel + 1, e => Id.run do
    let mut out := #[]
    for c in e.getUsedConstants do
      unless (`Proofs).isPrefixOf c do continue
      if (m.find? c).isSome then continue
      match env.find? c with
      | some (.defnInfo d) =>
        if d.value.getUsedConstants.any (isImplFun env) || !(implDependentsAux env m fuel d.value).isEmpty then
          out := out.push c
      | _ => pure ()
    return out

/-- (Through at most 16 levels of definitions of lean/Proofs, the deepest chain there being far shorter; deeper is an
error. scripts/check-zeroize-statements.sh checks the declared statements again, selecting definitions by module.) -/
def implDependents (env : Environment) (m : NameMap (Expr × Name)) (e : Expr) : Array Name :=
  implDependentsAux env m 16 e

/-- The constants of `e` to replace: functions of `Impl` and transferred definitions of lean/Proofs. -/
def toReplace (env : Environment) (m : NameMap (Expr × Name)) (e : Expr) : List Name :=
  (e.getUsedConstants.filter fun c => isImplFun env c || ((`Proofs).isPrefixOf c && (m.find? c).isSome)).toList

def missingIn (env : Environment) (m : NameMap (Expr × Name)) (e : Expr) : List Name :=
  ((e.getUsedConstants.filter (isImplFun env)).filter fun c => (m.find? c).isNone).toList

/-- Replace the constants `cs` of `stmt` by their counterparts, carrying a proof of `motive₀ stmt` along: `mk x` is the
proposition about `x` that the proof is about (`x` itself for a theorem's statement, `x = v` for a definition's value). -/
def replaceAll (m : NameMap (Expr × Name)) (cs : List Name) (stmt : Expr) (mk : Expr → MetaM Expr) (pf : Expr) :
    MetaM (Expr × Expr) := do
  let mut cur := stmt
  let mut pf := pf
  for c in cs do
    let some (z, h) := m.find? c | throwError "no counterpart for {c}"
    let cty := (← getConstInfo c).type
    let motive ← withLocalDeclD `f cty fun x => do
      mkLambdaFVars #[x] (← mk (cur.replace fun e => if e.isConstOf c then some x else none))
    -- congrArg motive (h : z = c) : motive z = motive c; Eq.mpr of it takes the proof about `cur` to one about the next
    pf ← mkEqMPR (← mkCongrArg motive (mkConst h)) pf
    cur := cur.replace fun e => if e.isConstOf c then some z else none
  return (cur, pf)

def check (m : NameMap (Expr × Name)) (n : Name) : MetaM (List Name) := do
  let env ← getEnv
  let ty := (← getConstInfo n).type
  let deps := implDependents env m ty
  unless deps.isEmpty do throwError "{n}: its statement uses {deps.toList}, which use functions of Impl"
  let cs := toReplace env m ty
  if cs.isEmpty then throwError "{n}: its statement mentions no function of Impl"
  let missing := missingIn env m ty
  unless missing.isEmpty do throwError "{n}: no zeroize counterpart for {missing}"
  return cs

/-- The statement of `ProofsZ.T` for `Proofs.T`, and its proof. -/
def transferThm (n : Name) : TermElabM (Expr × Expr) := do
  let ci ← getConstInfo n
  unless ci.levelParams.isEmpty do throwError "{n} is universe polymorphic"
  let m := counterparts (← getEnv)
  let cs ← check m n
  let (ty, pf) ← replaceAll m cs ci.type (fun x => pure x) (mkConst n)
  return (← instantiateMVars ty, ← instantiateMVars pf)

/-- The body of `ProofsZ.d` for the definition `Proofs.d`, and a proof that it equals the body of `Proofs.d`. -/
def transferDef (n : Name) : TermElabM (Expr × Expr) := do
  let .defnInfo d ← getConstInfo n | throwError "{n} is not a definition"
  unless d.levelParams.isEmpty do throwError "{n} is universe polymorphic"
  let env ← getEnv
  let m := counterparts env
  let deps := implDependents env m d.value
  unless deps.isEmpty do throwError "{n}: its body uses {deps.toList}, which use functions of Impl"
  unless (toReplace env m d.type).isEmpty do throwError "{n}: its type mentions functions of Impl"
  let missing := missingIn env m d.value
  unless missing.isEmpty do throwError "{n}: no zeroize counterpart for {missing}"
  let cs := toReplace env m d.value
  if cs.isEmpty then throwError "{n}: its body mentions no function of Impl"
  let (v, pf) ← replaceAll m cs d.value (fun x => mkEq x d.value) (← mkEqRefl d.value)
  return (← instantiateMVars v, ← instantiateMVars pf)

/-- `zeroize_stmt% Proofs.T`: the statement of `Proofs.T` about the zeroize build. -/
elab "zeroize_stmt% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  return (← transferThm n).1

elab "zeroize_pf_core% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  return (← transferThm n).2

/-- `zeroize_pf% Proofs.T`: the proof of `zeroize_stmt% Proofs.T` from `Proofs.T` (elaborated against the whole statement:
no implicit lambda is introduced for its leading implicit arguments). -/
macro "zeroize_pf% " id:ident : term => `(no_implicit_lambda% (zeroize_pf_core% $id))

/-- `zeroize_def% Proofs.d`: the body of `Proofs.d` about the zeroize build. -/
elab "zeroize_def% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  return (← transferDef n).1

/-- `zeroize_def_eq% Proofs.d`: the proof that `zeroize_def% Proofs.d` is the body of `Proofs.d`. -/
elab "zeroize_def_eq% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  return (← transferDef n).2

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

/-- `zeroize_excluded T "reason"`: `T` has no zeroize counterpart (checked: transferring it fails), for the reason
given. -/
elab "zeroize_excluded " id:ident reason:str : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  if reason.getString.trimAscii.isEmpty then throwError "{n}: give the reason it has no counterpart"
  let m := counterparts (← getEnv)
  let ok ← liftTermElabM do
    try
      let _ ← check m n
      return true
    catch _ => return false
  if ok then throwError "{n} can be transferred: declare it with zeroize_stmt% and zeroize_pf%"

/-- Development aid: for each theorem named in the list file, whether it transfers, is about the specification only, or
neither (and why). -/
elab "#zeroize_survey " path:str : command => do
  let lines ← IO.FS.lines path.getString
  let env ← getEnv
  let m := counterparts env
  for l in lines do
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" || l.startsWith "import" then continue
    let n := l.toName
    let some ci := env.find? n | IO.println s!"SURVEY {n} UNKNOWN"; continue
    let funs := ci.type.getUsedConstants.filter (isImplFun env)
    let deps := implDependents env m ci.type
    let kind := if !deps.isEmpty then s!"INDIRECT {deps.toList}"
      else if (toReplace env m ci.type).isEmpty && funs.isEmpty then "SHARED"
      else if !(missingIn env m ci.type).isEmpty then s!"MISSING {missingIn env m ci.type}"
      else "OK"
    IO.println s!"SURVEY {n} {kind}"

end ProofsZ.Transfer
