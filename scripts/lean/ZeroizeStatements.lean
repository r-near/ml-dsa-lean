/- Body of scripts/check-zeroize-statements.sh. The script writes a file that imports `ProofsZ`, appends this text, and
   runs it with `lake env lean`.

   The theorems about the zeroize build must be about it: their statements must not reach a function of the default build
   (lean/Impl). lean/ProofsZ/Transfer checks that while it builds each statement, selecting the definitions it looks into by
   name (`Proofs.*`). This is the independent check of the declared results, selecting by module: for every theorem of
   lean/headline-theorems-zeroize.txt named `ProofsZ.*` or `Proofs.*` (the transferred and the shared ones) and the four
   transferred definitions of lean/ProofsZ/Defs, it walks the constants of the statement (of the definition's type and
   body), recursing into every definition, inductive type (its constructors) and other constant declared in a module of
   lean/Proofs, lean/ProofsZ or lean/Spec, and fails on any definition declared in a module of lean/Impl other than
   Impl.Types (whose types, and their auxiliary definitions, both builds share). It also fails if the walk does not finish
   within its step budget.

   Positive control: the five Impl-level equalities that lean/ProofsZ/Into is built on (`ProofsZ.ntt_vec_into_eq`, ...) are
   statements about the default build by design; the check must find a default-build function in each, or it fails. -/
open Lean

namespace ZeroizeStatements

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

def isDefaultBuildFun (env : Environment) (c : Name) : Bool :=
  match moduleOf env c with
  | some m => m.getRoot == `Impl && m != `Impl.Types &&
      (match env.find? c with | some (.defnInfo _) => true | some (.opaqueInfo _) => true | _ => false)
  | none => false

/-- The default-build functions reached from `start`, or `none` if the walk did not finish within its budget. -/
def reached (env : Environment) (start : Array Name) : Option (Array Name) := Id.run do
  let mut todo := start
  let mut seen : NameSet := {}
  let mut bad := #[]
  for _ in [0:1000000] do
    match todo.back? with
    | none => return some bad
    | some c =>
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      if isDefaultBuildFun env c then
        bad := bad.push c
        continue
      let inScope := match moduleOf env c with
        | some m => [`Proofs, `ProofsZ, `Spec].contains m.getRoot
        | none => false
      if inScope then
        match env.find? c with
        | some (.defnInfo d) => todo := todo ++ d.value.getUsedConstants ++ d.type.getUsedConstants
        | some (.inductInfo i) =>
          todo := todo ++ i.type.getUsedConstants
          for k in i.ctors do
            if let some ci := env.find? k then todo := todo ++ ci.type.getUsedConstants
        | some ci => todo := todo ++ ci.type.getUsedConstants
        | none => pure ()
  return none

def controls : List Name :=
  [`ProofsZ.ntt_vec_into_eq, `ProofsZ.matrix_vector_ntt_into_eq, `ProofsZ.ntt_eq_in_place,
   `ProofsZ.ntt_inverse_eq_in_place, `ProofsZ.response_eq]

def defs : List Name :=
  [`ProofsZ.skWellFormedAPI, `ProofsZ.APIInternal.signInternalAPI, `ProofsZ.API.signAPI, `ProofsZ.Sign.prepSk]

end ZeroizeStatements

open ZeroizeStatements in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut errs : Array String := #[]
  let mut n := 0
  let mut names : Array Name := #[]
  for l in (← IO.FS.lines "headline-theorems-zeroize.txt") do
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" || l.startsWith "import" then continue
    let nm := l.toName
    if ((`ProofsZ).isPrefixOf nm || (`Proofs).isPrefixOf nm) && !controls.contains nm then names := names.push nm
  for nm in names do
    let some ci := env.find? nm | errs := errs.push s!"{nm}: not found"; continue
    n := n + 1
    match reached env ci.type.getUsedConstants with
    | none => errs := errs.push s!"{nm}: the walk did not finish"
    | some bad => unless bad.isEmpty do errs := errs.push s!"{nm} reaches default-build functions {bad.toList}"
  for d in defs do
    let some (.defnInfo ci) := env.find? d | errs := errs.push s!"{d}: not a definition"; continue
    n := n + 1
    match reached env (ci.value.getUsedConstants ++ ci.type.getUsedConstants) with
    | none => errs := errs.push s!"{d}: the walk did not finish"
    | some bad => unless bad.isEmpty do errs := errs.push s!"{d} reaches default-build functions {bad.toList}"
  for c in controls do
    let some ci := env.find? c | errs := errs.push s!"control {c}: not found"; continue
    match reached env ci.type.getUsedConstants with
    | some bad => if bad.isEmpty then errs := errs.push s!"control {c}: no default-build function found (the walk is blind)"
    | none => errs := errs.push s!"control {c}: the walk did not finish"
  if n < 400 then errs := errs.push s!"only {n} statements checked"
  for e in errs do IO.println s!"ZEROIZE STATEMENTS FAIL: {e}"
  unless errs.isEmpty do throwError "ZEROIZE STATEMENTS FAIL: {errs.size} problem(s)"
  IO.println s!"zeroize statements: {n} statements (transferred and shared theorems, transferred definitions) reach no function of lean/Impl; the {controls.length} controls each reach one"
  IO.println "ZEROIZE STATEMENTS OK"
