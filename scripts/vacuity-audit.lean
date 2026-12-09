/- Body of scripts/vacuity-audit.sh (the script prepends `import Lean` and the `import` lines of the theorem lists, then
   appends `#eval VacuityAudit.main`). Runs with `lake env lean` against the built Impl/Spec/Proofs libraries.

   For every name in the theorem lists it prints one line `VAC <json>` with:
   * the binder telescope of the statement (`forallTelescope`, no unfolding): data binders, and hypothesis binders (binders
     whose type is a Prop), each hypothesis with the features scripts/vacuity-audit.py classifies it by;
   * conclusion features: head constant, partial-correctness forms (`dspec`, `partialSpec`), `True`, `a = a`, conclusion
     defeq (reducible) to a hypothesis, and whether a few cheap tactics close the conclusion from the hypotheses alone without
     unfolding the definitions under test (`simp_all only []`, `assumption`, `omega`, at reducible transparency);
   * which premise-free roots (theorems of the lists whose telescope has no hypothesis) reach it, walking the constants used by
     their proof terms (`getUsedConstants`, restricted to the `Proofs` namespace, transitively);
   * which premise-free `∃ ...` theorems of the lists state exactly its hypotheses (up to reducible defeq): an existing
     satisfiability witness.
   Lines `VACROOT <json>` give, for every premise-free root, the theorems of the lists it reaches.

   Every probe runs through `probe`, which has three outcomes: yes, no, or unknown. Unknown is `timeout` (a heartbeat or
   recursion-depth limit was hit) or `error` (an exception from a probe whose failure is not an ordinary "no"; for the tactic
   probes an ordinary tactic failure is the "no"). Each unknown probe is listed in the statement's `timeouts` field as
   `<probe>:timeout` or `<probe>:error`, so a probe that ran out of budget cannot read as "not trivial"
   (scripts/vacuity-audit.py --gate fails on it unless scripts/vacuity-audit.trivial allows it).
   Env: `VACUITY_LISTS` (space-separated list files, default the four lists of `defaultLists`; the gate's self-test passes a fixture list),
   `VACUITY_FORCE_TIMEOUT` (a statement name whose probes all get a budget of one heartbeat: the self-test's forced timeout),
   `VACUITY_HB_SCALE` (multiplies every probe budget; a diagnostic, which scripts/vacuity-gate.sh unsets). -/
open Lean Meta Elab
open Aeneas Aeneas.Std

namespace VacuityAudit

/-- The theorem lists: the default build's three and the zeroize build's (lean/ImplZ, lean/ProofsZ). A name in more than one
list (the zeroize list repeats 108 spec-only `Proofs.*` names of the default lists) is analyzed once, under the first list
that names it. -/
def defaultLists : List String :=
  ["headline-theorems.txt", "fast-verify-theorems.txt", "keccak4-theorems.txt", "headline-theorems-zeroize.txt"]

/-- The root namespaces of the proofs: the default build's `Proofs` and the zeroize build's `ProofsZ` (with the namespaces of
its generated equations `ZEq`, `ZInto` and transferred definitions `ZDef`). -/
def proofRoots : List Name := [`Proofs, `ProofsZ, `ZEq, `ZInto, `ZDef]

def listFiles : IO (List String) := do
  match ← IO.getEnv "VACUITY_LISTS" with
  | some v => return (v.splitOn " ").filter (!·.isEmpty)
  | none => return defaultLists

def readList (f : String) : IO (Array Name) := do
  let s ← IO.FS.readFile f
  let mut out := #[]
  for l in s.splitOn "\n" do
    let l := String.ofList ((l.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse
    if l.isEmpty || l.startsWith "#" || l.startsWith "import " then continue
    out := out.push (l.toName)
  return out

/-- The listed names in list order, each once (first list wins). -/
def listedNames : IO (Array (Name × String)) := do
  let mut names : Array (Name × String) := #[]
  let mut seen : NameSet := {}
  for f in ← listFiles do
    for n in ← readList f do
      if seen.contains n then continue
      seen := seen.insert n
      names := names.push (n, f)
  return names

def short (s : String) (n : Nat := 400) : String := if s.length ≤ n then s else (s.take n).toString ++ "…"

def ppS (e : Expr) : MetaM String := do
  let f ← ppExpr e
  return short (toString f) 600

def interesting (n : Name) : Bool :=
  let r := n.getRoot
  proofRoots.contains r || r == `Spec || r == `Impl || r == `ImplZ || r == `Aeneas || n == ``LT.lt || n == ``LE.le || n == ``Ne || n == ``Not ||
  n == ``Eq || n == ``Iff || n == ``Option.some || n == ``Option.none || n == ``Option.isSome || n == ``List.length ||
  n == ``HMod.hMod || n == ``Dvd.dvd || n == ``Even || n == ``Odd || n == ``And || n == ``Or || n == ``Exists ||
  n == ``True || n == ``False || n == ``List.Mem

/-- Equations at type `Option _` or `RustM _` anywhere in `e` (results of spec or Rust computations). -/
def resultEqs (e : Expr) : MetaM Bool := do
  let mut found := false
  let rec go (e : Expr) (fuel : Nat) : MetaM Bool := do
    match fuel with
    | 0 => return false
    | fuel + 1 =>
    if e.isAppOfArity ``Eq 3 then
      let ty := e.getArg! 0
      let ty := ty.consumeMData
      if ty.isAppOf ``Option || ty.getAppFn.constName?.map (fun n => n.toString.endsWith "RustM") == some true then
        return true
    match e with
    | .app f a => return (← go f fuel) || (← go a fuel)
    | .forallE _ t b _ => return (← go t fuel) || (← go b fuel)
    | .lam _ t b _ => return (← go t fuel) || (← go b fuel)
    | .mdata _ b => go b fuel
    | .letE _ t v b _ => return (← go t fuel) || (← go v fuel) || (← go b fuel)
    | _ => return false
  found ← go e 64
  return found

def constsOf (e : Expr) : Array Name :=
  (e.getUsedConstants.filter interesting).toList.eraseDups.toArray

def headName (e : Expr) : String :=
  match e.consumeMData.getAppFn.constName? with
  | some n => n.toString
  | none => if e.isForall then "∀" else "?"

/-- Run `x` with its own heartbeat budget (`hb` thousand); a timeout or any other exception gives `dflt`. -/
def bounded {α} (hb : Nat) (dflt : α) (x : TermElabM α) : TermElabM α := do
  let saved ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) <| withCurrHeartbeats x)
    (fun _ => do saved.restore; pure dflt)

/-- Where `probe` records the probes whose answer is unknown, and whether this statement's probes are forced to time out. -/
structure ProbeCtx where
  log : IO.Ref (Array String)
  force : Bool
  /-- `VACUITY_HB_SCALE` (default 1): multiplies every probe budget; for measuring what a timeout hides, not for the gate.
  The budgets are ten times the spike's (bench/results/2026-12-08-vacuity-audit.md, "CI gates"): at the spike's, 42 probes
  on 33 statements timed out; at these, 25 on 22, and none of the 17 that resolved raised a flag. -/
  scale : Nat := 1

/-- Run the probe `x` with its own budget of `hb` thousand heartbeats (one heartbeat when forced). The answer is `x`'s result
when it returns. A runtime exception (`Exception.isRuntime`: the heartbeat or recursion-depth limit) records
`<label>:timeout` in `pc.log` and answers false; any other exception answers false, and also records `<label>:error` unless
`tacticFailIsNo` (for a tactic probe, a thrown error is how a tactic says it did not close the goal). The state is always
restored. -/
def probe (pc : ProbeCtx) (label : String) (hb : Nat) (tacticFailIsNo : Bool) (x : TermElabM Bool) : TermElabM Bool := do
  let saved ← saveState
  let budget := if pc.force then 1 else hb * 1000 * pc.scale
  let r ← tryCatchRuntimeEx
    (do
      let b ← withTheReader Core.Context (fun c => { c with maxHeartbeats := budget }) <| withCurrHeartbeats x
      pure (if b then "yes" else "no"))
    (fun e => pure (if e.isRuntime then "timeout" else if tacticFailIsNo then "no" else "error"))
  saved.restore
  if r == "timeout" || r == "error" then pc.log.modify (·.push s!"{label}:{r}")
  return r == "yes"

/-- `closes`, through `probe`. -/
def closesP (pc : ProbeCtx) (label : String) (concl : Expr) (tac : TSyntax `tactic) (hb : Nat := 200000) : TermElabM Bool :=
  probe pc label hb true do
    let g ← mkFreshExprMVar concl
    let rest ← Term.withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.evalTactic tac)
    let pf ← instantiateMVars g
    return rest.isEmpty && !pf.hasSorry && !pf.hasSyntheticSorry && !(← hasAssignableMVar pf)

/-- `∃ data, H₁ ∧ … ∧ Hₖ` from a telescope (none if a binder depends on a hypothesis proof). -/
def existsOfTelescope (xs : Array Expr) : MetaM (Option Expr) := do
  let mut data := #[]
  let mut hyps := #[]
  for x in xs do
    let t ← inferType x
    if ← isProp t then hyps := hyps.push x else data := data.push x
  for x in xs do
    let t ← inferType x
    for h in hyps do
      if t.containsFVar h.fvarId! then return none
  let body := mkAndN (← hyps.toList.mapM inferType)
  let mut e := body
  for x in data.reverse do
    let lam ← mkLambdaFVars #[x] e
    e ← mkAppM ``Exists #[lam]
  return some e

structure Info where
  decl : Name
  list : String
  nData : Nat
  hyps : Array Json
  nHyps : Nat
  /-- hypotheses inside conjuncts of the conclusion (`∀ F b, Spec… = some b → …`) -/
  nInner : Nat
  concl : Json
  exType : Option Expr
  /-- probes whose answer is unknown (`<probe>:timeout` / `<probe>:error`) -/
  timeouts : Array String
  forced : Bool

partial def splitAnd (e : Expr) : List Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then splitAnd (e.getArg! 0) ++ splitAnd (e.getArg! 1) else [e]

def isWP (b : Expr) : Option String :=
  if b.isAppOfArity ``Aeneas.Std.WP.spec 3 then some "spec"
  else if b.isAppOfArity ``Aeneas.Std.WP.dspec 3 then some "dspec"
  else none

/-- For `spec x p` / `dspec x p`: does `∀ r, p r` follow from the hypotheses in context alone (and the type bounds)? -/
def postTrivial (pc : ProbeCtx) (label : String) (b : Expr) : TermElabM Bool := do
  let some _ := isWP b | return false
  let α := b.getArg! 0
  let p := b.getArg! 2
  let g ← withLocalDeclD `r α fun r => do mkForallFVars #[r] (mkApp p r).headBeta
  closesP pc label g (← `(tactic| (intros; first | trivial | (simp_all; done) | omega))) 200000

/-- For `spec x p` / `dspec x p`: the postcondition does not mention its result (anneal's "property ignores its Program"
check): the conclusion then says only that `x` returns `ok`. -/
def postIgnoresResult (b : Expr) : MetaM Bool := do
  let some _ := isWP b | return false
  let p := (b.getArg! 2).consumeMData
  let α := b.getArg! 0
  withLocalDeclD `r α fun r => do
    let body ← whnfR (mkApp p r).headBeta
    let body ← instantiateMVars body
    return !(body.containsFVar r.fvarId!)

def bi (ld : LocalDecl) : String :=
  if ld.binderInfo.isInstImplicit then "inst" else if ld.binderInfo.isExplicit then "explicit" else "implicit"

def hypJson (x : Expr) : TermElabM Json := do
  let t ← inferType x
  let ld ← x.fvarId!.getDecl
  let (inner, innerBinders) ← forallTelescope t fun ys b => return (b, ys.size)
  return Json.mkObj [
    ("name", toJson ld.userName.toString), ("pp", toJson (← ppS t)), ("head", toJson (headName inner)),
    ("binders", toJson innerBinders), ("consts", toJson ((constsOf t).map toString)), ("resultEq", toJson (← resultEqs t)),
    ("bi", toJson (bi ld))]

def conjJson (pc : ProbeCtx) (i : Nat) (c : Expr) : TermElabM (Json × Nat) := do
  forallTelescope c fun ys b => do
    let mut hs := #[]
    for y in ys do
      if ← isProp (← inferType y) then hs := hs.push (← hypJson y)
    let pt ← postTrivial pc s!"conj{i}:postTrivial" b
    let pign ← probe pc s!"conj{i}:postIgnoresResult" 20000 false (postIgnoresResult b)
    return (Json.mkObj [("pp", toJson (← ppS c)), ("head", toJson (headName b)), ("nBinders", toJson ys.size),
      ("hyps", Json.arr hs), ("wp", toJson ((isWP b).getD "")), ("postTrivial", toJson pt), ("postIgnoresResult", toJson pign),
      ("resultEq", toJson (← resultEqs b))], hs.size)

def analyze (env : Environment) (n : Name) (list : String) (forceName : String) : TermElabM (Option Info) := do
  let some ci := env.find? n | return none
  let scale := ((← IO.getEnv "VACUITY_HB_SCALE").bind (·.toNat?)).getD 1
  let pc : ProbeCtx := { log := ← IO.mkRef #[], force := forceName == n.toString, scale }
  forallTelescope ci.type fun xs body => do
    let mut hyps := #[]
    let mut nData := 0
    let mut hypTypes := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then
        hyps := hyps.push (← hypJson x)
        hypTypes := hypTypes.push t
      else nData := nData + 1
    -- conclusion features
    let isTrue := body.consumeMData.isConstOf ``True
    let reflEq := body.isAppOfArity ``Eq 3 && (body.getArg! 1) == (body.getArg! 2)
    let mut eqHyp := false
    let mut hi := 0
    for t in hypTypes do
      if ← probe pc s!"defeqHyp{hi}" 20000 false (withReducible (withNewMCtxDepth (isDefEq t body))) then eqHyp := true
      hi := hi + 1
    let cs := body.getUsedConstants
    let partialForm := cs.contains ``Aeneas.Std.WP.dspec || cs.any (fun c => c.toString.endsWith "partialSpec")
    let totalSpec := cs.contains ``Aeneas.Std.WP.spec
    let tTriv ← closesP pc "closesTrivial" body (← `(tactic| first | trivial | assumption))
    let tSimp ← closesP pc "closesSimpAllOnly" body (← `(tactic| (simp_all only []; done)))
    let tOmega ← closesP pc "closesOmega" body (← `(tactic| omega)) 50000
    let mut conj := #[]
    let mut nInner := 0
    let mut cj := 0
    for c in splitAnd body do
      let (j, k) ← conjJson pc cj c
      conj := conj.push j
      nInner := nInner + k
      cj := cj + 1
    let concl := Json.mkObj [
      ("pp", toJson (← ppS body)), ("head", toJson (headName body)), ("consts", toJson ((constsOf body).map toString)),
      ("isTrue", toJson isTrue), ("reflEq", toJson reflEq), ("defeqHyp", toJson eqHyp), ("partialForm", toJson partialForm),
      ("totalSpec", toJson totalSpec), ("closesTrivial", toJson tTriv), ("closesSimpAllOnly", toJson tSimp),
      ("closesOmega", toJson tOmega), ("conjuncts", Json.arr conj),
      ("resultEq", toJson (← resultEqs body)), ("isExists", toJson (body.consumeMData.isAppOf ``Exists))]
    let exT ← if hyps.isEmpty then pure none else existsOfTelescope xs
    return some { decl := n, list, nData, hyps, nHyps := hyps.size, nInner, concl, exType := exT, timeouts := ← pc.log.get,
                  forced := pc.force }

/-- Transitive closure of the constants under `proofRoots` used by `root` (type and value). -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | n :: rest =>
      todo := rest
      let some ci := env.find? n | continue
      for u in ci.getUsedConstantsAsSet.toList do
        unless proofRoots.contains u.getRoot do continue
        if seen.contains u then continue
        seen := seen.insert u
        todo := u :: todo
  return seen

def main : TermElabM Unit := do
  let env ← getEnv
  let names ← listedNames
  let forceName := (← IO.getEnv "VACUITY_FORCE_TIMEOUT").getD ""
  let mut infos : Array Info := #[]
  for (n, f) in names do
    let r ← tryCatchRuntimeEx (do
        match ← analyze env n f forceName with
        | none => IO.println s!"VACMISSING {n}"; pure none
        | some i => pure (some i))
      (fun e => do IO.println s!"VACERR {n} {← e.toMessageData.toString}"; pure none)
    if let some i := r then infos := infos.push i
  -- premise-free roots and their closures
  let roots := infos.filter (·.nHyps == 0)
  let listed : NameSet := infos.foldl (fun s i => s.insert i.decl) {}
  let mut reachedBy : Std.HashMap Name (Array Name) := {}
  for r in roots do
    let c := closure env r.decl
    let hits := c.toList.filter (fun m => listed.contains m && m != r.decl)
    IO.println s!"VACROOT {(Json.mkObj [("root", toJson r.decl.toString), ("reaches", toJson (hits.map toString))]).compress}"
    for h in hits do
      reachedBy := reachedBy.insert h ((reachedBy.getD h #[]).push r.decl)
  -- existing satisfiability theorems: premise-free roots whose statement is an ∃
  let exRoots := roots.filter (fun r => (r.concl.getObjValAs? Bool "isExists").toOption == some true)
  for i in infos do
    let mut sat := #[]
    let scale := ((← IO.getEnv "VACUITY_HB_SCALE").bind (·.toNat?)).getD 1
    let pc : ProbeCtx := { log := ← IO.mkRef i.timeouts, force := i.forced, scale }
    if let some ex := i.exType then
      for r in exRoots do
        let some rci := env.find? r.decl | continue
        let ok ← probe pc s!"satisfiableBy:{r.decl}" 20000 false (withReducible (withNewMCtxDepth (isDefEq rci.type ex)))
        if ok then sat := sat.push r.decl.toString
    let j := Json.mkObj [
      ("name", toJson i.decl.toString), ("list", toJson i.list), ("nData", toJson i.nData), ("nHyps", toJson i.nHyps), ("nInner", toJson i.nInner),
      ("hyps", Json.arr i.hyps), ("concl", i.concl),
      ("reachedBy", toJson ((reachedBy.getD i.decl #[]).map toString)), ("satisfiableBy", toJson sat),
      ("timeouts", toJson (← pc.log.get)), ("forcedTimeout", toJson i.forced)]
    IO.println s!"VAC {j.compress}"
  IO.println s!"VACDONE {infos.size}"


/-! ## Witness mode (`scripts/vacuity-audit.sh --witness`)

For every statement of the lists with a hypothesis, try to build a concrete instance: walk the binders in order; a data binder
becomes a metavariable; a hypothesis is solved by (1) unifying a `Params.Std`/`Params.Valid` hypothesis with the standard
set of the current profile, (2) evaluating the closed side of an `Option`/`RustM` equation (`whnf`) and unifying, (3) cheap
tactics that may assign the metavariables (`constructor`, `rfl`), (4) assigning the remaining metavariables a default
value and running `decide +kernel` and a few arithmetic tactics. Profiles: the parameter set (44, 65, 87) and the value of a
`Nat` binder (0, 1, 512). A success is added to the environment with `addDecl` as
`VacuityWitness.<name> : H₁[v] ∧ … ∧ Hₖ[v]` (a closed proposition: the kernel checks it) and its axioms are printed. -/

def setNames : Array (Name × Name × Name) :=
  #[(`Spec.ML_DSA_44, `Impl.params.ML_DSA_44, `Proofs.ML_DSA_44_std),
    (`Spec.ML_DSA_65, `Impl.params.ML_DSA_65, `Proofs.ML_DSA_65_std),
    (`Spec.ML_DSA_87, `Impl.params.ML_DSA_87, `Proofs.ML_DSA_87_std)]

structure Profile where
  sp : Expr
  ip : Expr
  /-- `Params.Std ip K L sp` for the set -/
  std : Expr
  natD : Nat
  label : String

def mkProfiles : MetaM (Array Profile) := do
  let mut out := #[]
  for (s, i, w) in setNames do
    let some wci := (← getEnv).find? w | continue
    -- `params.ML_DSA_65`/`87` are `@[irreducible]`: unfold at transparency `all`
    let ipv ← withTransparency .all (whnf (mkConst i))
    unless ipv.getAppFn.constName?.map (fun c => c.toString.endsWith "RustM.ok") == some true do continue
    let ipVal := ipv.appArg!
    -- wci.type = ∃ ip, params.X = ok ip ∧ Params.Std ip K L sp
    let lam := wci.type.appArg!
    let body := (lam.bindingBody!.instantiate1 ipVal)
    let std := body.appArg!
    for n in [0, 1, 512] do
      out := out.push { sp := mkConst s, ip := ipVal, std, natD := n, label := s!"{s}/nat={n}" }
  return out

def defaultFor (T : Expr) (p : Profile) : MetaM (Option Expr) := do
  let T ← instantiateMVars T
  if T.isConstOf ``Nat then return some (mkNatLit p.natD)
  if T.isConstOf ``Spec.Params then return some p.sp
  if T.isConstOf ``Impl.params.Params then return some p.ip
  if T.isAppOfArity ``Aeneas.Std.Array 2 then
    if let some d ← (try some <$> mkAppOptM ``Inhabited.default #[T.getArg! 0, none] catch _ => pure none) then
      return some (← mkAppM ``Aeneas.Std.Array.repeat #[T.getArg! 1, d])
  try return some (← mkAppOptM ``Inhabited.default #[T, none]) catch _ => return none

def witnessTac : TermElabM (TSyntax `tactic) := `(tactic| first
  | (decide +kernel)
  | exact ⟨by constructor <;> decide +kernel, Proofs.stdParams_44⟩
  | exact ⟨by constructor <;> decide +kernel, Proofs.stdParams_65⟩
  | exact ⟨by constructor <;> decide +kernel, Proofs.stdParams_87⟩
  | (constructor <;> decide +kernel)
  | exact Proofs.stdParams_44 | exact Proofs.stdParams_65 | exact Proofs.stdParams_87
  | exact Proofs.stdGamma2_44 | exact Proofs.stdGamma2_65 | exact Proofs.stdGamma2_87
  | exact Proofs.stdSig_44 | exact Proofs.stdSig_65 | exact Proofs.stdSig_87
  | exact Proofs.Sign.signBuf_44 | exact Proofs.Sign.signBuf_65 | exact Proofs.Sign.signBuf_87
  | rfl
  | (simp; done)
  | omega
  | (intros; omega)
  | (intros; simp_all; done)
  | (intros; decide +kernel)
  | (constructor <;> first | rfl | (decide +kernel) | (intros; omega) | (simp; done)))

/-- Tactics that may assign metavariables of the goal (outputs such as `p` in `Repr a p`). -/
def assignTac : TermElabM (TSyntax `tactic) := `(tactic| first
  | rfl
  | (constructor <;> first | rfl | (decide +kernel) | (simp; done)))

def solveWith (d : Expr) (tac : TSyntax `tactic) (hb : Nat) : TermElabM (Option Expr) := do
  bounded hb none do
    let g ← mkFreshExprMVar d
    let rest ← Term.withoutErrToSorry <| Tactic.run g.mvarId! (Tactic.evalTactic tac)
    let pf ← instantiateMVars g
    if rest.isEmpty && !pf.hasSorry && !pf.hasSyntheticSorry then return some pf else return none

def fillDefaults (e : Expr) (p : Profile) : MetaM Bool := do
  let ms ← getMVars (← instantiateMVars e)
  for m in ms do
    if ← m.isAssigned then continue
    let some v ← defaultFor (← m.getType) p | return false
    unless ← isDefEq (mkMVar m) v do return false
  return true

/-- Elaborate a term written as text (used for literals such as `4#usize` and zero slices). -/
def elabStr (str : String) (expected? : Option Expr := none) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term str with
    | .ok s => pure s
    | .error e => throwError e
  let e ← Term.withoutErrToSorry do
    let e ← Term.elabTerm stx expected?
    Term.synthesizeSyntheticMVarsNoPostponing
    pure e
  let e ← instantiateMVars e
  if e.hasSorry || e.hasSyntheticSorry then throwError "elabStr: sorry"
  return e

def evalNatE (c : Expr) : TermElabM (Option Nat) := do
  bounded 5000 none do
    if let some n ← ((evalNat c).run : MetaM (Option Nat)) then return some n
    let r ← withTransparency .all (Meta.reduce c)
    return r.nat? <|> r.rawNatLit?

def scalarSuffix (T : Expr) : MetaM (Option String) := do
  let T ← whnfR (← instantiateMVars T)
  let some c := T.getAppFn.constName? | return none
  if c == ``Aeneas.Std.UScalar || c == ``Aeneas.Std.IScalar then
    let ty := (T.getArg! 0).constName?.map (fun n => n.toString) |>.getD ""
    let base := ty.splitOn "." |>.getLast!
    return some (base.toLower)
  return none

/-- `o` (the side with a metavariable) must have the value `n`: assign the metavariable when `o` is `↑?x` (a scalar),
`?l.length`, `?s.length`, `(↑?s).length` or `(bytes ?s).length`. -/
partial def assignValue (o : Expr) (n : Nat) : TermElabM Bool := do
  let o ← instantiateMVars o
  let o := o.consumeMData
  let fn := o.getAppFn.constName?.getD .anonymous
  let lastArg := if o.isApp then o.appArg! else o
  let isMV (e : Expr) : MetaM Bool := do
    let e ← instantiateMVars e
    return e.isMVar && !(← e.mvarId!.isAssigned)
  -- scalar value
  if (fn == ``Aeneas.Std.UScalar.val || fn == ``Aeneas.Std.IScalar.val ) && (← isMV lastArg) then
    let some suf ← scalarSuffix (← inferType lastArg) | return false
    let v ← try elabStr s!"({n}#{suf})" (← inferType lastArg) catch _ => return false
    return ← isDefEq lastArg v
  if fn == ``List.length then
    let x := lastArg.consumeMData
    if ← isMV x then
      let T ← whnfR (← inferType x)
      let α := T.appArg!
      let some d ← (try some <$> mkAppOptM ``Inhabited.default #[α, none] catch _ => pure none) | return false
      return ← isDefEq x (← mkAppM ``List.replicate #[mkNatLit n, d])
    let inner := if x.isApp then x.appArg! else x
    let xfn := x.getAppFn.constName?.getD .anonymous
    if (xfn == ``Subtype.val || xfn == ``Proofs.bytes) && (← isMV inner) then
      return ← assignSlice inner n
    return false
  if fn == ``Aeneas.Std.Slice.length && (← isMV lastArg) then
    return ← assignSlice lastArg n
  return false
where
  assignSlice (s : Expr) (n : Nat) : TermElabM Bool := do
    let v ← try elabStr s!"(⟨List.replicate {n} 0#u8, by have := Aeneas.Std.Usize.cMax_bound_concrete.1; rw [List.length_replicate]; omega⟩ : Aeneas.Std.Slice Aeneas.Std.U8)" (← inferType s)
      catch _ => return false
    isDefEq s v

/-- Values forced by a hypothesis, before any default is chosen: `Params.Std`/`Params.Valid` against the profile, `o = c` and
`c = o` with `c` closed (a scalar value or a length), `c < o` and `c ≤ o` (a length just above the bound). -/
def inferFrom (d : Expr) (p : Profile) : TermElabM Unit := do
  let d ← instantiateMVars d
  if !d.hasMVar then return
  let h := d.getAppFn.constName?
  if h == some ``Proofs.Params.Std || h == some ``Proofs.Params.Valid then
    let tmpl := if h == some ``Proofs.Params.Std then p.std else mkAppN (mkConst ``Proofs.Params.Valid) p.std.getAppArgs
    discard <| bounded 2000 false (isDefEq d tmpl)
    return
  let try2 (o c : Expr) (k : Nat → Nat) : TermElabM Unit := do
    if (← instantiateMVars c).hasMVar then return
    let some n ← evalNatE c | return
    discard <| bounded 5000 false (assignValue o (k n))
  if d.isAppOfArity ``Eq 3 then
    let l := d.getArg! 1
    let r := d.getArg! 2
    if l.hasMVar && !r.hasMVar then try2 l r id
    else if r.hasMVar && !l.hasMVar then try2 r l id
  else if d.isAppOfArity ``LT.lt 4 then
    let l := d.getArg! 2
    let r := d.getArg! 3
    if r.hasMVar && !l.hasMVar then try2 r l (· + 1)
  else if d.isAppOfArity ``LE.le 4 then
    let l := d.getArg! 2
    let r := d.getArg! 3
    if r.hasMVar && !l.hasMVar then try2 r l id

def solveHyp (d : Expr) (p : Profile) : TermElabM (Option Expr) := do
  inferFrom d p
  let d ← instantiateMVars d
  -- (1) the parameter bundle
  let h := d.getAppFn.constName?
  if h == some ``Proofs.Params.Std || h == some ``Proofs.Params.Valid then
    let tmpl := if h == some ``Proofs.Params.Std then p.std else mkAppN (mkConst ``Proofs.Params.Valid) p.std.getAppArgs
    discard <| bounded 2000 false (isDefEq d tmpl)
  -- (2) evaluate the closed side of an equation at Option/RustM
  let d ← instantiateMVars d
  if d.isAppOfArity ``Eq 3 && d.hasMVar then
    let lhs := d.getArg! 1
    let rhs := d.getArg! 2
    let (closed, open_) := if lhs.hasMVar then (rhs, lhs) else (lhs, rhs)
    if !closed.hasMVar && open_.hasMVar then
      let ok ← bounded 20000 false do
        let v ← whnfD closed
        isDefEq open_ v
      if ok then
        let d ← instantiateMVars d
        if !d.hasMVar then return some (mkApp2 (mkConst ``Eq.refl [← getLevel (d.getArg! 0)]) (d.getArg! 0) closed)
  -- (3) tactics that may assign outputs
  let d ← instantiateMVars d
  if d.hasMVar then
    if let some pf ← solveWith d (← assignTac) 20000 then
      if !(← instantiateMVars pf).hasMVar then return some pf
  -- (4) defaults, then the closing tactics
  let d ← instantiateMVars d
  unless ← fillDefaults d p do return none
  let d ← instantiateMVars d
  solveWith d (← witnessTac) 20000

/-- `solveHyp`, and when it fails, split the goal: `∧`, a one-constructor `Prop` structure (`Repr`, `Params.Valid`,
`StdParams`, ...), `∨` (left, then right), or unfold a definition of `Proofs`/`Spec` (`Canonical`, `StdGamma2`, ...). -/
partial def solveProp (d : Expr) (p : Profile) (depth : Nat) : TermElabM (Option Expr) := do
  if let some pf ← solveHyp d p then return some pf
  if depth == 0 then return none
  let d ← instantiateMVars d
  let env ← getEnv
  let fn := d.getAppFn
  let some c := fn.constName? | return none
  if c == ``Or && d.getAppNumArgs == 2 then
    let saved ← saveState
    if let some pa ← solveProp (d.getArg! 0) p (depth - 1) then
      return some (mkApp3 (mkConst ``Or.inl) (← instantiateMVars (d.getArg! 0)) (← instantiateMVars (d.getArg! 1)) pa)
    saved.restore
    if let some pb ← solveProp (d.getArg! 1) p (depth - 1) then
      return some (mkApp3 (mkConst ``Or.inr) (← instantiateMVars (d.getArg! 0)) (← instantiateMVars (d.getArg! 1)) pb)
    return none
  if isStructure env c then
    let some (.inductInfo iv) := env.find? c | return none
    let [ctorName] := iv.ctors | return none
    let some (.ctorInfo ctor) := env.find? ctorName | return none
    let us := fn.constLevels!
    let ps := d.getAppArgs
    if ps.size != ctor.numParams then return none
    let mut ty ← instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams us) ps
    let mut args := ps
    for _ in [0:ctor.numFields] do
      match ty.consumeMData with
      | .forallE _ fd b _ =>
        let fd ← instantiateMVars fd
        if ← isProp fd then
          let some pf ← solveProp fd p (depth - 1) | return none
          args := args.push pf
          ty := b.instantiate1 pf
        else
          let m ← mkFreshExprMVar fd
          unless ← fillDefaults m p do return none
          args := args.push m
          ty := b.instantiate1 m
      | _ => return none
    return some (← instantiateMVars (mkAppN (mkConst ctor.name us) args))
  if (proofRoots.contains c.getRoot || c.getRoot == `Spec) then
    if let some d' ← (try withTransparency .all (unfoldDefinition? d) catch _ => pure none) then
      return ← solveProp d' p (depth - 1)
  return none

partial def mkAndIntroN' (ps : List (Expr × Expr)) : MetaM (Expr × Expr) := do
  match ps with
  | [] => return (mkConst ``True, mkConst ``True.intro)
  | [(t, p)] => return (t, p)
  | (t, p) :: rest =>
    let (t', p') ← mkAndIntroN' rest
    return (mkAnd t t', mkApp4 (mkConst ``And.intro) t t' p p')

def tryProfile (ci : ConstantInfo) (p : Profile) : TermElabM (Except String (Expr × Expr)) := do
  let mut ty := ci.instantiateTypeLevelParams (ci.levelParams.map fun _ => Level.zero)
  let mut hypMs : Array (Name × Expr) := #[]
  repeat
    match ty.consumeMData with
    | .forallE n d b _ =>
      let d ← instantiateMVars d
      if ← isProp d then
        let m ← mkFreshExprMVar d .syntheticOpaque n
        hypMs := hypMs.push (n, m)
        ty := b.instantiate1 m
      else
        let m ← mkFreshExprMVar d (userName := n)
        ty := b.instantiate1 m
    | _ => break
  -- pre-pass: values forced by the hypotheses, in order, twice
  for _ in [0:2] do
    for (_, m) in hypMs do
      inferFrom (← m.mvarId!.getType) p
  let mut hyps : Array (Expr × Expr) := #[]
  let mut idx := 0
  for (n, m) in hypMs do
    let d ← instantiateMVars (← m.mvarId!.getType)
    match ← solveProp d p 6 with
    | some pf =>
      m.mvarId!.assign pf
      hyps := hyps.push (d, pf)
    | none => return .error s!"hyp #{idx} `{n}`: {← ppS (← instantiateMVars d)}"
    idx := idx + 1
  let hs ← hyps.toList.mapM fun (t, pf) => return (← instantiateMVars t, ← instantiateMVars pf)
  let (t, pf) ← mkAndIntroN' hs
  if t.hasMVar || pf.hasMVar then return .error "unassigned metavariables in the instance"
  return .ok (t, pf)

/-- `VmHWM`, `VmRSS` and `VmPeak` (kB) of this process from `/proc/self/status` (Linux; empty elsewhere). -/
def memStatus : IO String := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    let pick (k : String) : String :=
      match (s.splitOn "\n").find? (·.startsWith (k ++ ":")) with
      | some l => String.ofList ((l.toList.drop (k.length + 1)).filter Char.isDigit)
      | none => "?"
    return s!"hwm={pick "VmHWM"} rss={pick "VmRSS"} vmpeak={pick "VmPeak"}"
  catch _ => return ""

/-- `VmRSS` of this process in kB (Linux), if readable. -/
def vmRssKb : IO (Option Nat) := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    match (s.splitOn "\n").find? (·.startsWith "VmRSS:") with
    | some l => return (String.ofList ((l.toList.drop 6).filter Char.isDigit)).toNat?
    | none => return none
  catch _ => return none

/-- Env: `VACUITY_RESTART_KB`: after a statement, if the resident size is above this many kB, print `VACWITRESTART` and exit,
so scripts/vacuity-audit.sh starts a fresh process for the rest (memory a statement leaves behind cannot then push a later
statement over the cap; 1 gives one process per statement). `VACUITY_OUT` (a file the lines are appended to and flushed, so a crash keeps them), `VACUITY_SHARD` (`i/n`: only
the statements whose index is `i` mod `n`), `VACUITY_SKIPFILE` (a file of names to skip, one per line: the ones done and the one a killed run was on). -/
def witnessMain : TermElabM Unit := do
  let env ← getEnv
  let outPath := (← IO.getEnv "VACUITY_OUT").getD "vacuity-witness.out"
  let h ← IO.FS.Handle.mk outPath .append
  let emit (s : String) : IO Unit := do h.putStrLn s; h.flush
  let shard := (← IO.getEnv "VACUITY_SHARD").getD "0/1"
  let (si, sn) := match shard.splitOn "/" with
    | [a, b] => (a.toNat!, b.toNat!)
    | _ => (0, 1)
  let skipFile := (← IO.getEnv "VACUITY_SKIPFILE").getD ""
  let skip ← if skipFile.isEmpty then pure [] else do pure ((← IO.FS.readFile skipFile).splitOn "\n")
  let restartKb := ((← IO.getEnv "VACUITY_RESTART_KB").bind (·.toNat?)).getD 0
  let profiles ← mkProfiles
  emit s!"VACWITPROFILES {profiles.size} shard={shard}"
  let mut nOk := 0
  let mut nFail := 0
  let mut idx := 0
  for (n, _) in ← listedNames do
    idx := idx + 1
    if idx % sn != si then continue
    -- done in an earlier process of this run, or seeded (its line is already in the output)
    if skip.contains n.toString then continue
    let some ci := env.find? n | emit s!"VACWIT missing {n}"; continue
    let (nh, hasNat, hasSet) ← forallTelescope ci.type fun xs _ => do
      let mut k := 0
      let mut hn := false
      let mut hs := false
      for x in xs do
        let t ← inferType x
        if ← isProp t then k := k + 1
        else
          if t.isConstOf ``Nat then hn := true
          if t.isConstOf ``Spec.Params || t.isConstOf ``Impl.params.Params then hs := true
      return (k, hn, hs)
    if nh == 0 then continue
    emit s!"VACWIT start {n}"
    let profiles := profiles.filter fun p =>
      (hasNat || p.natD == 0) && (hasSet || p.label.startsWith "Spec.ML_DSA_44")
    let mut done := false
    let mut lastErr := ""
    for p in profiles do
      if done then break
      let saved ← saveState
      let r ← tryCatchRuntimeEx (tryProfile ci p) (fun e => do return .error s!"exception: {← e.toMessageData.toString}")
      match r with
      | .error e => saved.restore; lastErr := s!"{p.label}: {e}"
      | .ok (t, pf) =>
        let wname := `VacuityWitness ++ n
        let decl := Declaration.thmDecl { «name» := wname, levelParams := [], type := t, value := pf }
        let added ← tryCatchRuntimeEx
          (withTheReader Core.Context (fun c => { c with maxHeartbeats := 100000 * 1000 }) <| withCurrHeartbeats do
            addDecl decl; pure (none : Option String))
          (fun e => do return some (← e.toMessageData.toString))
        match added with
        | some err => saved.restore; lastErr := s!"{p.label}: kernel rejected: {short err 300}"
        | none =>
          let axs ← collectAxioms wname
          let std := [``propext, ``Classical.choice, ``Quot.sound]
          if axs.all (std.contains ·) then
            emit s!"VACWIT ok {n} {p.label} axioms={axs.toList} hyps={hyps_count t}"
            nOk := nOk + 1
            done := true
          else
            -- the declaration stays in the environment under its name, but it is not a witness
            lastErr := s!"{p.label}: nonstandard axioms {axs.toList}"
    unless done do
      emit s!"VACWIT fail {n} {(short lastErr 600).replace "\n" " "}"
      nFail := nFail + 1
    -- memory after the statement (kB); VmHWM only grows within one process, so its steps show which statements drive
    -- the peak of a shard
    emit s!"VACWITMEM {n} {← memStatus}"
    if restartKb > 0 then
      if let some rss ← vmRssKb then
        if rss > restartKb then
          emit s!"VACWITRESTART after {n} rss={rss}"
          IO.Process.exit 0
  emit s!"VACWITDONE ok={nOk} fail={nFail} shard={shard}"
where
  hyps_count (t : Expr) : Nat := (splitAnd t).length

end VacuityAudit
