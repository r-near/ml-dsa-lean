/- Body of scripts/statement-pin.sh. The script writes a driver that imports `Lean` and the modules named by the `import`
   lines of the theorem lists, appends this text, and ends it with one `#eval` of `StatementPin.run` (or, to show the new
   statements of changed theorems, `StatementPin.pp`) with the file paths and module roots written in as literals, so
   nothing here reads the process environment.

   `run names out deep leaf`: for every name in the file NAMES (one per line) it writes to the file OUT
     R <tab> name <tab> kind <tab> level params <tab> serialization of the kernel type <tab> closure (comma separated)
       <tab> every constant the type names (comma separated) <tab> the constants its conclusion names (after the leading
       binders: what the theorem states, not what it assumes)
   once per constant of a closure
     K <tab> name <tab> kind <tab> level params <tab> serialization (type, and the value of a definition)
   one line per extracted API function (every constant directly under `Impl.api`; for the zeroize build, every constant
   directly under `ImplZ.api` (the stack-clearing wrappers) or `ImplZ.api_raw` (src/api.rs as the private module behind
   them), when lean/ImplZ is imported)
     I <tab> name
   and a last line `Z <tab> number of R lines <tab> number of K lines`, so a truncated dump is detected.
   The closure is every constant reachable from the type through the types of theorems and the types and values of
   definitions, restricted to the workspace modules whose root is in DEEP (Spec, Proofs, SpecTests, ProofsZ). Constants of
   other modules are leaves, named in the serialization only: Impl and ImplZ are pinned by scripts/extract_hash.py, and the Lake packages
   and the toolchain by scripts/check-lake-config.py. A constant of a module whose root is in neither DEEP nor LEAF is an
   error, so a new library cannot slip into a statement unnoticed.
   The serialization is a DAG (one line per distinct subterm), so its size is linear in the term; binder names and
   metadata are dropped (they do not change the kernel term's meaning). Python (scripts/statement_pin.py) computes the
   sha256 digests. The last line of output is `PIN DUMP OK` only if every name was found and the dump was written.

   `pp names out`: for every name, `P <tab> name <tab> the pretty-printed type` (newlines, tabs and backslashes escaped),
   then `PIN PP OK`. Only run when a pin differs, so that the reviewer sees the new statement and not only a digest. -/
open Lean

namespace StatementPin

structure S where
  ids : Std.HashMap Expr Nat := {}
  out : Array String := #[]

partial def lvl : Level → String
  | .zero => "0"
  | .succ l => s!"s({lvl l})"
  | .max a b => s!"m({lvl a},{lvl b})"
  | .imax a b => s!"i({lvl a},{lvl b})"
  | .param n => s!"p({n})"
  | .mvar _ => "?"

def bi : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

partial def ser (e : Expr) : StateT S (Except String) Nat := do
  if let some k := (← get).ids[e]? then return k
  let node ← match e with
    | .bvar i => pure s!"b{i}"
    | .sort l => pure s!"S{lvl l}"
    | .const n ls => pure s!"C{n}[{",".intercalate (ls.map lvl)}]"
    | .app f a => do pure s!"A{← ser f},{← ser a}"
    | .lam _ t b i => do pure s!"L{bi i},{← ser t},{← ser b}"
    | .forallE _ t b i => do pure s!"P{bi i},{← ser t},{← ser b}"
    | .letE _ t v b nd => do pure s!"E{nd},{← ser t},{← ser v},{← ser b}"
    | .lit (.natVal n) => pure s!"N{n}"
    | .lit (.strVal s) => pure s!"T{s.quote}"
    | .mdata _ x => do return (← ser x)
    | .proj s i x => do pure s!"J{s},{i},{← ser x}"
    | .fvar _ | .mvar _ => throw s!"free or meta variable in a closed term: {e}"
  let k := (← get).out.size
  modify fun st => { st with ids := st.ids.insert e k, out := st.out.push node }
  return k

/-- Canonical text of the terms ES (shared numbering), `|`-separated nodes. -/
def serAll (es : List Expr) : Except String String := do
  let (roots, st) ← (es.mapM ser).run {}
  return s!"{"|".intercalate st.out.toList}#{",".intercalate (roots.map toString)}"

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- The terms of CI that the pin covers: the type, plus the value of a definition (not the proof of a theorem). -/
def terms (ci : ConstantInfo) : List Expr :=
  match ci with
  | .defnInfo d => [d.type, d.value]
  | .opaqueInfo d => [d.type, d.value]
  | _ => [ci.type]

/-- Further constants that define CI's meaning: an inductive's constructors, a constructor's or recursor's inductive. -/
def related (ci : ConstantInfo) : List Name :=
  match ci with
  | .inductInfo d => d.ctors ++ d.all
  | .ctorInfo d => [d.induct]
  | .recInfo d => d.all
  | _ => []

/-- The body of E under its leading binders (`∀ x, h → P` gives `P`, with loose bound variables). -/
partial def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | .mdata _ x => conclusion x
  | e => e

def sortedNames (ns : Array Name) : String :=
  ",".intercalate ((ns.qsort (·.toString < ·.toString)).toList.map toString)

def readNames (file : String) : IO (List Name) := do
  return ((← IO.FS.readFile file).splitOn "\n").filterMap fun l =>
    let l := l.trimAscii.toString; if l.isEmpty then none else some l.toName

def run (namesFile outFile : String) (deep leaf : List String) : CoreM Unit := do
  let env ← getEnv
  let rootOf (n : Name) : Option String := (env.getModuleIdxFor? n).map fun i =>
    (env.header.moduleNames[i.toNat]!).getRoot.toString
  let names ← readNames namesFile
  if names.isEmpty then throwError "PIN FAIL: no names in {namesFile}"
  let mut lines : Array String := #[]
  let mut done : Std.HashSet Name := {}
  let mut errs : Array String := #[]
  let mut nroots := 0
  for n in names do
    let some ci := env.find? n | errs := errs.push s!"unknown constant {n}"; continue
    -- The closure of N, depth first.
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := (ci.type.getUsedConstants)
    let mut closure : Array Name := #[]
    while todo.size > 0 do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some cci := env.find? c | errs := errs.push s!"{n}: unknown constant {c}"; continue
      let r := (rootOf c).getD "?"
      if deep.contains r then
        closure := closure.push c
        unless done.contains c do
          done := done.insert c
          match serAll (terms cci) with
          | .ok s => lines := lines.push s!"K\t{c}\t{kindOf cci}\t{cci.levelParams}\t{s}"
          | .error e => errs := errs.push s!"{c}: {e}"
        for t in terms cci do todo := todo ++ t.getUsedConstants
        todo := todo ++ (related cci).toArray
      else if !leaf.contains r then
        errs := errs.push s!"{n}: constant {c} is in module root {r}, which is neither pinned deep nor an allowed leaf"
    match serAll [ci.type] with
    | .ok s =>
      lines := lines.push (s!"R\t{n}\t{kindOf ci}\t{ci.levelParams}\t{s}\t{sortedNames closure}\t" ++
        s!"{sortedNames ci.type.getUsedConstants}\t{sortedNames (conclusion ci.type).getUsedConstants}")
      nroots := nroots + 1
    | .error e => errs := errs.push s!"{n}: {e}"
  -- The extracted API functions (constants directly under `Impl.api`, `ImplZ.api` or `ImplZ.api_raw`), for
  -- scripts/check-api-theorems.py.
  let apiPrefixes : List Name := [`Impl.api, `ImplZ.api, `ImplZ.api_raw]
  let api := env.constants.map₁.fold (init := #[]) fun acc c _ =>
    if apiPrefixes.contains c.getPrefix then acc.push c else acc
  for c in api.qsort (·.toString < ·.toString) do lines := lines.push s!"I\t{c}"
  lines := lines.push s!"Z\t{nroots}\t{done.size}"
  IO.FS.writeFile outFile ("\n".intercalate lines.toList ++ "\n")
  for e in errs do IO.println s!"PIN FAIL: {e}"
  IO.println s!"statement-pin: {names.length} names, {done.size} closure constants serialized, {api.size} Impl.api/ImplZ.api/ImplZ.api_raw constants, {errs.size} errors"
  unless errs.isEmpty do throwError "PIN FAIL: {errs.size} error(s)"
  IO.println "PIN DUMP OK"

def esc (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\n" "\\n" |>.replace "\t" "\\t"

def pp (namesFile outFile : String) : CoreM Unit := do
  let env ← getEnv
  let mut lines : Array String := #[]
  for n in ← readNames namesFile do
    let some ci := env.find? n | throwError "PIN FAIL: unknown constant {n}"
    let f ← (Meta.ppExpr ci.type).run'
    lines := lines.push s!"P\t{n}\t{esc (toString f)}"
  IO.FS.writeFile outFile ("\n".intercalate lines.toList ++ "\n")
  IO.println "PIN PP OK"

end StatementPin
