/- Body of the parse scan, the text half of scripts/check-no-decls.sh. The script writes a driver that imports `Lean` and
   every BUILT module of lean/Impl, lean/Spec, lean/Proofs, the zeroize build's lean/ImplZ and lean/ProofsZ, and their roots
   (so the parser knows every notation, macro and tactic syntax they and their dependencies declare), appends this text,
   and ends it with one `#eval ParseScan.run` with the file paths written in as literals (nothing here reads the process
   environment).

   Each file of the list (one path per line; built or not, the unbuilt `Proofs.TopWitness*` included) is parsed with Lean's
   own parser, command by command, as the frontend does; only the scope commands (`namespace`, `section`, `end`, `open`)
   are elaborated, so that scoped syntax and name resolution of later commands parse the same way. Nothing else is
   elaborated, so the cost is parsing, not proving. The syntax trees are checked against ALLOWLISTS:
     * every top-level command kind (looking through `... in` and into `mutual`) must be in the allowed set, with the inner
       kind of a declaration (def, theorem, structure, ...: never axiom or opaque);
     * no `partial`/`unsafe` modifier;
     * every attribute anywhere (`@[...]`, `attribute [...]`, `local`/`scoped`) must be in the allowed set;
     * every `set_option` (command, term or tactic) must name an allowed option;
     * no node of a forbidden kind anywhere (`sorry`, `admit`, `native_decide`, `decide +native`, `run_tac`, `by_elab`,
       `#eval`, `run_cmd`, `elab`, `macro`, `syntax`, `export`, ...), and no identifier with a forbidden component
       (`sorryAx`, `admitGoal`, `ofReduceBool`, `addDecl*`, `modifyEnv`, `setEnv`, `skipKernelTC`, ...);
     * a parse error is a finding, and so is a file that cannot be read: the scan fails closed.
   This is the source-level guard against the kernel-bypass constructs (`set_option debug.skipKernelTC`, meta code that
   adds unchecked declarations through the environment API): the environment scan and the axiom gate read the environment
   those constructs produce, and cannot see that a theorem in it was never kernel-checked.
   Reviewed exceptions (the exceptions file, lines `path<TAB>file`, FILE relative to the exceptions file): a top-level
   command of PATH whose source text equals the (trimmed) contents of FILE is not checked. The match is on the exact text,
   so editing an excused command makes it a finding again until the exception is re-reviewed; an exception that matches no
   command (the command was edited or removed, or PATH is not scanned) is a finding too (stale).

   Output: one line `PARSESCAN FINDING <path>:<line>: <what>` per finding, one line `PARSESCAN FILE <path> <n findings>`
   per file, a summary, then `PARSESCAN OK` (no finding) or an error. scripts/check-no-decls.sh --self-test reads the per-file
   lines to check each fixture's expected findings in this same single process. -/
open Lean Elab Frontend

namespace ParseScan

def allowedCmds : List String := [
  "Lean.Parser.Command.namespace", "Lean.Parser.Command.section", "Lean.Parser.Command.end",
  "Lean.Parser.Command.open", "Lean.Parser.Command.variable", "Lean.Parser.Command.universe",
  "Lean.Parser.Command.set_option", "Lean.Parser.Command.attribute", "Lean.Parser.Command.moduleDoc",
  "Lean.Parser.Command.noncomputableSection", "Lean.Parser.Command.mutual",
  "Lean.Parser.Command.check", "Lean.Parser.Command.print", "Lean.Parser.Command.printAxioms",
  "Lean.Parser.Command.declaration/Lean.Parser.Command.definition",
  "Lean.Parser.Command.declaration/Lean.Parser.Command.theorem",
  "Lean.Parser.Command.declaration/Lean.Parser.Command.abbrev",
  "Lean.Parser.Command.declaration/Lean.Parser.Command.instance",
  "Lean.Parser.Command.declaration/Lean.Parser.Command.example",
  "Lean.Parser.Command.declaration/Lean.Parser.Command.structure",
  "Lean.Parser.Command.declaration/Lean.Parser.Command.inductive",
  "Lean.Parser.Command.mixfix", "Lean.Parser.Command.notation",
  "Aeneas.Command.divergentDef", "Lean.Parser.Command.eoi"]

/-- Nodes that must not appear anywhere (they run meta code, admit a goal, or trust compiled code). -/
def forbiddenKinds : List String := [
  "Lean.Parser.Term.sorry", "Lean.Parser.Tactic.tacticSorry", "Lean.Parser.Tactic.tacticAdmit",
  "Lean.Parser.Tactic.nativeDecide", "Lean.Parser.Tactic.runTac", "Lean.Parser.Term.byElab",
  "Lean.Parser.Command.eval", "Lean.Parser.Command.evalBang", "Lean.Parser.Command.exit",
  "Lean.Parser.Command.initialize", "Lean.Parser.Command.elab", "Lean.Parser.Command.elab_rules",
  "Lean.Parser.Command.macro", "Lean.Parser.Command.macro_rules", "Lean.Parser.Command.syntax",
  "Lean.Parser.Command.syntaxAbbrev", "Lean.Parser.Command.syntaxCat", "Lean.Parser.Command.declare_syntax_cat",
  "Lean.runCmd", "Lean.runElab", "Lean.runMeta", "Lean.Parser.Command.runCmd",
  "Lean.Parser.Command.addDocString", "Lean.Parser.Command.genInjectiveTheorems", "Lean.Parser.Command.export"]

def forbiddenIdentParts : List String := [
  "sorryAx", "admitGoal", "ofReduceBool", "ofReduceNat", "addDecl", "addDeclCore", "addDeclWithoutChecking",
  "addAndCompile", "modifyEnv", "setEnv", "skipKernelTC", "unsafeCast", "unsafeBaseIO", "unsafeIO", "unsafeEIO",
  "evalConst", "evalExpr", "elabCommand", "runParserCategory"]

def allowedOptionPrefixes : List String := ["maxRecDepth", "maxHeartbeats", "linter."]

/-- An attribute's name: the kind of its node, or for the generic `simple` attribute syntax its identifier. -/
def attrName (attr : Syntax) : String :=
  if attr.getKind == `Lean.Parser.Attr.simple then
    match attr[0] with
    | .ident _ _ v _ => s!"simple:{v}"
    | a => s!"simple:{a.getId}"
  else attr.getKind.toString

def allowedAttrs : List String := [
  "Lean.Parser.Attr.simp", "simple:reducible", "simple:irreducible", "simple:inline", "simple:inherit_doc",
  "simple:step", "simple:global_simps",
  "Aeneas.RustAttributes.Parser.Attr.rust_loop", "Aeneas.RustAttributes.Parser.Attr.rust_loop_body"]

structure Acc where
  findings : Array (String × String) := #[]   -- (file, "file:line: what")
  inv : Std.HashMap String Nat := {}

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat := m.insert k (m.getD k 0 + 1)

def Acc.add (a : Acc) (file : String) (line : Nat) (what : String) : Acc :=
  { a with findings := a.findings.push (file, s!"{file}:{line}: {what}") }

partial def walk (file : String) (fm : FileMap) (stx : Syntax) : StateM Acc Unit := do
  let line := (stx.getPos?.map fun p => (fm.toPosition p).line).getD 0
  let add (what : String) : StateM Acc Unit := modify (·.add file line what)
  match stx with
  | .missing => pure ()  -- optional parts of some parsers; real parse errors come from the parser's messages
  | .atom _ v =>
    if v == "partial" || v == "unsafe" then add s!"modifier {v}"
  | .ident _ _ v _ =>
    for c in v.components do
      if forbiddenIdentParts.contains c.toString then add s!"identifier {v}"
  | .node _ k args =>
    let ks := k.toString
    if forbiddenKinds.contains ks then add s!"forbidden syntax {ks}"
    if k == `Lean.Parser.Term.attrInstance then
      let n := attrName stx[1]
      modify fun a => { a with inv := bump a.inv s!"attr {n}" }
      unless allowedAttrs.contains n do add s!"attribute {n}"
    if k == `Lean.Parser.Command.set_option || k == `Lean.Parser.Term.set_option ||
        k == `Lean.Parser.Tactic.set_option then
      let o := stx[1].getId.toString
      modify fun a => { a with inv := bump a.inv s!"option {o}" }
      unless allowedOptionPrefixes.any (o.startsWith ·) do add s!"set_option {o}"
    if k == `Lean.Parser.Tactic.decide then
      if stx.prettyPrint.pretty.contains "native" then add "decide +native"
    for a in args do walk file fm a

/-- The kind signature of a top-level command (through `in`, and into the commands of a `mutual` block). -/
partial def cmdKinds (stx : Syntax) : List String :=
  if stx.getKind == `Lean.Parser.Command.in then cmdKinds stx[0] ++ cmdKinds stx[2]
  else if stx.getKind == `Lean.Parser.Command.mutual then
    stx.getKind.toString :: stx[1].getArgs.toList.flatMap cmdKinds
  else if stx.getKind == `Lean.Parser.Command.declaration then [s!"{stx.getKind}/{stx[1].getKind}"]
  else [stx.getKind.toString]

def scopeKinds : List Name := [`Lean.Parser.Command.namespace, `Lean.Parser.Command.section,
  `Lean.Parser.Command.end, `Lean.Parser.Command.open]

/-- Parse INPUT (the text of FILE) command by command; returns the header and commands, the parse errors, the file map. -/
partial def parseFile (env : Environment) (file input : String) : IO (Array Syntax × Array (Nat × String) × FileMap) := do
  let ictx := Parser.mkInputContext input file
  let (header, ps, msgs) ← Parser.parseHeader ictx
  let cmdState := Command.mkState env msgs {}
  let st : Frontend.State := { commandState := cmdState, parserState := ps, cmdPos := ps.pos }
  let rec loop : FrontendM Unit := do
    updateCmdPos
    let s ← get
    let scope := s.commandState.scopes.head!
    let pmctx := { env := s.commandState.env, options := scope.opts, currNamespace := scope.currNamespace,
                   openDecls := scope.openDecls }
    let (cmd, ps', msgs') := Parser.parseCommand ictx pmctx s.parserState s.commandState.messages
    modify fun s => { s with commands := s.commands.push cmd, parserState := ps',
                             commandState := { s.commandState with messages := msgs' } }
    if scopeKinds.contains cmd.getKind then elabCommandAtFrontend cmd
    unless Parser.isTerminalCommand cmd do loop
  let ((), st') ← (loop.run { inputCtx := ictx }).run st
  let errs ← st'.commandState.messages.toList.filterMapM fun m => do
    if m.severity == .error then return some (m.pos.line, (← m.data.toString).trimAscii.toString)
    else return none
  return (#[header] ++ st'.commands, errs.toArray, ictx.fileMap)

def lines (s : String) : List String :=
  (s.splitOn "\n").filter fun l => !l.trimAscii.toString.isEmpty && !l.startsWith "#"

def run (filesFile excFile : String) (inventory : Bool) : CoreM Unit := do
  let env ← getEnv
  let files := lines (← IO.FS.readFile filesFile)
  if files.isEmpty then throwError "PARSESCAN FAIL: no files to scan in {filesFile}"
  let excDir := (System.FilePath.mk excFile).parent.getD "."
  let mut exceptions : Array (String × String × String) := #[]  -- (path, exception file, text)
  for l in lines (← IO.FS.readFile excFile) do
    match l.splitOn "\t" with
    | [p, f] => exceptions := exceptions.push (p, f, (← IO.FS.readFile (excDir / f)).trimAscii.toString)
    | _ => throwError "PARSESCAN FAIL: malformed exception line {l}"
  let mut used : Std.HashSet Nat := {}
  let mut nexcused := 0
  let mut acc : Acc := {}
  let mut ncmds := 0
  for f in files do
    let mut input := ""
    try
      input ← IO.FS.readFile f
    catch e =>
      acc := acc.add f 0 s!"cannot read the file ({← e.toMessageData.toString}): the scan fails closed"
    if input.isEmpty then continue
    let (cmds, errs, fm) ← parseFile env f input
    for (ln, e) in errs do acc := acc.add f ln s!"{e} (parse error: the scan fails closed)"
    let src := fm.source
    for c in cmds.extract 1 cmds.size do
      ncmds := ncmds + 1
      let text := (c.getRange?.map fun r => (String.Pos.Raw.extract src r.start r.stop).trimAscii.toString).getD ""
      let mut excused := false
      for i in [0:exceptions.size] do
        let (p, _, t) := exceptions[i]!
        if p == f && t == text then
          used := used.insert i
          excused := true
      if excused then
        nexcused := nexcused + 1
        continue
      for k in cmdKinds c do
        acc := { acc with inv := bump acc.inv s!"command {k}" }
        unless allowedCmds.contains k do
          acc := acc.add f ((c.getPos?.map fun p => (fm.toPosition p).line).getD 0) s!"command {k}"
      acc := (walk f fm c).run acc |>.2
    acc := (walk f fm cmds[0]!).run acc |>.2
  for i in [0:exceptions.size] do
    let (p, ef, _) := exceptions[i]!
    unless used.contains i do
      acc := acc.add p 0 s!"stale exception {ef}: no command of {p} has its text (re-review the command, then update or remove the exception)"
  if inventory then
    for (k, n) in acc.inv.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"inventory {n}\t{k}"
  for (_, b) in acc.findings do IO.println s!"PARSESCAN FINDING {b}"
  for f in files do
    IO.println s!"PARSESCAN FILE {f} {(acc.findings.filter (·.1 == f)).size}"
  IO.println s!"parse scan: {files.length} files, {ncmds} commands, {nexcused} excused commands, {acc.findings.size} findings"
  unless acc.findings.isEmpty do throwError "PARSESCAN FAIL: {acc.findings.size} finding(s)"
  IO.println "PARSESCAN OK"

end ParseScan
