/- Lean half of scripts/kernel-recheck.sh. Run with `lake env lean --run scripts/lean/Replay.lean <mode> ...` from lean/.

   check MODULE
     Replays the constants of exactly one built module into the environment of its imports, so the kernel checks each of
     them again, and prints `REPLAY OK <module>: <n> constants`, or `REPLAY FAIL <module>: <error>` and exits 1. This is
     `replayFromImports` of the toolchain's `leanchecker` (Lean 4.31, src/lean/LeanChecker.lean, Apache-2.0). `leanchecker M`
     itself replays every module whose name has the prefix M, so `leanchecker Proofs` would replay the whole library in one
     process (more than 170 GB on the build machine); this mode takes one module per process instead.
     The imports are trusted, not re-checked: the caller checks every module of the import closure, one process each.

   closure LIBDIR FOLLOW ROOT...
     Walks the imports recorded in the built .olean files, starting from the roots, and prints `CLOSURE WS <module>` for
     every module whose .olean lies under LIBDIR (the workspace build), `CLOSURE DEP <module>` for every other module it
     reaches, and `CLOSURE END <workspace count> <other count>` last. With FOLLOW = 0 it does not read the imports of the
     other modules (Lean, Mathlib, Aeneas, ...), so their DEP lines are only the direct imports of workspace modules; with
     FOLLOW = 1 it walks them too (needed to select dependency modules to re-check). It reads the .olean headers, not the
     sources: the target set is what the build actually linked. A root that is missing or not under LIBDIR is an error. -/
import Lean.CoreM
import Lean.Replay
open Lean

namespace KernelRecheck

/-- `replayFromImports` of leanchecker, returning the number of constants replayed. -/
unsafe def replayModule (module : Name) : IO Nat := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  -- Load all module data parts (exported, server, private).
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  -- The last ("most private") part subsumes the earlier ones.
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  let env' ← env.replay newConstants
  env'.freeRegions
  return newConstants.size

/-- Whether the file lies under `dir` (both resolved with `realpath`). -/
def isUnder (dir : String) (file : System.FilePath) : IO Bool := do
  let f ← IO.FS.realPath file
  return f.toString.startsWith (dir ++ "/")

/-- The modules reachable from `roots` through the imports of the built .olean files, split into workspace modules (their
    .olean is under `libDir`) and the others. The regions read here stay mapped until the process exits. -/
unsafe def closure (libDir : String) (follow : Bool) (roots : List Name) : IO (Array Name × Array Name) := do
  let lib := (← IO.FS.realPath libDir).toString
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots.toArray.reverse
  let mut ws : Array Name := #[]
  let mut deps : Array Name := #[]
  repeat
    match todo.back? with
    | none => break
    | some m =>
      todo := todo.pop
      if seen.contains m then continue
      seen := seen.insert m
      let f ← findOLean m
      unless (← f.pathExists) do
        throw <| IO.userError s!"object file '{f}' of module {m} does not exist"
      let inWs ← isUnder lib f
      if inWs then ws := ws.push m else deps := deps.push m
      if inWs || follow then
        let (md, _) ← readModuleData f
        for i in md.imports.reverse do
          unless seen.contains i.module do todo := todo.push i.module
  for r in roots do
    unless ws.contains r do
      throw <| IO.userError s!"root module {r} is not built under {lib}"
  return (ws, deps)

/-- `check MODULE`: exit code 0 and `REPLAY OK`, or 1 and `REPLAY FAIL`. -/
unsafe def runCheck (m : String) : IO UInt32 := do
  try
    let n ← replayModule m.toName
    IO.println s!"REPLAY OK {m}: {n} constants"
    pure (0 : UInt32)
  catch e =>
    IO.println s!"REPLAY FAIL {m}: {e}"
    pure (1 : UInt32)

/-- `closure LIBDIR FOLLOW ROOT...`: the CLOSURE lines and exit code 0, or `CLOSURE FAIL` and 1. -/
unsafe def runClosure (lib follow : String) (roots : List String) : IO UInt32 := do
  try
    let (ws, deps) ← closure lib (follow == "1") (roots.map String.toName)
    for m in ws do IO.println s!"CLOSURE WS {m}"
    for m in deps do IO.println s!"CLOSURE DEP {m}"
    IO.println s!"CLOSURE END {ws.size} {deps.size}"
    pure (0 : UInt32)
  catch e =>
    IO.println s!"CLOSURE FAIL: {e}"
    pure (1 : UInt32)

end KernelRecheck

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["check", m] => KernelRecheck.runCheck m
  | "closure" :: lib :: follow :: roots@(_ :: _) => KernelRecheck.runClosure lib follow roots
  | _ =>
    IO.eprintln "usage: lean --run Replay.lean check MODULE | closure LIBDIR 0|1 ROOT..."
    pure 2
