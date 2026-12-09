/- Helper of scripts/kernel-replay-ci.sh --olean. Run with `lake env lean --run scripts/kernel-replay/OwnConstants.lean M...`
   from the Lake workspace.

   Prints `OWN <module> <n>` for each module: the number of constants in the module's own data (the most private .olean
   part, which subsumes the others, as in scripts/lean/Replay.lean), or `OWN FAIL <module>: <error>` and exits 1.
   lean4lean takes a module name as a prefix and replays every module below it, so it cannot replay a module such as
   `Proofs` alone; the caller uses this count to show that such a module declares nothing of its own. -/
import Lean.CoreM
open Lean

namespace KernelReplay

unsafe def ownConstants (module : Name) : IO Nat := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  return parts[parts.size-1].1.constNames.size

end KernelReplay

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if args.isEmpty then
    IO.eprintln "usage: lean --run OwnConstants.lean MODULE..."
    return 2
  let mut rc : UInt32 := 0
  for m in args do
    try
      let n ← KernelReplay.ownConstants m.toName
      IO.println s!"OWN {m} {n}"
    catch e =>
      IO.println s!"OWN FAIL {m}: {e}"
      rc := 1
  return rc
