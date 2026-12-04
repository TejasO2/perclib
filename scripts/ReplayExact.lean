import Lean.CoreM
import Lean.Replay

/-!
Replays the declarations of exactly the modules named on the command line, one after the
other, through the Lean kernel: the same replay as `replayFromImports` in the `leanchecker`
that ships with Lean v4.36.0 (`src/lean/LeanChecker.lean`), minus its prefix matching and
its parallel tasks. That tool matches a module name as a prefix, so a parent module is
replayed together with its child modules in parallel, and it segfaults (exit 139) as soon
as it has two modules to replay.

Usage: `lake env lean --run scripts/ReplayExact.lean PercLib.Foo PercLib.Bar.Baz ...`
-/

open Lean

unsafe def replayModule (module : Name) : IO Unit := do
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
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions

unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    throw <| IO.userError "usage: ReplayExact.lean Module.Name ..."
  initSearchPath (← findSysroot)
  for arg in args do
    let m := arg.toName
    if m.isAnonymous then throw <| IO.userError s!"Could not resolve module: {arg}"
    try replayModule m
    catch e =>
      IO.eprintln s!"kernel replay found a problem in {m}"
      throw e
  return 0
