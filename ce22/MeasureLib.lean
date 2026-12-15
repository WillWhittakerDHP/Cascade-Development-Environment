import ce22.WhichMin
import ce22.Closure
/-! Which library modules the direct entry's closures touch, and where the import graph of its
modules first enters Mathlib (investigator-23). -/
open Lean Elab Command CE22

def libTouched (mode : Nat) (roots : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let (_, ext) := ownClosure env mode roots
  let ml := ((ext.toList.filter (fun m => (`Mathlib).isPrefixOf m)).map toString).toArray.qsort (· < ·)
  logInfo m!"mode={mode} roots={roots} mathlibModulesTouched={ml.toList}"

#eval libTouched 1 [`CE22.Min.whichMin]
#eval libTouched 0 [`CE22.Min.whichMin_correct]

-- Own modules (in this import scope) that import a Mathlib module directly.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut out : Array String := #[]
  for i in [0:names.size] do
    let m := names[i]!
    if !isLibMod m then
      let imps := env.header.moduleData[i]!.imports
      let mi := imps.filter (fun im => (`Mathlib).isPrefixOf im.module)
      if mi.size > 0 then
        out := out.push s!"{m} <- {(mi.map (·.module)).toList}"
  logInfo m!"own modules importing Mathlib directly: {out.toList}"

-- Own module import edges in this scope.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut out : Array String := #[]
  for i in [0:names.size] do
    let m := names[i]!
    if !isLibMod m then
      let imps := env.header.moduleData[i]!.imports
      let mi := imps.filter (fun im => !isLibMod im.module)
      out := out.push s!"{m} <- {(mi.map (·.module)).toList}"
  logInfo m!"own import edges: {out.toList}"

#eval importReport
