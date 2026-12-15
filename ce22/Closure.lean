import Lean
/-!
# ce22/Closure.lean — declaration-level dependency closures (CE-22, investigator-23)

A measuring instrument, not mathematics.  `ownClosure env mode roots` walks compiled references from
`roots`, staying inside the project's own modules (every module whose root is not Lean, Std, Init,
Mathlib, Batteries, Aesop, Qq, ProofWidgets, Plausible, ImportGraph, LeanSearchClient or Lake) and
recording the library modules it touches without entering them.

* `mode = 0` (**everything**): a constant's statement and value (proofs included), via
  `ConstantInfo.getUsedConstantsAsSet`.
* `mode = 1` (**computation**): theorems are not entered at all; a definition contributes the
  constants of its *value* only; an inductive type its constructors; a constructor its type.  This
  over-approximates what evaluation of a root can unfold (proof arguments inside definition bodies are
  still followed, since `getUsedConstants` does not separate them), and under-approximates nothing that
  evaluation unfolds through definitions' values.  It is an instrument reading, not a claim of necessity.
-/
open Lean Elab Command

namespace CE22

def isLibMod (m : Name) : Bool :=
  [`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph,
    `LeanSearchClient, `Lake].any (fun r => r.isPrefixOf m)

def refsOf (mode : Nat) (ci : ConstantInfo) : Array Name :=
  if mode == 0 then ci.getUsedConstantsAsSet.toArray
  else match ci with
    | .thmInfo _ => #[]
    | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | .ctorInfo d => #[d.induct]
    | _ => #[]

def modOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

partial def ownClosure (env : Environment) (mode : Nat) (roots : List Name) :
    Std.HashSet Name × Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut ext : Std.HashSet Name := {}
  let mut stack := roots
  let mut fuel := 2000000
  while fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => fuel := 0
    | c :: rest =>
      stack := rest
      if !seen.contains c then
        match modOf env c with
        | none => seen := seen.insert c
        | some m =>
          if isLibMod m then
            ext := ext.insert m
          else
            seen := seen.insert c
            if let some ci := env.find? c then
              for r in refsOf mode ci do
                if !seen.contains r then stack := r :: stack
  return (seen, ext)

def report (mode : Nat) (roots : List Name) (listModules : Bool := true) : CommandElabM Unit := do
  let env ← getEnv
  let (s, ext) := ownClosure env mode roots
  let mods : Std.HashSet Name := s.fold (fun acc c => match modOf env c with
    | some m => acc.insert m
    | none => acc) {}
  let thms : Nat := s.fold (fun n c => match env.find? c with | some (.thmInfo _) => n+1 | _ => n) 0
  let ml : Nat := ext.fold (fun n m => if (`Mathlib).isPrefixOf m then n+1 else n) 0
  let modl := ((mods.toList.map toString).toArray.qsort (· < ·)).toList
  let ml' := if listModules then toString modl else "(omitted)"
  logInfo m!"mode={mode} roots={roots} ownDecls={toString s.size} theorems={toString thms} ownModules={toString mods.size} libModulesTouched={toString ext.size} mathlibModulesTouched={toString ml} modules={ml'}"

def importReport : CommandElabM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let own := mods.filter (fun m => !isLibMod m)
  let ml := mods.filter (fun m => (`Mathlib).isPrefixOf m)
  let ownDecls : Nat := env.constants.fold (fun n c _ => match modOf env c with
    | some m => if isLibMod m then n else n+1
    | none => n) 0
  logInfo m!"importClosure modules={toString mods.size} mathlib={toString ml.size} own={toString own.size} ownDeclsInScope={toString ownDecls}"

end CE22
