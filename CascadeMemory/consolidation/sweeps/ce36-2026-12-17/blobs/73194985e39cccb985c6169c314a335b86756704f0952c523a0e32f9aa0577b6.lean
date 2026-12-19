import Cascade.Assembly
import Lean
/-! CE-16 Tier 2: bounded unfolding of Cascade-owned definitions in theorem statements.
Unfolds non-recursive, non-instance, non-projection, non-irreducible definitions whose root namespace
is Cascade-owned, one level per round, up to `depth` rounds; stops at Mathlib/core constants. -/
open Lean Meta

namespace CE16

def ownedRoots : List String :=
  ["Audit", "Cascade", "Combined", "Form", "Inquiry", "Ops", "Organization", "Prep", "Reduce", "CascadeResearch"]

def owned (n : Name) : Bool := ownedRoots.contains n.getRoot.toString

def unfoldable (c : Name) : MetaM Bool := do
  if !owned c then return false
  let env ← getEnv
  let some (.defnInfo info) := env.find? c | return false
  if isInstanceCore env c then return false
  if (← isProjectionFn c) then return false
  if (← getReducibilityStatus c) == .irreducible then return false
  if info.value.find? (fun e => match e with
      | .const n _ => n == c || n == ``WellFounded.fix
          || (n.toString.endsWith ".brecOn") || n.toString.endsWith "._unary"
      | _ => false) |>.isSome then return false
  if c.isInternal then return false
  return true

/-- One round: unfold every unfoldable head constant once (not re-visiting the result). -/
def round (e : Expr) : MetaM (Expr × Nat) := do
  let cnt ← IO.mkRef 0
  let e' ← Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const c _ =>
      if ← unfoldable c then
        match ← (try deltaExpand? x catch _ => pure none) with
        | some y => cnt.modify (· + 1); return .done y.headBeta
        | none => return .continue
      else return .continue
    | _ => return .continue)
  return (e', ← cnt.get)
where
  deltaExpand? (x : Expr) : MetaM (Option Expr) := do
    let .const c us := x.getAppFn | return none
    let some info := (← getEnv).find? c | return none
    let some v := info.value? | return none
    return some ((v.instantiateLevelParams info.levelParams us).beta x.getAppArgs)

def unfoldN (e : Expr) (depth : Nat) : MetaM (Expr × Nat × Nat) := do
  let mut e := e; let mut total := 0; let mut used := 0
  for _ in [0:depth] do
    let (e', n) ← round e
    if n == 0 then break
    e := e'; total := total + n; used := used + 1
  return (e, total, used)

def jsonStr (s : String) : String := Json.compress (Json.str s)

/-- Write one JSON line per owned theorem of the given modules (or all owned) to `out`. -/
def extract (out : System.FilePath) (depth : Nat) (onlyNames : List Name := []) : MetaM Unit := do
  let env ← getEnv
  let h ← IO.FS.Handle.mk out .write
  let t0 ← IO.monoMsNow
  let mut n := 0; let mut changed := 0; let mut failed := 0
  let cands : List (Name × ConstantInfo) ← if onlyNames.isEmpty then pure env.constants.toList
    else pure (onlyNames.filterMap fun c => (env.find? c).map (c, ·))
  for (c, ci) in cands do
    let .thmInfo info := ci | continue
    if !owned c || c.isInternal then continue
    if !onlyNames.isEmpty && !onlyNames.contains c then continue
    n := n + 1
    let r : Except String (Nat × String) ← tryCatchRuntimeEx (do
        let (e, k, used) ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 400000 * 1000 }) <|
          withCurrHeartbeats (unfoldN info.type depth)
        let fmt ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.deepTerms true) (ppExpr e)
        let mod := match env.getModuleIdxFor? c with
          | some i => env.header.moduleNames[i.toNat]!.toString | none => "(this file)"
        pure (.ok (k, s!"\{\"name\":{jsonStr c.toString},\"module\":{jsonStr mod},\"unfolds\":{k},\"rounds\":{used},\"type\":{jsonStr ((toString fmt).replace "\n" " ")}}")))
      (fun ex => do pure (.error (← ex.toMessageData.toString)))
    match r with
    | .ok (k, line) => if k > 0 then changed := changed + 1
                        h.putStrLn line
    | .error msg => failed := failed + 1
                    h.putStrLn s!"\{\"name\":{jsonStr c.toString},\"error\":{jsonStr msg}}"
  h.flush
  let t1 ← IO.monoMsNow
  IO.println s!"theorems {n} changed {changed} failed {failed} ms {t1 - t0}"

end CE16

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  CE16.extract "/work/scratch/t2_small.jsonl" 3 [``Cascade.Assembly.eqRep_iff_difunctional, ``Cascade.Assembly.NonDifunctional.not_difunctional]
  IO.println (← IO.FS.readFile "/work/scratch/t2_small.jsonl")
