import Lean
import «Cascade».«Assembly»
import «Combined».«Public»
import «Ops».«Certified»
open Lean Elab Command Meta

namespace CascadeUnfold

structure Cfg where
  roots : List String
  mods : List Name

def owned (cfg : Cfg) (env : Environment) (n : Name) : Bool :=
  cfg.roots.contains n.getRoot.toString ||
    match env.getModuleIdxFor? n with
    | some i => cfg.mods.contains env.header.moduleNames[i.toNat]!
    | none => false

def unfoldable (cfg : Cfg) (c : Name) : MetaM Bool := do
  let env ← getEnv
  if !owned cfg env c || c.isInternal then return false
  let some (.defnInfo info) := env.find? c | return false
  if isInstanceCore env c then return false
  if (← isProjectionFn c) then return false
  if (← getReducibilityStatus c) == .irreducible then return false
  if info.value.find? (fun e => match e with
      | .const n _ => n == c || n == ``WellFounded.fix
          || (n.toString.endsWith ".brecOn") || n.toString.endsWith "._unary"
      | _ => false) |>.isSome then return false
  return true

def round (cfg : Cfg) (used : IO.Ref (Array Name)) (e : Expr) : MetaM (Expr × Nat) := do
  let cnt ← IO.mkRef 0
  let e' ← Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const c us =>
      if ← unfoldable cfg c then
        let some info := (← getEnv).find? c | return .continue
        let some v := info.value? | return .continue
        cnt.modify (· + 1)
        used.modify fun a => if a.contains c then a else a.push c
        return .done ((v.instantiateLevelParams info.levelParams us).beta x.getAppArgs).headBeta
      else return .continue
    | _ => return .continue)
  return (e', ← cnt.get)

def unfoldN (cfg : Cfg) (used : IO.Ref (Array Name)) (e : Expr) (depth : Nat) : MetaM (Expr × Nat × Nat) := do
  let mut e := e; let mut total := 0; let mut rounds := 0
  for _ in [0:depth] do
    let (e', n) ← round cfg used e
    if n == 0 then break
    e := e'; total := total + n; rounds := rounds + 1
  return (e, total, rounds)

def pp (e : Expr) : MetaM String := do
  let f ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.deepTerms true) (ppExpr e)
  return (toString f).replace "\n" " "

def budget {α} (x : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 400000 * 1000 }) (withCurrHeartbeats x)

def side (cfg : Cfg) (n : Name) (depth : Nat) : MetaM (Json × Option (Expr × Expr)) := do
  let env ← getEnv
  let some ci := env.find? n | return (Json.mkObj [("name", toJson n.toString), ("found", toJson false)], none)
  let mod := ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.toString).getD ""
  let kind := match ci with
    | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .axiomInfo _ => "axiom"
    | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
    | _ => "other"
  let base := [("name", toJson n.toString), ("found", toJson true), ("module", toJson mod), ("kind", toJson kind)]
  let r : Except String (List (String × Json) × Expr) ← tryCatchRuntimeEx (do
      let used ← IO.mkRef #[]
      let (e, k, rounds) ← budget (unfoldN cfg used ci.type depth)
      let names := (← used.get).toList.map Name.toString
      pure (.ok ([("statement", toJson (← pp ci.type)), ("unfolded", toJson (← pp e)), ("unfolds", toJson k),
                  ("rounds", toJson rounds), ("unfolded_constants", toJson names)], e)))
    (fun ex => do pure (.error (← ex.toMessageData.toString)))
  match r with
  | .ok (fields, e) => return (Json.mkObj (base ++ fields), some (ci.type, e))
  | .error msg => return (Json.mkObj (base ++ [("error", toJson msg)]), none)

/-- Constant correspondences seen so far, kept one-to-one in both directions. -/
abbrev Bij := List (Name × Name)

def bij (p : Bij) (x y : Name) : Option Bij :=
  match p.find? (·.1 == x), p.find? (·.2 == y) with
  | some (_, y'), some (x', _) => if y' == y && x' == x then some p else none
  | none, none => some ((x, y) :: p)
  | _, _ => none

/-- The same term up to a one-to-one renaming of constants: bound variables compared by de Bruijn index (binding
scope, not name), binder names and universe levels ignored, binder kinds, literals and projection indices kept. -/
partial def same (p : Bij) : Expr → Expr → Option Bij
  | .mdata _ e, f => same p e f
  | e, .mdata _ f => same p e f
  | .bvar i, .bvar j => if i == j then some p else none
  | .fvar i, .fvar j => if i == j then some p else none
  | .mvar i, .mvar j => if i == j then some p else none
  | .sort _, .sort _ => some p
  | .const x _, .const y _ => bij p x y
  | .app f a, .app g b => (same p f g).bind (same · a b)
  | .lam _ t b i, .lam _ u c j => if i != j then none else (same p t u).bind (same · b c)
  | .forallE _ t b i, .forallE _ u c j => if i != j then none else (same p t u).bind (same · b c)
  | .letE _ t v b _, .letE _ u w c _ => ((same p t u).bind (same · v w)).bind (same · b c)
  | .lit l, .lit m => if l == m then some p else none
  | .proj s i e, .proj t j f => if i != j then none else (bij p s t).bind (same · e f)
  | _, _ => none

def structureJ : Option (Expr × Expr) → Option (Expr × Expr) → (Expr × Expr → Expr) → Json
  | some x, some y, pick => match same [] (pick x) (pick y) with
    | some p => Json.mkObj [("same", toJson true), ("constants", toJson p.length),
        ("renamed", toJson ((p.reverse.filter fun q => q.1 != q.2).map fun q => [q.1.toString, q.2.toString]))]
    | none => Json.mkObj [("same", toJson false)]
  | _, _, _ => Json.null

/-- Meta-level `isDefEq` of the two statements at default transparency, universe parameters made fresh; none when
the budget runs out or either declaration is missing. -/
def defeq (a b : Name) : MetaM (Option Bool) := do
  let env ← getEnv
  let (some ca, some cb) := (env.find? a, env.find? b) | return none
  let r : Except String Bool ← tryCatchRuntimeEx (do
      let la ← ca.levelParams.mapM fun _ => mkFreshLevelMVar
      let lb ← cb.levelParams.mapM fun _ => mkFreshLevelMVar
      let ok ← budget <| withTransparency .default <|
        isDefEq (ca.type.instantiateLevelParams ca.levelParams la) (cb.type.instantiateLevelParams cb.levelParams lb)
      pure (.ok ok))
    (fun ex => do pure (.error (← ex.toMessageData.toString)))
  return match r with | .ok v => some v | .error _ => none

end CascadeUnfold

open CascadeUnfold in
run_cmd liftTermElabM do
  let cfg : Cfg := { roots := ["Audit", "BookI", "BookII", "Cascade", "CascadeResearch", "Combined", "Form", "Inquiry", "Ops", "Organization", "Prep", "Reduce"], mods := [] }
  let a : Name := `«Combined».«Public».«tOcc_eq»
  let b : Name := `«Ops».«vOcc_eq»
  let (ja, ea) ← side cfg a 2
  let (jb, eb) ← side cfg b 2
  let d ← defeq a b
  logInfo m!"CASCADE_INSPECT:{(Json.mkObj [("a", ja), ("b", jb), ("defeq", toJson d),
    ("structure_original", structureJ ea eb (·.1)), ("structure_unfolded", structureJ ea eb (·.2))]).compress}"

open CascadeUnfold in
run_cmd liftTermElabM do
  let cfg : Cfg := { roots := ["Audit", "BookI", "BookII", "Cascade", "CascadeResearch", "Combined", "Form", "Inquiry", "Ops", "Organization", "Prep", "Reduce"], mods := [] }
  let a : Name := `«Cascade».«Assembly».«eqRep_iff_difunctional»
  let b : Name := `«Cascade».«Assembly».«eqRep_iff_difunctional»
  let (ja, ea) ← side cfg a 2
  let (jb, eb) ← side cfg b 2
  let d ← defeq a b
  logInfo m!"CASCADE_INSPECT:{(Json.mkObj [("a", ja), ("b", jb), ("defeq", toJson d),
    ("structure_original", structureJ ea eb (·.1)), ("structure_unfolded", structureJ ea eb (·.2))]).compress}"
