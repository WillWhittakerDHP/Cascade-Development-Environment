import Cascade.Language.Basic
import Cascade.Language.Canonical
import Cascade.Language.Examples
import Cascade.Language.Explain
import Cascade.Language.Horn
import Cascade.Language.Identifications
import Cascade.Language.Implication
import Cascade.Language.ImplicationExamples
import Cascade.Language.ImplicationTable
import Cascade.Language.LeafClaims
import Cascade.Language.Locality
import Cascade.Language.Polarity
import Cascade.Language.Preservation
import Cascade.Language.Reference
import Cascade.Language.Routes
import Cascade.Language.Sandwich
import Cascade.Language.Table
import Combined.Public
import Ops

open Lean Meta

namespace CE17Lex

def scopeMods : List Name :=
  [`Cascade.Language.Basic, `Cascade.Language.Canonical, `Cascade.Language.Examples,
   `Cascade.Language.Explain, `Cascade.Language.Horn, `Cascade.Language.Identifications,
   `Cascade.Language.Implication, `Cascade.Language.ImplicationExamples,
   `Cascade.Language.ImplicationTable, `Cascade.Language.LeafClaims, `Cascade.Language.Locality,
   `Cascade.Language.Polarity, `Cascade.Language.Preservation, `Cascade.Language.Reference,
   `Cascade.Language.Routes, `Cascade.Language.Sandwich, `Cascade.Language.Table,
   `Combined.Public, `Ops, `Ops.Bitmap, `Ops.Catalogue, `Ops.Certified, `Ops.Class, `Ops.Costed,
   `Ops.Counted, `Ops.Direct, `Ops.Gates, `Ops.Link, `Ops.Region, `Ops.Select]

def libPrefixes : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible,
  `ProofWidgets, `ImportGraph, `LeanSearchClient, `Lake]

def modOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

def isLibMod (m : Name) : Bool := libPrefixes.any fun p => p.isPrefixOf m

def hasSub (s t : String) : Bool := (s.splitOn t).length > 1

def skipName (n : Name) : Bool :=
  let s := toString n
  n.isInternalDetail || s.endsWith ".eq_1" || s.endsWith ".eq_def" || hasSub s "match_"
  || hasSub s "_proof" || hasSub s "proof_" || hasSub s "._" || s.endsWith ".sizeOf_spec"
  || s.endsWith ".inj" || s.endsWith ".injEq" || s.endsWith "noConfusion" || hasSub s "._sizeOf"
  || s.endsWith ".ctorIdx" || hasSub s "instDecidableEq" || hasSub s "instRepr"
  || hasSub s "instBEq" || hasSub s "instHashable" || hasSub s "instInhabited"
  || s.endsWith ".ext_iff" || s.endsWith ".ext"

partial def esize : Expr → Nat
  | .app f a => esize f + esize a + 1
  | .lam _ t b _ => esize t + esize b + 1
  | .forallE _ t b _ => esize t + esize b + 1
  | .letE _ t v b _ => esize t + esize v + esize b + 1
  | .mdata _ e => esize e
  | .proj _ _ e => esize e + 1
  | _ => 1

def zeroLevels (e : Expr) : Expr :=
  e.replaceLevel fun l => match l with
    | .param _ => some levelZero
    | _ => none

partial def stripMData (e : Expr) : Expr :=
  e.replace fun x => match x with | .mdata _ b => some (stripMData b) | _ => none

def ownConst (env : Environment) (n : Name) : Bool :=
  match modOf env n with
  | some m => !isLibMod m
  | none => true

def shapeOf (env : Environment) (e : Expr) : Expr :=
  (stripMData (zeroLevels e)).replace fun x => match x with
    | .const n _ => if ownConst env n then some (.const `C []) else none
    | _ => none

def norm (e : Expr) : Expr := stripMData (zeroLevels e)

def collect (env : Environment) (inScope : Bool) : Array (Name × Name × ConstantInfo) := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    if skipName n then continue
    match modOf env n with
    | none => continue
    | some m =>
      if isLibMod m then continue
      let isScope := scopeMods.contains m
      if inScope != isScope then continue
      match ci with
      | .thmInfo _ => out := out.push (n, m, ci)
      | .defnInfo _ => out := out.push (n, m, ci)
      | _ => pure ()
  return out

def groupBy (xs : Array (Name × Expr)) : Array (Array Name) := Id.run do
  let mut m : Std.HashMap Expr (Array Name) := {}
  for (n, e) in xs do
    m := m.insert e ((m.getD e #[]).push n)
  let mut out := #[]
  for (_, v) in m.toList do
    if v.size > 1 then out := out.push v
  return out

def isThm : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

/-- A def whose body, under its lambdas, is a single constant applied to arguments. -/
def aliasTarget? (v : Expr) : Option Name :=
  let rec strip : Expr → Expr
    | .lam _ _ b _ => strip b
    | e => e
  let b := strip (norm v)
  match b.getAppFn with
  | .const n _ => if b.getAppArgs.all (fun a => a.isBVar || a.isSort) then some n else none
  | _ => none

end CE17Lex

open CE17Lex in
#eval show CoreM Unit from do
  let env ← getEnv
  let ins := collect env true
  let outs := collect env false
  IO.println s!"in-scope thm/def: {ins.size}; out-of-scope own thm/def: {outs.size}"
  -- A. exact statement duplicates among in-scope theorems
  let thms := ins.filter (fun (_, _, ci) => isThm ci)
  IO.println "== A exact-type theorem groups (in scope)"
  for g in groupBy (thms.map fun (n, _, ci) => (n, norm ci.type)) do
    IO.println s!"  {g}"
  -- B. in-scope theorem with same statement as an out-of-scope own theorem
  IO.println "== B exact-type matches to out-of-scope theorems"
  let mut tm : Std.HashMap Expr (Array Name) := {}
  for (n, _, ci) in outs do
    if isThm ci then tm := tm.insert (norm ci.type) ((tm.getD (norm ci.type) #[]).push n)
  for (n, _, ci) in thms do
    match tm.get? (norm ci.type) with
    | some v => IO.println s!"  {n} ~ {v}"
    | none => pure ()
  -- C. defs with identical value (and type)
  let defs := ins.filter (fun (_, _, ci) => !isThm ci)
  IO.println "== C exact-value def groups (in scope)"
  for g in groupBy (defs.map fun (n, _, ci) => (n, mkApp (norm ci.type) (norm ci.value!))) do
    IO.println s!"  {g}"
  IO.println "== C2 in-scope def value equal to out-of-scope def value"
  let mut dm : Std.HashMap Expr (Array Name) := {}
  for (n, _, ci) in outs do
    if !isThm ci then
      let k := mkApp (norm ci.type) (norm ci.value!)
      dm := dm.insert k ((dm.getD k #[]).push n)
  for (n, _, ci) in defs do
    match dm.get? (mkApp (norm ci.type) (norm ci.value!)) with
    | some v => IO.println s!"  {n} ~ {v}"
    | none => pure ()
  -- D. alias defs
  IO.println "== D alias defs (body = one constant applied to bound vars)"
  for (n, _, ci) in defs do
    match aliasTarget? ci.value! with
    | some t => if t != n then IO.println s!"  {n} := {t}" else pure ()
    | none => pure ()
open CE17Lex in
#eval show CoreM Unit from do
  let env ← getEnv
  let ins := collect env true
  let thms := ins.filter (fun (_, _, ci) => isThm ci)
  IO.println "== E shape groups, theorems (size>=30)"
  for g in groupBy ((thms.filter fun (_, _, ci) => esize ci.type ≥ 30).map fun (n, _, ci) => (n, shapeOf env ci.type)) do
    IO.println s!"  {g}"
  let defs := ins.filter (fun (_, _, ci) => !isThm ci)
  IO.println "== F shape groups, def bodies (size>=30)"
  for g in groupBy ((defs.filter fun (_, _, ci) => esize ci.value! ≥ 30).map fun (n, _, ci) => (n, shapeOf env (mkApp ci.type ci.value!))) do
    IO.println s!"  {g}"
