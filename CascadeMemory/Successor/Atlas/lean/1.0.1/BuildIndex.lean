import BookI
import BookII
import Cascade.Public
import Cascade.Technical
import Cascade.Cases
import Lean
open Lean

namespace CascadeInspect
open Lean

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quot"

def valueOf? : ConstantInfo → Option (String × Expr)
  | .thmInfo t => some ("proof term", t.value)
  | .defnInfo d => some ("definition body", d.value)
  | .opaqueInfo o => some ("opaque value", o.value)
  | _ => none

/-- A generated component: `_…`, `match_<digit>…`, `proof_<digit>…`, `eq_<digit>…`, or a number. -/
def auxComponent : Name → Bool
  | .str .anonymous s => s.startsWith "_" || ["match_", "proof_", "eq_"].any fun p =>
      s.startsWith p && ((s.toList.drop p.length).head?.any Char.isDigit)
  | .num .anonymous _ => true
  | _ => false

/-- Generated auxiliary: some component after the first is generated (the served index's `is_aux` rule, so that
`f.match_3.splitter` counts, which `Name.isInternalDetail` misses: it tests `match_` on the last component only). -/
def isAux (n : Name) : Bool :=
  (((privateToUserName? n).getD n).components.drop 1).any auxComponent

def typeRefs (ci : ConstantInfo) : Array Name := ci.type.getUsedConstants
def valueRefs (ci : ConstantInfo) : Array Name := ((valueOf? ci).map (·.2.getUsedConstants)).getD #[]

/-- `start` expanded through auxiliaries: each constant reached, with the auxiliaries it was reached through
(empty when direct).  The flag is `false` if the expansion ran out of fuel. -/
def expand (env : Environment) (self : Name) (start : Array Name) (fuel : Nat := 200000) :
    Std.HashMap Name (Array Name) × Bool := Id.run do
  let mut out : Std.HashMap Name (Array Name) := {}
  let mut seen : NameSet := {}
  let mut work : Array (Name × Array Name) := start.reverse.map (·, #[])
  let mut fuel := fuel
  while work.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let (c, via) := work.back!
    work := work.pop
    if c == self then continue
    match (if isAux c then env.find? c else none) with
    | some ci =>
      if seen.contains c then continue
      seen := seen.insert c
      for u in (typeRefs ci ++ valueRefs ci).reverse do work := work.push (u, via.push c)
    | none =>
      match out.get? c with
      | some v => if via.size < v.size then out := out.insert c via
      | none => out := out.insert c via
  return (out, work.isEmpty)

def moduleOf? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

def sortNames (xs : Array Name) : Array Name := xs.qsort (·.toString < ·.toString)
def namesJ (xs : Array Name) : Json := toJson (xs.toList.map Name.toString)

end CascadeInspect

open CascadeInspect
def ours (n : Name) : Bool :=
  ["Cascade","Organization","BookI","BookII","Inquiry","Form","Ops","Combined","Prep","Reduce"].contains n.getRoot.toString
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut data : String := ""
  let mut count : Nat := 0
  let mut part : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]!
    unless ours n do continue
    let md := env.header.moduleData[i]!
    let imps := (md.imports.map (·.module)).filter ours
    data := data ++ "@" ++ n.toString ++ "\t" ++ String.intercalate " " (imps.toList.map Name.toString) ++ "\n"
    for ci in md.constants do
      if isAux ci.name then continue
      let refs := fun (a : Array Name) => ((expand env ci.name a).1.toArray.map (·.1)).filter fun x => ((moduleOf? env x).any ours)
      let showRefs := fun (a : Array Name) => String.intercalate "\t" ((sortNames a).toList.map Name.toString)
      data := data ++ (Json.arr #[toJson ci.name.toString, toJson (kindOf ci), toJson (showRefs (refs (typeRefs ci))), toJson (showRefs (refs (valueRefs ci)))]).compress ++ "\n"
      count := count + 1
      if data.utf8ByteSize > 110000 then
        IO.FS.writeFile s!"W/graph{part}.txt" data
        data := ""
        part := part + 1
  IO.FS.writeFile s!"W/graph{part}.txt" data
  logInfo s!"declarations {count}; files {part+1}"
