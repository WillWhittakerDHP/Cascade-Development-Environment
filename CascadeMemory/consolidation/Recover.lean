/-
Checked directional recovery (M2 is directional).

This file is not run on its own: `compare.py recover` writes one Lean file per batch of requests that imports the
head revision's modules, then this file's body with the skeleton digests of `Dump.lean` inserted at `--@DIGESTS@`
(the same code, so a digest printed here is the digest the facts record), then, per request, the old statement
with its adapter as a theorem and one of the commands below.  Each command prints one line
`CASCADE-RECOVER {json}`; the driver compares the printed digests with the facts of both revisions.

`#cascade_recover_theorem K NEW OLD CONV`
  K is a theorem whose type is the old statement (written with the head's names) and whose value is the adapter.
  The adapter must be an application of NEW at the old binders: its proof arguments are built from the old
  hypotheses by pairing, projection, abstraction (currying), application of a hypothesis and `Iff.mp`/`Iff.mpr`;
  its data arguments contain no proof and no citation of the deleted result; the result may be projected
  (`And.left`, `.1`) or taken in one direction of an iff.  Anything else (an arbitrary proof, a citation of NEW
  that is not the application, the deleted result OLD, `sorryAx`) is a rejection.  CONV, when not empty, is an
  adapter for the converse, `OLD-STATEMENT → NEW's type`, checked with the same rules (its head is the hypothesis).

`#cascade_recover_def K OLDDEF NEW`
  OLDDEF is the old definition rebuilt from its source; K is a theorem `∀ params constraints, OLDDEF params = NEW
  params` (or `↔`).  The parameters must be OLDDEF's own, in order, and NEW must have OLDDEF's type (aligned
  parameters); any further binders are constraints, recorded as the scope at which the bodies agree.  An `Iff.intro`
  whose direction does not use its hypothesis is a bare iff between already proved propositions: rejected.
-/
import Lean

namespace CascadeRecover.D
open Lean
--@DIGESTS@
end CascadeRecover.D

open Lean Meta Elab Command

namespace CascadeRecover

/-- The complete binder list of a type, as `Dump.lean` (facts, version 2) writes it. -/
def bindJson (lps : Array Name) (ty : Expr) : Json := Id.run do
  let (bs, _) := D.peelForalls ty
  let mut out : Array Json := #[]
  for j in [0:bs.size] do
    let b := bs[j]!
    let s := D.skel lps b.type
    out := out.push (Json.mkObj [("bi", Json.str (String.singleton (D.biChar b.bi))),
      ("t", Json.mkObj [("d", Json.str s.h.kept), ("c", Json.arr (s.consts.map D.nameJ)),
                        ("v", Json.arr (s.vars.map fun k => toJson (j - 1 - k)))])])
  return Json.arr out

structure Found where
  tags : Array String := #[]
  bad : Array String := #[]
  usedHead : Nat := 0
  used : Std.HashSet FVarId := {}
  discharged : Array Json := #[]

abbrev FM := StateRefT Found MetaM

def addTag (t : String) : FM Unit :=
  modify fun s => if s.tags.contains t then s else { s with tags := s.tags.push t }

def addBad (t : String) : FM Unit := modify fun s => { s with bad := s.bad.push t }

def noteFVars (e : Expr) : FM Unit := do
  for x in (collectFVars {} e).fvarIds do
    modify fun s => { s with used := s.used.insert x }

def isThm (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.thmInfo _) => true
  | _ => false

/-- A data argument: no proof inside, nothing forbidden, fully determined. -/
def dataArg (forbidden : Array Name) (e : Expr) : FM Unit := do
  let env ← getEnv
  let e ← instantiateMVars e
  if e.hasMVar then addBad "an argument is not determined"
  noteFVars e
  for c in e.getUsedConstants do
    if forbidden.contains c then addBad s!"a data argument cites {c}"
    else if isThm env c then addBad s!"a data argument contains the proof {c}"
  match e.consumeMData with
  | .fvar x =>
    if (← x.getDecl).binderInfo.isInstImplicit then addTag "instance_from_scope"
  | e' =>
    if e'.hasFVar then addTag "instantiation"
    else if (← isClass? (← inferType e')).isSome then addTag "instance_global"
    else addTag "instantiation"

mutual
/-- A proof argument: built from the old hypotheses by the recognized transformations only. -/
partial def proofArg (forbidden : Array Name) (e : Expr) : FM Unit := do
  let e := e.consumeMData
  -- (b) a closed proof: it uses no hypothesis of the adapter's context (only binders it introduces itself, and
  -- the data binders that fix which proposition it proves), so it proves the instantiated premise outright.
  -- Discharging a premise outright only strengthens the recovered use (Owner's ruling).
  if !e.isFVar then
    let e' ← instantiateMVars e
    let mut usesHyp := e'.hasMVar
    for x in (collectFVars {} e').fvarIds do
      if ← isProof (mkFVar x) then usesHyp := true
    if !usesHyp then
      let ty ← inferType e'
      let tyS := toString (← ppExpr ty)
      let pfS := toString (← ppExpr e')
      addTag "discharged_outright"
      modify fun s => { s with discharged := s.discharged.push (Json.mkObj
        [("premise", Json.str tyS), ("proof", Json.str pfS)]) }
      return
  match e with
  | .fvar x => modify fun s => { s with used := s.used.insert x }
  | .lam .. =>
    addTag "abstraction"
    lambdaTelescope e fun _ b => proofArg forbidden b
  | .proj ``And _ b => addTag "projection"; proofArg forbidden b
  | _ =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match f with
    | .const ``And.intro _ =>
      addTag "pairing"; for a in args[2:] do arg forbidden a
    | .const ``And.left _ | .const ``And.right _ =>
      addTag "projection"; for a in args[2:] do arg forbidden a
    | .const ``Iff.mp _ | .const ``Iff.mpr _ =>
      addTag "iff_direction"; for a in args[2:] do arg forbidden a
    | .const ``id _ => for a in args[1:] do arg forbidden a
    | .fvar x =>
      modify fun s => { s with used := s.used.insert x }
      addTag "application"
      for a in args do arg forbidden a
    | .const n _ => addBad s!"a proof argument is built with {n}, not from the old binders"
    | _ => addBad "a proof argument is not built from the old binders"

partial def arg (forbidden : Array Name) (a : Expr) : FM Unit := do
  if ← isProof a then proofArg forbidden a else dataArg forbidden a
end

/-- The adapter's result: an application of the head (the new result, or the hypothesis for a converse). -/
partial def result (isHead : Expr → Bool) (forbidden : Array Name) (e : Expr) : FM Unit := do
  let e := e.consumeMData
  match e with
  | .lam .. =>
    addTag "abstraction"
    lambdaTelescope e fun _ b => result isHead forbidden b
  | .proj ``And _ b => addTag "conclusion_projection"; result isHead forbidden b
  | _ =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if isHead f then
      modify fun s => { s with usedHead := s.usedHead + 1 }
      addTag "application"
      for a in args do arg forbidden a
    else match f with
      | .const ``And.intro _ | .const ``Iff.intro _ =>
        if args.size < 4 then addBad "an unapplied pairing" else
        addTag "pairing"
        for a in args[2:] do result isHead forbidden a
      | .const ``Iff.mp _ | .const ``Iff.mpr _ =>
        if args.size < 3 then addBad "an unapplied iff direction" else
        addTag "iff_direction"; result isHead forbidden args[2]!
        for a in args[3:] do arg forbidden a
      | .const ``And.left _ | .const ``And.right _ =>
        if args.size < 3 then addBad "an unapplied projection" else
        addTag "conclusion_projection"; result isHead forbidden args[2]!
        for a in args[3:] do arg forbidden a
      | .const ``id _ =>
        if args.size < 2 then addBad "an unapplied id" else
        result isHead forbidden args[1]!
        for a in args[2:] do arg forbidden a
      | .const n _ => addBad s!"the recovery ends at {n}, not at the endpoint"
      | _ => addBad "the recovery is not an application of the endpoint"

/-- Analyse an adapter `v` (a closed term): its leading lambdas are the old binders. -/
def analyse (v : Expr) (isHead : Expr → Bool) (forbidden : Array Name) (headIsBinder : Bool) :
    MetaM Found := do
  let env ← getEnv
  let mut pre : Found := {}
  for c in v.getUsedConstants do
    if forbidden.contains c then pre := { pre with bad := pre.bad.push s!"the adapter cites {c}" }
  let (_, st) ← (lambdaTelescope v fun xs b => do
      let isHead' : Expr → Bool := fun f =>
        if headIsBinder then (xs.size > 0 && f == xs[0]!) else isHead f
      result isHead' forbidden b
      -- a hypothesis of the old statement that the application does not use: a dropped premise
      let s ← get
      for x in (if headIsBinder then xs.extract 1 xs.size else xs) do
        if (← isProof x) && !s.used.contains x.fvarId! then addTag "drop_premise"
      ).run pre
  if st.usedHead == 0 then
    return { st with bad := st.bad.push "the endpoint is not applied: an unused citation is no recovery" }
  return st

def valueOf? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def jsonOf (lps : Array Name) (ty : Expr) : Json :=
  (D.skel lps ty).json [("binders", bindJson lps ty)]

def report (fields : List (String × Json)) : CommandElabM Unit :=
  logInfo m!"CASCADE-RECOVER {(Json.mkObj fields).compress}"

def axiomsJ (n : Name) : CoreM Json := do
  let xs ← collectAxioms n
  return Json.arr ((xs.qsort (·.toString < ·.toString)).map D.nameJ)

elab "#cascade_recover_theorem " k:str new:str old:str conv:str : command => do
  let kN := k.getString.toName
  let newN := new.getString.toName
  let oldN := old.getString.toName
  let env ← getEnv
  let some ci := env.find? kN | throwError "no recovery theorem {kN}"
  let some nci := env.find? newN | throwError "the new result {newN} is not in the head revision"
  let lps := ci.levelParams.toArray
  let forbidden := #[oldN, ``sorryAx, kN]
  let mut fields : List (String × Json) := [("request", Json.str k.getString), ("kind", Json.str "theorem")]
  let some v := valueOf? ci | throwError "{kN} has no value"
  let found ← liftTermElabM <| analyse v (fun f => f.isConstOf newN) forbidden false
  let mut bad := found.bad
  -- reliance on the deleted result: the new result must not rest on it when the head still holds the name
  if env.contains oldN then
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := #[newN]
    let mut steps := 0
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      steps := steps + 1
      if steps > 200000 then
        bad := bad.push "the new result's dependencies are too many to show it does not rest on the old one"
        break
      if seen.contains n then continue
      seen := seen.insert n
      if n == oldN && n != newN then
        bad := bad.push s!"the new result rests on the old one ({oldN}): circular recovery"
        break
      if let some c := env.find? n then
        for m in c.type.getUsedConstants ++ ((valueOf? c).map (·.getUsedConstants) |>.getD #[]) do
          if !seen.contains m then todo := todo.push m
  fields := fields ++ [("old", jsonOf lps ci.type), ("new", jsonOf nci.levelParams.toArray nci.type),
                       ("tags", toJson found.tags), ("discharged_outright", Json.arr found.discharged)]
  if conv.getString != "" then
    let lvls := ci.levelParams.map mkLevelParam
    if nci.levelParams.length != lvls.length then
      bad := bad.push "converse: the universe parameters do not align"
    else
      let newTy := nci.type.instantiateLevelParams nci.levelParams lvls
      let stmt := mkForall `old .default ci.type newTy
      match Parser.runParserCategory env `term conv.getString with
      | .error e => bad := bad.push s!"converse: {e}"
      | .ok stx =>
        let r ← liftTermElabM <| Term.withLevelNames ci.levelParams do
          try
            let pf ← Term.withoutErrToSorry do
              let pf ← Term.elabTermEnsuringType stx stmt
              Term.synthesizeSyntheticMVarsNoPostponing
              pure pf
            let pf ← instantiateMVars pf
            if pf.hasMVar then return Except.error "converse: the adapter is not determined"
            unless ← isDefEq (← inferType pf) stmt do return Except.error "converse: the adapter has another type"
            addDecl (.thmDecl { name := kN ++ `converse, levelParams := ci.levelParams, type := stmt, value := pf })
            let f ← analyse pf (fun _ => false) forbidden true
            return Except.ok f
          catch e => return Except.error s!"converse: {← e.toMessageData.toString}"
        match r with
        | .error e => bad := bad.push e
        | .ok f =>
          bad := bad ++ f.bad
          fields := fields ++ [("converse_tags", toJson f.tags)]
  fields := fields ++ [("bad", toJson bad), ("axioms", ← liftCoreM (axiomsJ kN))]
  report fields

/-- Every `Iff.intro` in a proof whose direction does not use its hypothesis. -/
partial def bareIffs (e : Expr) (acc : Nat := 0) : MetaM Nat := do
  match e with
  | .mdata _ b => bareIffs b acc
  | .lam _ t b _ => bareIffs b (← bareIffs t acc)
  | .forallE _ t b _ => bareIffs b (← bareIffs t acc)
  | .letE _ t v b _ => bareIffs b (← bareIffs v (← bareIffs t acc))
  | .proj _ _ b => bareIffs b acc
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let mut n := acc
    if f.isConstOf ``Iff.intro && args.size == 4 then
      for d in #[args[2]!, args[3]!] do
        let d' ← if d.consumeMData.isLambda then pure d.consumeMData else etaExpand d
        match d' with
        | .lam _ _ b _ => if !b.hasLooseBVar 0 then n := n + 1
        | _ => n := n + 1
    n ← bareIffs f n
    for a in args do n ← bareIffs a n
    return n
  | _ => return acc

elab "#cascade_recover_def " k:str olddef:str new:str : command => do
  let kN := k.getString.toName
  let oldN := olddef.getString.toName
  let newN := new.getString.toName
  let env ← getEnv
  let some ci := env.find? kN | throwError "no pointwise theorem {kN}"
  let some oci := env.find? oldN | throwError "no rebuilt old definition {oldN}"
  let some nci := env.find? newN | throwError "the new definition {newN} is not in the head revision"
  let lps := ci.levelParams.toArray
  let mut bad : Array String := #[]
  let mut fields : List (String × Json) := [("request", Json.str k.getString), ("kind", Json.str "definition")]
  let r ← liftTermElabM <| forallTelescope ci.type fun xs concl => do
    let mut bad : Array String := #[]
    let (mode, l, r) ← match concl.eq?, concl.iff? with
      | some (_, l, r), _ => pure ("eq", l, r)
      | none, some (l, r) => pure ("iff", l, r)
      | none, none => do bad := bad.push "the statement is not a pointwise equality or iff"; pure ("none", concl, concl)
    let la := l.getAppArgs
    let m := la.size
    unless l.getAppFn.isConstOf oldN && r.getAppFn.isConstOf newN do
      bad := bad.push "the statement does not compare the old definition with the new one"
    unless r.getAppArgs == la && m ≤ xs.size && (List.range m).all (fun j => la[j]! == xs[j]!) do
      bad := bad.push "the two sides are not applied to the same parameters, in order"
    let lvls := oci.levelParams.map mkLevelParam
    if nci.levelParams.length != lvls.length then
      bad := bad.push "the universe parameters do not align"
    else
      let ot := oci.type
      let nt := nci.type.instantiateLevelParams nci.levelParams lvls
      unless ← isDefEq ot nt do bad := bad.push "the parameters do not align: the types differ"
    let mut cons : Array Json := #[]
    for x in xs.extract (min m xs.size) xs.size do
      let d ← x.fvarId!.getDecl
      let fmt ← ppExpr d.type
      cons := cons.push (Json.mkObj [("bi", Json.str (String.singleton (D.biChar d.binderInfo))),
                                     ("text", Json.str (toString fmt))])
    return (mode, cons, bad)
  let (mode, cons, b0) := r
  bad := bad ++ b0
  let some v := valueOf? ci | throwError "{kN} has no value"
  for c in v.getUsedConstants do
    if c == ``sorryAx then bad := bad.push "the proof uses sorry"
  let nb ← liftTermElabM <| bareIffs v
  if nb > 0 then
    bad := bad.push "a bare iff between already proved propositions: a direction does not use its hypothesis"
  let ov := (valueOf? oci).getD (mkConst ``Unit)
  fields := fields ++ [("mode", Json.str mode), ("constraints", Json.arr cons),
    ("old", (jsonOf oci.levelParams.toArray oci.type).mergeObj
              (Json.mkObj [("value", (D.skel oci.levelParams.toArray ov).json)])),
    ("new", (jsonOf nci.levelParams.toArray nci.type).mergeObj
              (Json.mkObj [("value", (D.skel nci.levelParams.toArray ((valueOf? nci).getD (mkConst ``Unit))).json)])),
    ("statement", jsonOf lps ci.type), ("bad", toJson bad), ("axioms", ← liftCoreM (axiomsJ kN))]
  report fields

/-- A declaration of the old revision rebuilt from its source because the head replaced it by an expression:
its digests, for the driver to compare with the old facts. -/
elab "#cascade_recover_aux " k:str : command => do
  let kN := k.getString.toName
  let some ci := (← getEnv).find? kN | throwError "no rebuilt declaration {kN}"
  let lps := ci.levelParams.toArray
  report [("aux", Json.str k.getString), ("type", jsonOf lps ci.type),
          ("value", (D.skel lps ((valueOf? ci).getD (mkConst ``Unit))).json)]

/-- A bridge `old = expression` proved by definitional unfolding alone (`rfl`, `Eq.refl`, `funext` of those). -/
elab "#cascade_recover_bridge " k:str : command => do
  let kN := k.getString.toName
  let some ci := (← getEnv).find? kN | throwError "no bridge {kN}"
  let v := (valueOf? ci).getD (mkConst ``Unit)
  let allowed : Array Name := #[``rfl, ``Eq.refl, ``funext, ``HEq.refl, ``Iff.rfl, ``Iff.refl, ``id]
  let others := v.getUsedConstants.filter fun c => !allowed.contains c && !(ci.type.getUsedConstants.contains c)
  report [("bridge", Json.str k.getString), ("statement", jsonOf ci.levelParams.toArray ci.type),
          ("definitional", toJson others.isEmpty), ("other_constants", toJson (others.map toString))]

end CascadeRecover
