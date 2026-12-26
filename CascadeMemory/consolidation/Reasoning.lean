/-
What proofs establish and use on the way to their statements, read from compiled modules (reasoning.py).

    reasoning scan WANTED LIST OUT    module names, one per line: those to read, and all to import.  One JSON line per
                                      theorem of the first
    reasoning try JOBS LIST OUT       JOBS: one JSON line per trial.  A `reuse`, `extract` or `premises` that succeeds has
                                      passed Lean's kernel

`scan` records, for each theorem:

    stmt      its conclusion and its premises, as keys
    claims    every statement its proof establishes on the way, wherever a proof term of at least `minSize` nodes stands
              (a `have`, or an argument, whether or not the author stated it), with the premises that part uses
    binders   for each hypothesis or instance that is a structure: the fields the theorem uses, or `whole`

A key is a digest of an elaborated statement with universe levels, binder names and metadata erased and its variables
numbered by first occurrence.  Equal conclusion keys mean the same conclusion about variables of the same types.
A premise key numbers the variables of the conclusion first, so premises of two claims with one conclusion compare as
sets.  A variable that occurs in premises only is numbered inside each premise: how two premises share it is not in
the keys, and `try` settles it.  Nothing is unfolded, and nothing is read from a name or a docstring.

`try` builds the term a reuse needs and gives the changed theorem to the kernel under a fresh name, in memory only:

    {"kind": "reuse", "in": DECL, "concl": C, "prem": P, "by": THEOREM}     the part of DECL's proof that establishes (C, P), replaced
                                                                by an application of THEOREM to what is at hand there
    {"kind": "extract", "in": [DECL, …], "concl": C, "prem": P}            that part of the first, made a lemma and used in all
    {"kind": "premises", "in": DECL}                             each structure replaced by the fields that are used
    {"kind": "show", "in": DECL, "concl": C, "prem": P}          that part's claim, in Lean, under what it uses
    {"kind": "check", "in": DECL}                                who supplies its premises, and whether they contradict
    {"kind": "route", "in": WANTED}                              what assumes it, with both directions stated; also for a
                                                                definition that is a closed proposition
    {"kind": "recovers", "in": NEW, "original": DECL, "by": [DECL, …]}      NEW proves DECL's statement, and what NEW rests on
-/
import Lean
open Lean Meta

namespace Reasoning

/-- Proof terms smaller than this are not recorded as claims. -/
def minSize : Nat := 24
/-- Kiloheartbeats for one theorem of a scan, and for one trial. -/
def scanBudget : Nat := 400000
def tryBudget : Nat := 2000000
/-- Wall-clock seconds for one theorem or one trial. -/
def secondsEach : Nat := 30
/-- How many run at once. -/
def threads : Nat := 6

/-! ## keys -/

/-- Levels other than `Prop` and metadata erased. -/
partial def erase (e : Expr) : Expr :=
  e.replace fun
    | .sort l => some (if l.isZero then .sort .zero else .sort (.succ .zero))
    | .const n (_ :: _) => some (.const n [])
    | .mdata _ b => some (erase b)
    | _ => none

/-- 64 bits; `Expr.hash` has 32. -/
partial def dig (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 11 (hash i))
    | .fvar f => pure (mixHash 13 (hash f.name))
    | .mvar m => pure (mixHash 17 (hash m.name))
    | .sort l => pure (if l.isZero then 19 else 23)
    | .const c _ => pure (mixHash 29 (hash c.toString))
    | .app f a => return ← (do let h := mixHash 31 (mixHash (← dig f) (← dig a)); modify (·.insert e h); pure h)
    | .lam _ t b _ => pure (mixHash 37 (mixHash (← dig t) (← dig b)))
    | .forallE _ t b _ => pure (mixHash 41 (mixHash (← dig t) (← dig b)))
    | .letE _ t v b _ => pure (mixHash 43 (mixHash (← dig t) (mixHash (← dig v) (← dig b))))
    | .lit l => pure (mixHash 47 (hash l))
    | .mdata _ b => dig b
    | .proj s i b => pure (mixHash 53 (mixHash (hash s.toString) (mixHash (hash i) (← dig b))))
  modify (·.insert e h)
  return h

def key (e : Expr) : UInt64 := (dig (erase e)).run' {} |>.run

def hex (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - s.length) ++ s

/-- `e` with each local definition replaced by its value: a statement about `y := x` is one about `x`. -/
def plain (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasFVar && (← getLCtx).any (·.isLet) then zetaReduce e else return e

/-- `e` with every `let` in it replaced by its value. -/
partial def noLets (e : Expr) : Expr :=
  e.replace fun
    | .letE _ _ v b _ => some (noLets (b.instantiate1 v))
    | _ => none

/-- The free variables of `e` by first occurrence, each followed later by those of its type. -/
def ordered (start : Array FVarId) (e : Expr) : MetaM (Array FVarId) := do
  let mut out := start
  let add (out : Array FVarId) (e : Expr) : Array FVarId :=
    (collectFVars {} e).fvarIds.foldl (fun o f => if o.contains f then o else o.push f) out
  out := add out e
  let mut i := start.size
  while i < out.size do
    out := add out (← plain (← out[i]!.getType))
    i := i + 1
  return out

/-- `e` and the types of `vars` from `start` on, with the variables replaced by their numbers. -/
def numbered (vars : Array FVarId) (start : Nat) (e : Expr) : MetaM UInt64 := do
  let fs := vars.map Expr.fvar
  let ks := (Array.range vars.size).map fun i =>
    if i < start then mkConst (.num `x i) else mkConst (.num `y (i - start))
  let mut h := key (e.replaceFVars fs ks)
  for i in [start:vars.size] do
    h := mixHash h (key ((← plain (← vars[i]!.getType)).replaceFVars fs ks))
  return h

structure Claim where
  concl : UInt64
  prem : Array UInt64
  deriving BEq, Hashable

/-- The key of `s` proved by `v` (or of `s` under the hypotheses `hs`), and whether it names an owned constant. -/
def claimOf (s : Expr) (v : Expr) (hs : Array FVarId := #[]) : MetaM Claim := do
  let s ← plain s
  let data ← ordered #[] s
  let mut used := hs
  let mut todo := (collectFVars {} v).fvarIds
  let mut seen : FVarIdSet := {}
  while todo.size > 0 do
    let f := todo.back!
    todo := todo.pop
    if seen.contains f then continue
    seen := seen.insert f
    let d ← f.getDecl
    if let some x := d.value? then todo := todo ++ (collectFVars {} x).fvarIds
    if (← isProp d.type) && !used.contains f then used := used.push f
  let mut prem := #[]
  for h in used do
    if data.contains h then continue
    let t ← plain (← h.getType)
    prem := prem.push (← numbered (← ordered data t) data.size t)
  return { concl := ← numbered data 0 s, prem := (prem.qsort (· < ·)).toList.eraseReps.toArray }

/-! ## the parts of a proof -/

/-- Nodes of `e` as a tree, each shared part visited once: a proof can be billions of nodes as a tree. -/
partial def sizeIn (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  match e with
  | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. =>
    if let some n := (← get)[e]? then return n
    let n ← match e with
      | .app f a => return ← (do let n := (← sizeIn f) + (← sizeIn a) + 1; modify (·.insert e n); pure n)
      | .lam _ t b _ | .forallE _ t b _ => pure ((← sizeIn t) + (← sizeIn b) + 1)
      | .letE _ t v b _ => pure ((← sizeIn t) + (← sizeIn v) + (← sizeIn b) + 1)
      | .mdata _ b | .proj _ _ b => pure ((← sizeIn b) + 1)
      | _ => pure 1
    modify (·.insert e n)
    return n
  | _ => return 1

def size (e : Expr) : Nat := (sizeIn e).run' {} |>.run

/-- Has `e` at least `n` nodes?  Looks at no more than `n`. -/
def atLeast (n : Nat) (e : Expr) : Bool := (go e).run n |>.run.2 == 0
where go (e : Expr) : StateM Nat Unit := do
  if (← get) == 0 then return
  modify (· - 1)
  match e with
  | .app f a => go f; go a
  | .lam _ t b _ | .forallE _ t b _ => go t; go b
  | .letE _ t v b _ => go t; go v; go b
  | .mdata _ b | .proj _ _ b => go b
  | _ => return

/-- Is `e` a part of a proof that a claim is read from?  Its type, then. -/
def part? (e : Expr) : MetaM (Option Expr) := do
  match e with
  | .app .. | .proj .. | .letE .. => pure ()
  | _ => return none
  unless atLeast minSize e do return none
  let t ← inferType e
  unless ← isProp t do return none
  return some (← Core.betaReduce (← instantiateMVars t))

/-- A `have` states its claim; its proof's inferred type may read otherwise. -/
def stated? : Expr → Option (Expr × Expr)
  | .letE _ t v _ _ => some (t, v)
  | e => if e.isApp && e.getAppFn.isLambda then some (e.getAppFn.bindingDomain!, e.getAppArgs[0]!) else none

/-- `v` with each part that establishes something given to `k` (outermost first), which may put another proof there. -/
def overParts (v : Expr) (k : Expr → Expr → MetaM (Option Expr)) : MetaM Expr := do
  let told ← IO.mkRef ({} : Std.HashMap Expr Expr)
  Meta.transform v (pre := fun e => do
    Core.checkSystem "reasoning"
    if let some (t, p) := stated? e then
      if ← isProp t then told.modify (·.insert p t)
    if let some t ← part? e then
      if let some e' ← k e ((← told.get).getD e t) then return .done e'
    return .continue)

/-! ## what is used of a structure -/

/-- A structure's recursor on `x` written with projections, and matchers unfolded; every step is definitional. -/
def projected (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    Core.checkSystem "reasoning"
    let e := e.headBeta
    if let .proj s i b := e then
      let env ← getEnv
      if let some f := (getStructureInfo? env s).bind fun info => info.fieldNames[i]?.bind (getProjFnForField? env s ·) then
        let t ← whnfD (← inferType b)
        if t.isAppOf s then return .visit (mkApp (mkAppN (mkConst f t.getAppFn.constLevels!) t.getAppArgs) b)
      return .continue e
    let .const c us := e.getAppFn | return .continue e
    if let some e' ← unfoldMatcher? c us e then return .visit e'
    let .str s "casesOn" := c | return .continue e
    let env ← getEnv
    let some info := getStructureInfo? env s | return .continue e
    let some (.inductInfo i) := env.find? s | return .continue e
    let args := e.getAppArgs
    let n := i.numParams + 1 + i.numIndices
    if i.numIndices != 0 || args.size < n + 2 || i.isRec then return .continue e
    let x := args[n]!
    unless x.getAppFn.isFVar || x.isApp do return .continue e
    let ps := (Array.range info.fieldNames.size).map fun k =>
      match getProjFnForField? env s info.fieldNames[k]! with
      | some f => mkApp (mkAppN (mkConst f (if us.length > i.levelParams.length then us.tail! else us)) (args.extract 0 i.numParams)) x
      | none => Expr.proj s k x
    return .visit ((args[n + 1]!.beta ps).beta (args.extract (n + 2) args.size)))
where
  unfoldMatcher? (c : Name) (us : List Level) (e : Expr) : MetaM (Option Expr) := do
    if (← getMatcherInfo? c).isNone then return none
    let some (.defnInfo d) := (← getEnv).find? c | return none
    return some ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs).headBeta

/-- `x`, or a field of a field … of `x`: the fields taken, outermost last. -/
partial def chain? (env : Environment) (x : Expr) (e : Expr) : Option (List Name) :=
  if e == x then some [] else
  match e with
  | .proj s i b => do
    let l ← chain? env x b
    let info ← getStructureInfo? env s
    return l ++ [s ++ (← info.fieldNames[i]?)]
  | .mdata _ b => chain? env x b
  | _ => do
    let .const f _ := e.getAppFn | none
    let p ← env.getProjectionFnInfo? f
    guard (e.getAppNumArgs == p.numParams + 1)
    return (← chain? env x e.appArg!) ++ [f]

/-- Every longest chain of fields taken from `x` in `e`; `[]` where `x` itself is used. -/
partial def chains (env : Environment) (x : Expr) (e : Expr) (seen : IO.Ref (Std.HashSet Expr))
    (acc : Std.HashMap (List Name) Expr) : MetaM (Std.HashMap (List Name) Expr) := do
  Core.checkSystem "reasoning"
  if !e.hasAnyFVar (· == x.fvarId!) || (← seen.get).contains e then return acc
  seen.modify (·.insert e)
  if let some l := chain? env x e then return if acc.contains l then acc else acc.insert l e
  match e with
  | .app f a => chains env x a seen (← chains env x f seen acc)
  | .lam _ t b _ | .forallE _ t b _ => chains env x b seen (← chains env x t seen acc)
  | .letE _ t v b _ => chains env x b seen (← chains env x v seen (← chains env x t seen acc))
  | .mdata _ b | .proj _ _ b => chains env x b seen acc
  | _ => return acc

/-- The structure a type is an application of. -/
def structure? (t : Expr) : MetaM (Option Name) := do
  let .const s _ := t.getAppFn | return none
  return if isStructure (← getEnv) s && !(#[``Iff, ``Subtype, ``Prod, ``Sigma, `Set].contains s) then some s else none

/-- The theorem's statement and proof opened over its binders. -/
def opened (ci : ConstantInfo) (k : Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  let some v := ci.value? (allowOpaque := true) | throwError "no proof"
  forallTelescope ci.type fun xs c => k xs c (v.beta xs)

/-! ## scan -/

def proofOwner (n : Name) : Name :=
  match n with
  | .str p s => if s.startsWith "_proof_" || s.startsWith "_" then proofOwner p else n
  | _ => n

def J (l : List (String × Json)) : Json := Json.mkObj l
def nm (n : Name) : Json := Json.str n.toString
def hexs (a : Array UInt64) : Json := Json.arr (a.map (Json.str ∘ hex))

def limited (thousands : Nat) (x : MetaM α) : MetaM (Except String α) :=
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := thousands * 1000 }) <|
      Except.ok <$> x)
    fun e => return .error (← e.toMessageData.toString)

/-- The constant a proof term applies, through `have`s and binders. -/
partial def headOf (e : Expr) : Name :=
  match e with
  | .lam _ _ b _ | .letE _ _ _ b _ | .mdata _ b => headOf b
  | _ => match e.getAppFn with
    | .const n _ => n
    | .lam _ _ b _ => headOf b
    | _ => .anonymous

def binderRows (env : Environment) (xs : Array Expr) (c v : Expr) : MetaM (Array Json) := do
  let mut ss := #[]
  for x in xs do
    if let some s ← structure? (← inferType x) then ss := ss.push (x, s)
  if ss.isEmpty then return #[]
  let v ← projected v
  let mut out := #[]
  for (x, s) in ss do
    let seen ← IO.mkRef {}
    let mut acc : Std.HashMap (List Name) Expr := {}
    for e in #[c, v] ++ (← xs.mapM (inferType ·)) do acc ← chains env x e seen acc
    let d ← x.fvarId!.getDecl
    if acc.contains [] then continue                    -- used as a whole: nothing to say
    let used := (acc.toList.map (·.1.map (·.toString))).toArray.qsort fun a b => a.toString < b.toString
    let laws := ((getStructureInfo? env s).map (·.fieldNames)).getD #[]
    let taken := acc.toList.filterMap (·.1.head?)
    let mut idle := #[]
    for f in laws do
      if let some p := getProjFnForField? env s f then
        if !taken.contains p && !taken.contains (s ++ f) then idle := idle.push p
    out := out.push <| J [("name", nm d.userName), ("structure", nm s), ("info", Json.str (if d.binderInfo.isInstImplicit then "c" else "d")),
      ("used", toJson used), ("idle", Json.arr (idle.map nm))]
  return out

/-- The premise, or the field of one, that already says the conclusion, when the proof only hands it on. -/
def supplied (env : Environment) (xs : Array Expr) (c v : Expr) : MetaM (Option String) := do
  if atLeast 200 v then return none
  let v := (← projected v).eta
  for x in xs do
    if let some l := chain? env x v then
      let d ← x.fvarId!.getDecl
      if ← withReducible (isDefEq (← inferType v) c) then
        return some (".".intercalate (d.userName.toString :: l.map (·.toString)))
  return none

def scanOne (env : Environment) (ci : ConstantInfo) (m : Name) : MetaM Json := do
  let own := proofOwner ci.name
  let mut row := [("name", nm ci.name), ("owner", nm own), ("module", nm m),
    ("size", toJson (size ((ci.value? (allowOpaque := true)).getD (.bvar 0))))]
  match ← limited scanBudget (opened ci fun xs c v => do
      let hs ← (xs.filterM fun x => do isProp (← inferType x))
      let st ← claimOf (← Core.betaReduce c) c (hs.map (·.fvarId!))
      -- something the theorem is given that neither its conclusion nor a premise mentions is a premise too: from an
      -- element of an empty type anything follows, and a proof that has no such element cannot use that
      let mut met ← ordered #[] c
      for h in hs do met ← ordered met (← inferType h)
      let mut more := #[]
      for x in xs do
        if !met.contains x.fvarId! && !hs.contains x && !(← x.fvarId!.getBinderInfo).isInstImplicit then
          more := more.push (mixHash 59 (← numbered (← ordered #[] (← inferType x)) 0 (← inferType x)))
      let st := { st with prem := ((st.prem ++ more).qsort (· < ·)).toList.eraseReps.toArray }
      let seen ← IO.mkRef ({} : Std.HashMap Claim Nat)
      let texts ← IO.mkRef ({} : Std.HashMap Claim (Bool × Name))
      let sizes ← IO.mkRef ({} : Std.HashMap Expr Nat)
      discard <| overParts v fun p t => do
        let cl ← claimOf t p
        if cl.concl == st.concl && cl.prem.all st.prem.contains then return none      -- the statement itself, on its way
        let n ← sizes.modifyGet (sizeIn p).run
        if (← seen.get).getD cl 0 < n then
          seen.modify (·.insert cl n)
          texts.modify (·.insert cl (((t.find? fun
            | .const c _ => (`Cascade).isPrefixOf c || ((env.getModuleIdxFor? c).map fun i =>
                !(#[`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop].contains env.header.moduleNames[i.toNat]!.getRoot)).getD false
            | _ => false).isSome), headOf p))
        return none
      let tx ← texts.get
      let cls := (← seen.get).toArray.map fun (c, n) =>
        let (own, head) := tx.getD c (false, .anonymous)
        Json.arr #[Json.str (hex c.concl), hexs c.prem, toJson n, Json.bool own, nm head]
      return (st, cls, ← binderRows env xs c v, ← supplied env xs c v)) with
  | .ok (st, cls, bs, gave) =>
    if let some g := gave then row := row ++ [("supplied", Json.str g)]
    if own == ci.name then row := row ++ [("stmt", Json.arr #[Json.str (hex st.concl), hexs st.prem])]
    else row := row ++ [("stmt", Json.arr #[Json.str (hex st.concl), hexs st.prem]), ("aux", Json.bool true)]
    row := row ++ [("claims", Json.arr cls)] ++ (if bs.isEmpty then [] else [("binders", Json.arr bs)])
  | .error e => row := row ++ [("left_out", Json.str (e.take 200).toString)]
  return J row

/-! ## try -/

/-- A claim as `scan` prints it. -/
structure Named where
  concl : String
  prem : Array String

def Claim.says (c : Claim) (k : Named) : Bool := hex c.concl == k.concl && c.prem.map hex == k.prem

/-- Whether a module is the library's, whose results rest on nothing of ours. -/
def ofLibrary (env : Environment) (n : Name) : Bool :=
  ((env.getModuleIdxFor? n).map fun i =>
    #[`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop].contains env.header.moduleNames[i.toNat]!.getRoot).getD false

/-- `e` without each `have` or `let` that what follows it never uses. -/
partial def usedOnly (e : Expr) : Expr := (go e).run' {} |>.run
where
  drop (f a : Expr) : Expr := match f with
    | .lam _ _ b _ => if b.hasLooseBVar 0 then .app f a else b.lowerLooseBVars 1 1
    | _ => .app f a
  go (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
    match e with
    | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. =>
      if let some r := (← get)[e]? then return r
      let r ← match e with
        | .app f a => return ← (do let r := drop (← go f) (← go a); modify (·.insert e r); pure r)
        | .lam n t b i => pure (.lam n (← go t) (← go b) i)
        | .forallE n t b i => pure (.forallE n (← go t) (← go b) i)
        | .letE n t v b d => do
          let b ← go b
          if b.hasLooseBVar 0 then pure (.letE n (← go t) (← go v) b d) else pure (b.lowerLooseBVars 1 1)
        | .mdata _ b => go b
        | .proj s i b => pure (.proj s i (← go b))
        | _ => pure e
      modify (·.insert e r)
      return r
    | _ => return e

/-- Every constant `n` rests on, not looking behind `stop`. What a proof names and never uses does not count. -/
partial def reached (env : Environment) (n : Name) (stop : Array Name := #[]) : NameSet := (go n).run {} |>.run.2
where go (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if stop.contains n || ofLibrary env n then return
  let some ci := env.find? n | return
  for c in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (usedOnly · |>.getUsedConstants)).getD #[] do go c

def restsOn (env : Environment) (n target : Name) : Bool := (reached env n).contains target

/-- Every goal by a hypothesis at hand; a choice that leaves a later goal unmet is taken back. -/
partial def atHand : List MVarId → MetaM Bool
  | [] => return true
  | g :: gs => do
    if ← g.isAssigned then return ← atHand gs
    let t ← instantiateMVars (← g.getType)
    for d in ← g.withContext getLCtx do
      if d.isImplementationDetail then continue
      let ok ← g.withContext <| commitWhen do
        unless ← isDefEq t d.type do return false
        g.assign d.toExpr
        atHand gs
      if ok then return true
    return false

/-- `s` by `f`, its remaining premises found among what is at hand. -/
def byApplying (s f : Expr) : MetaM Expr := withoutModifyingState do
  let g ← mkFreshExprMVar s
  let gs ← g.mvarId!.apply f { allowSynthFailures := false }
  let (props, vals) ← gs.partitionM fun h => do isProp (← h.getType)
  unless ← atHand props do
    let left ← props.mapM fun h => do return m!"{← instantiateMVars (← h.getType)}"
    throwError "same conclusion, but no hypotheses here meet the premises together: {MessageData.joinSep left "; "}"
  for v in vals do
    unless ← v.isAssigned do throwError "the theorem's {← v.getTag} is not determined here"
  let r ← instantiateMVars g
  if r.hasExprMVar then throwError "something the theorem needs is not determined here"
  return r

def given (ci : ConstantInfo) (type value : Expr) : MetaM Unit := do
  let n := (`Reasoning.trial).append ci.name
  let e ← getEnv
  let value ← instantiateMVars value
  addDecl (.thmDecl { name := n, levelParams := ci.levelParams, type := type, value := value })
  setEnv e

def direct (e : Expr) : NameSet := e.getUsedConstants.foldl (·.insert ·) {}

def report (old new : Expr) : List (String × Json) :=
  let a := direct old
  let b := direct new
  [("size", Json.arr #[toJson (size old), toJson (size new)]),
   ("no_longer_cited", Json.arr ((a.toList.filter (!b.contains ·)).toArray.map nm)),
   ("newly_cited", Json.arr ((b.toList.filter (!a.contains ·)).toArray.map nm))]

/-- `ci`'s proof with every part whose claim has `k` replaced by what `put` gives for it. -/
def replaced (ci : ConstantInfo) (k : Named) (put : Expr → Expr → MetaM Expr) (enough : MetaM Bool := return false) :
    MetaM (Expr × Nat × Expr) :=
  opened ci fun xs _ body => do
    let n ← IO.mkRef 0
    let text ← IO.mkRef (mkConst ``True)
    let b ← overParts body fun e t => do
      if ← enough then return some e                       -- the rest is not looked at
      unless (← claimOf t e).says k do return none
      let r ← put t e
      n.modify (· + 1)
      let mut all := #[]
      for f in (collectFVars (collectFVars {} t) e).fvarIds do all ← ordered all (.fvar f)
      let ds := (← all.mapM (·.getDecl)).qsort (·.index < ·.index)
      text.set (← mkForallFVars (ds.map (·.toExpr)) t)
      return some r
    if (← n.get) == 0 then throwError "no part of the proof has that claim"
    return (← mkLambdaFVars xs b, ← n.get, ← text.get)

def pretty (e : Expr) : MetaM Json := do
  let f ← withOptions (fun o => (o.setBool `pp.fullNames true).set `format.width (100 : Nat)) (ppExpr e)
  return Json.str (toString f)

def tryReuse (ci : ConstantInfo) (k : Named) (by_ : Name) : MetaM (List (String × Json)) := do
  let env ← getEnv
  if restsOn env by_ (proofOwner ci.name) then
    return [("ok", Json.bool false), ("why", Json.str s!"circular: {by_} rests on {proofOwner ci.name}")]
  let some old := ci.value? (allowOpaque := true) | throwError "no proof"
  let (new, n, claim) ← replaced ci k fun t _ => do byApplying t (← mkConstWithFreshMVarLevels by_)
  given ci ci.type new
  return [("ok", Json.bool true), ("claim", ← pretty claim), ("times", toJson n)] ++ report old new

def tryExtract (cis : Array ConstantInfo) (k : Named) : MetaM (List (String × Json)) := do
  let some first := cis[0]? | throwError "no declaration"
  let lem ← IO.mkRef (none : Option (Expr × Expr))
  let _ ← replaced first k (enough := do return (← lem.get).isSome) fun t e => do
    let (t, e') := (← plain t, ← plain e)
    let fs := (collectFVars (collectFVars {} t) e').fvarIds
    let mut all := #[]
    for f in fs do all ← ordered all (.fvar f)
    for f in all do if (← f.getDecl).isLet then throwError "the part uses a local definition"
    -- a premise may name a local definition: it is bound with the rest, then replaced by its value
    let lets := (← getLCtx).foldl (init := #[]) fun a d => if d.isLet then a.push d else a
    let ds := ((← all.mapM (·.getDecl)) ++ lets).qsort (·.index < ·.index)
    let ys := ds.map (·.toExpr)
    if (← lem.get).isNone then lem.set (some (noLets (← mkForallFVars ys t), noLets (← mkLambdaFVars ys e')))
    return e
  let some (ty, val) := ← lem.get | throwError "no part of the proof has that claim"
  let name := `Reasoning.common
  let lvls := (collectLevelParams (collectLevelParams {} ty) val).params.toList
  addDecl (.thmDecl { name, levelParams := first.levelParams.filter lvls.contains, type := ty, value := val })
  let mut rows := #[]
  for ci in cis do
    let some old := ci.value? (allowOpaque := true) | throwError "no proof"
    let r ← limited tryBudget do
      let (new, n, _) ← replaced ci k fun t _ => do byApplying t (← mkConstWithFreshMVarLevels name)
      given ci ci.type new
      return [("in", nm ci.name), ("ok", Json.bool true), ("times", toJson n)] ++ report old new
    rows := rows.push <| J <| match r with
      | .ok r => r
      | .error e => [("in", nm ci.name), ("ok", Json.bool false), ("why", Json.str (e.take 400).toString)]
  return [("ok", Json.bool (rows.all fun r => (r.getObjValAs? Bool "ok").toOption == some true)),
    ("lemma", ← pretty ty), ("lemma_size", toJson (size val)), ("uses", Json.arr rows)]

/-- Each structure among the binders replaced by what is used of it, one after another. -/
def tryPremises (ci : ConstantInfo) : MetaM (List (String × Json)) := do
  let env ← getEnv
  let mut rows := #[]
  let mut type := ci.type
  let some old := ci.value? (allowOpaque := true) | throwError "no proof"
  let mut value := old
  let mut i := 0
  while true do
    let r ← limited tryBudget <| forallTelescope type fun xs c => do
      if h : i < xs.size then
        let x := xs[i]
        let some s ← structure? (← inferType x) | return some (none, 1)
        let c ← projected c
        let v ← projected (value.beta xs)
        let seen ← IO.mkRef {}
        let mut acc : Std.HashMap (List Name) Expr := {}
        let later := xs.extract (i + 1) xs.size
        for e in #[c, v] ++ (← later.mapM (inferType ·)) do acc ← chains env x e seen acc
        if acc.contains [] then return some (none, 1)
        -- a field used whole stands for what is taken from it: an order and its own `≤` are not two things
        let mut cs := acc.toList.toArray.filter fun (l, _) => !(acc.toList.any fun (p, _) => p.length < l.length && p.isPrefixOf l)
        -- a field whose type names another field comes after it
        let tys ← cs.mapM fun (_, e) => do return ((← instantiateMVars (← inferType e)))
        let mut order : Array Nat := #[]
        let mut left := (Array.range cs.size)
        while left.size > 0 do
          let ready := left.filter fun a => left.all fun b => a == b || !((tys[a]!).find? (· == cs[b]!.2)).isSome
          if ready.isEmpty then throwError "the fields used depend on each other"
          order := order ++ ready
          left := left.filter (!ready.contains ·)
        cs := order.map (cs[·]!)
        let rec go (k : Nat) (ys : Array Expr) : MetaM (Expr × Expr × Array Json) := do
          let swap (e : Expr) : Expr := Id.run do
            let e := e.replace fun t => (List.range ys.size).findSome? fun j => if t == cs[j]!.2 then some ys[j]! else none
            return e
          if h : k < cs.size then
            let (l, e) := cs[k]
            let t := swap (← Core.betaReduce (← inferType e))
            let bi := if (← isClass? t).isSome then BinderInfo.instImplicit else .default
            withLocalDecl ((l.getLast!).componentsRev.head!) bi t fun y => go (k + 1) (ys.push y)
          else
            -- the binders after `x`, their types rewritten too
            let rec rest (j : Nat) (zs : Array Expr) : MetaM (Expr × Expr) := do
              let sub (e : Expr) := (swap e).replaceFVars (later.extract 0 zs.size) zs
              if h : j < later.size then
                let d ← later[j].fvarId!.getDecl
                withLocalDecl d.userName d.binderInfo (sub d.type) fun z => rest (j + 1) (zs.push z)
              else
                let bs := xs.extract 0 i ++ ys ++ zs
                return (← mkForallFVars bs (sub c), ← mkLambdaFVars bs (sub v))
            let (t', v') ← rest 0 #[]
            return (t', v', ← ys.mapM fun y => do pretty (← inferType y))
        let (t', v', ps) ← go 0 #[]
        given ci t' v'
        let fields := ((getStructureInfo? env s).map (·.fieldNames)).getD #[]
        let taken := cs.filterMap (·.1.head?)
        let idle := fields.filterMap fun f => (getProjFnForField? env s f).filter (!taken.contains ·)
        return some (some (J [("structure", nm s), ("used", Json.arr ps), ("not_used", Json.arr (idle.map nm))], t', v'), cs.size)
      else return none
    match r with
    | .ok none => break
    | .ok (some (none, n)) => i := i + n
    | .ok (some (some (j, t', v'), n)) => rows := rows.push j; type := t'; value := v'; i := i + n
    | .error e =>
      rows := rows.push (J [("binder", toJson i), ("left_alone", Json.str (e.take 300).toString)])
      i := i + 1
  let changed := type != ci.type
  if changed then given ci type value
  let said ← if changed then pure [("statement", ← pretty type)] else pure []
  let failed := rows.any fun r => (r.getObjVal? "left_alone").isOk
  let why := if changed then [] else [("why", Json.str (if failed then "this program could not write the weaker theorem; that says nothing against the theorem"
    else "nothing to weaken: it assumes no structure, or its proof hands each one on whole"))]
  return [("ok", Json.bool (changed || !failed)), ("weaker", Json.bool changed), ("premises", Json.arr rows)] ++ why ++ said

/-- What a statement's premises rest on: who supplies each structure it assumes, and whether the premises are
contradictory as far as the automation tried here can tell. -/
def tryCheck (ci : ConstantInfo) : MetaM (List (String × Json)) := do
  let env ← getEnv
  let mut rows := #[]
  let (heads, supplied?) ← opened ci fun xs c v => do
    let mut hs := #[]
    for x in xs do
      let t ← inferType x
      let h := (← forallTelescope t fun _ b => pure b).getAppFn
      if let .const s _ := h then
        let owned := match env.getModuleIdxFor? s with
          | some i => !(#[`Mathlib, `Init, `Std, `Lean, `Batteries].contains env.header.moduleNames[i.toNat]!.getRoot)
          | none => false
        if owned && !hs.contains s then hs := hs.push s
    return (hs, ← supplied env xs c v)
  for s in heads do
    let mut free := #[]
    let mut under := #[]
    for (n, d) in env.constants.map₁ do
      if n.isInternalDetail || env.isProjectionFn n || n == ci.name then continue
      if (env.find? n).any (· matches .recInfo _) then continue
      let mut t := d.type
      let mut self := false
      let mut found := false
      while t.isForall do
        if t.bindingDomain!.getAppFn.isConstOf s then self := true
        t := t.bindingBody!
      found := t.getAppFn.isConstOf s && !(d matches .ctorInfo _)
      if found then if self then under := under.push n else free := free.push n
    if (env.find? s).any (fun d => !(d matches .inductInfo _)) then continue
    rows := rows.push <| J [("premise", nm s), ("suppliers", toJson free.size), ("for_example", Json.arr ((free.qsort (·.toString < ·.toString)).take 5 |>.map nm)),
      ("from_another", toJson under.size)]
  let absurd ← forallTelescope ci.type fun xs _ => do
    let props ← xs.filterM fun x => do isProp (← inferType x)
    if props.isEmpty then return "no propositional premise"
    let g ← mkFreshExprMVar (mkConst ``False)
    let r ← limited 200000 do
      let (some _, _) ← simpAll g.mvarId! (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)) | do
        let e ← instantiateMVars g
        if e.hasExprMVar then throwError "not closed"
        check e
        return true
      return false
    return match r with
      | .ok true => "contradictory: simp_all proves False from them"
      | _ => "simp_all does not derive False from them (not evidence that they can be met)"
  return [("ok", Json.bool true), ("premises", Json.arr rows), ("vacuous", Json.str absurd)]
    ++ (match supplied? with | some g => [("conclusion_supplied_by", Json.str g)] | none => [])

/-- Does `new` prove what `old` states, resting on each of `by_` and not on `old`? -/
def tryRecovers (new old : ConstantInfo) (by_ : Array Name) : MetaM (List (String × Json)) := do
  let env ← getEnv
  for b in by_ do unless env.contains b do throwError "{b} is not in these modules"
  let c ← mkConstWithFreshMVarLevels new.name
  let same ← withReducible (isDefEq (← inferType c) old.type)
  let v ← if same then instantiateMVars c else
    try forallTelescope old.type fun xs t => do mkLambdaFVars xs (← byApplying t c)
    catch _ => throwError "{new.name} does not give the statement of {old.name}: it is not the same statement, and applying it to that theorem's own premises does not close it"
  given old old.type v
  let all := reached env new.name
  let used := by_.filter all.contains
  -- a piece Lean split off the original's proof is the original's proof
  let mine (n : Name) := proofOwner n == old.name
  let circular := all.toList.any mine
  -- what the original's own proof applies and NEW reaches otherwise than through `by_`
  let apart := reached env new.name by_
  let mut cited : NameSet := {}
  let mut todo := [old.name]
  let mut seen : NameSet := {}
  while true do
    let n :: more := todo | break
    todo := more
    if seen.contains n then continue
    seen := seen.insert n
    let some v := (env.find? n).bind (·.value? (allowOpaque := true)) | continue
    for c in (usedOnly v).getUsedConstants do
      if mine c then todo := c :: todo else
      if !ofLibrary env c && (env.find? c matches some (.thmInfo _)) then cited := cited.insert c
  let both := (cited.toList.filter fun c => apart.contains c && !by_.contains c).toArray.qsort (·.toString < ·.toString)
  let ax ← collectAxioms new.name
  return [("ok", Json.bool (!circular && used.size == by_.size && !ax.contains ``sorryAx)), ("statement", Json.str (if same then "the same" else "follows by applying it")),
    ("rests_on", Json.arr (used.map nm)), ("does_not_rest_on", Json.arr ((by_.filter (!used.contains ·)).map nm)),
    ("rests_on_the_original", Json.bool circular), ("axioms", Json.arr ((ax.qsort (·.toString < ·.toString)).map nm)),
    ("also_rests_on_from_the_originals_proof", Json.arr (both.map nm)),
    ("size", J [("original", toJson (size ((old.value? (allowOpaque := true)).getD old.type))),
      ("new", toJson (size ((new.value? (allowOpaque := true)).getD new.type)))])]

/-- The results that assume `W : Wanted` or its negation, and what each direction between `W` and one of them is. -/
def tryRoute (w : Name) : MetaM (List (String × Json)) := do
  let env ← getEnv
  let some wi := env.find? w | throwError "{w} is not in these modules"
  let W ← if wi.type.isConstOf `Cascade.Wanted then pure (mkApp (mkConst `Cascade.Wanted.statement) (mkConst w))
    else if wi.type == mkSort levelZero && wi.levelParams.isEmpty then pure (mkConst w)
    else throwError "{w} is neither a `Cascade.Wanted` nor a definition that is a closed proposition"
  let isW (t : Expr) : Bool := t == W || (t.isAppOfArity ``Not 1 && t.appArg! == W)
  let mut rows := #[]
  let mut direct := #[]
  let mut mentions := #[]
  let mut alike := #[]
  for (n, d) in env.constants.map₁ do
    if n.isInternalDetail || !(d.type.find? (· == W)).isSome then continue
    let .thmInfo t := d | continue
    let r ← forallTelescope t.type fun xs c => do
      let mut at_ := none
      for x in xs do if isW (← inferType x) then at_ := some x
      if isW c && at_.isNone then return some (Sum.inl (J [("theorem", nm n), ("with", Json.arr (← (← xs.filterM fun x => do isProp (← inferType x)).mapM fun x => do pretty (← inferType x))),
        ("shows", Json.str (if c == W then "it holds" else "it fails")),
        ("axioms", Json.arr (((← collectAxioms n).qsort (·.toString < ·.toString)).map nm))]))
      if let (none, some (a, b)) := (at_, c.iff?) then
        if let some (mine, other) := if isW a then some (a, b) else if isW b then some (b, a) else none then
          return some (Sum.inr (Sum.inl (J [("theorem", nm n), ("says_of", ← pretty mine), ("equivalent_to", ← pretty other),
            ("with", Json.arr (← (← xs.filterM fun x => do isProp (← inferType x)).mapM fun x => do pretty (← inferType x)))])))
      let some h := at_ | return none
      let others := xs.filter (· != h)
      let H ← mkForallFVars others c
      let mut prem := #[]
      for x in others do if ← isProp (← inferType x) then prem := prem.push (← pretty (← inferType x))
      let sign := if (← inferType h) == W then W else mkNot W
      return some (Sum.inr (Sum.inr (J [("theorem", nm n), ("assumes", ← pretty sign), ("with", Json.arr prem),
        ("gives", ← pretty H), ("key", Json.str (hex (← claimOf c c).concl)),
        ("converse_to_prove", ← pretty (← mkArrow H sign))])))
    match r with
    | some (.inl j) => direct := direct.push j
    | some (.inr (.inl j)) => alike := alike.push j
    | some (.inr (.inr j)) => rows := rows.push (n, j)
    | none => mentions := mentions.push n
  let mut users := #[]
  for (n, _) in rows do
    let mut us := #[]
    for (m, d) in env.constants.map₁ do
      if m != n && !m.isInternalDetail && (d.type.getUsedConstants.contains n || ((d.value? (allowOpaque := true)).any (·.getUsedConstants.contains n))) then us := us.push m
    users := users.push us
  let st ← match env.find? w with
    | some (.defnInfo d) => pretty (if d.value.isAppOfArity `Cascade.Wanted.mk 1 then d.value.appArg!.headBeta else d.value)
    | _ => throwError "{w} is not an open statement in these modules"
  return [("ok", Json.bool true), ("statement", st), ("settled_by", Json.arr direct),
    ("equivalent", Json.arr alike),                          -- a characterization: the statement stays as open as the other side
    ("assumed_by", Json.arr ((rows.zip users).map fun ((_, j), us) => j.setObjVal! "used_by" (Json.arr (us.map nm)))),
    ("other_mentions", Json.arr (mentions.map nm))]

/-! ## the program -/

def runMeta (env : Environment) (x : MetaM α) (stop : Option IO.CancelToken := none) : IO α := do
  let ctx : Core.Context :=
    { fileName := "<reasoning>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000, cancelTk? := stop }
  let (a, _) ← (x.run' {} {}).toIO ctx { env }
  return a

def names (path : String) : IO (Array Name) := do
  return (← IO.FS.lines path).filter (· ≠ "") |>.map String.toName

unsafe def load (mods : Array Name) : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  importModules (mods.map fun m => { module := m }) {} (loadExts := true)

def simpAux (n : Name) : Bool :=
  n.components.any fun
    | .str _ s => ["_simp_", "_unsafe_", "match_", "eq_", "_auxLemma", "sizeOf_spec", "injEq"].any (fun (p : String) => s.startsWith p)
        || ["_unary", "eq_def", "congr_simp", "induct", "fun_cases", "induct_unfolding"].contains s
    | _ => false

/-- One line of `out` for each of `all`, in order, `threads` at a time. -/
def together (all : Array α) (out : String) (f : IO.CancelToken → α → IO Json) : IO Unit := do
  let next ← IO.mkRef 0
  let watched ← IO.mkRef (Array.replicate threads (none : Option (Nat × IO.CancelToken)))
  let done ← IO.mkRef (Array.replicate all.size "")
  let work (me : Nat) : IO Unit := do
    repeat
      let i ← next.modifyGet fun n => (n, n + 1)
      if h : i < all.size then
        let stop ← IO.CancelToken.new
        let t := some ((← IO.monoMsNow), stop)
        watched.modify (·.set! me t)
        let line := (← f stop all[i]).compress
        watched.modify (·.set! me none)
        done.modify (·.set! i line)
      else break
  let ts ← (List.range threads).mapM fun me => IO.asTask (work me) .dedicated
  while !(← ts.allM fun t => IO.hasFinished t) do                       -- the budget counts allocations; a loop may make none
    for w in ← watched.get do
      if let some (t, stop) := w then if (← IO.monoMsNow) - t > secondsEach * 1000 then stop.set
    IO.sleep 100
  for t in ts do IO.ofExcept t.get
  let h ← IO.FS.Handle.mk out .write
  for line in ← done.get do h.putStrLn line
  h.flush

unsafe def scan (wanted list out : String) : IO Unit := do
  let mods ← names wanted
  let env ← load (← names list)
  let want := mods.foldl (fun (s : NameSet) m => s.insert m) {}
  let mut todo := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless want.contains m do continue
    for c in env.header.moduleData[i]!.constNames do
      if simpAux ((privateToUserName? c).getD c) then continue
      if env.isProjectionFn c then continue
      if let some (.thmInfo t) := env.find? c then todo := todo.push (ConstantInfo.thmInfo t, m)
  together todo out fun stop (ci, m) => do
    try runMeta env (scanOne env ci m) stop
    catch e => pure (J [("name", nm ci.name), ("owner", nm (proofOwner ci.name)), ("module", nm m), ("left_out", Json.str (toString e))])
  IO.println s!"{todo.size} theorems of {mods.size} modules"

unsafe def attempt (jobs list out : String) : IO Unit := do
  let env ← load (← names list)
  together ((← IO.FS.lines jobs).filter (!·.isEmpty)) out fun stop line => do
    let j ← IO.ofExcept (Json.parse line)
    let str (k : String) : Except String String := j.getObjValAs? String k
    let find (n : String) : MetaM ConstantInfo := do
      let some ci := (← getEnv).find? n.toName | throwError "{n} is not in these modules"
      return ci
    let key : IO Named := do
      return { concl := ← IO.ofExcept (str "concl"), prem := ← IO.ofExcept (j.getObjValAs? (Array String) "prem") }
    let r ← try runMeta env (do
        let r ← limited tryBudget do
          match ← IO.ofExcept (str "kind") with
          | "reuse" => tryReuse (← find (← IO.ofExcept (str "in"))) (← key) (← IO.ofExcept (str "by")).toName
          | "extract" =>
            let ns ← IO.ofExcept (j.getObjValAs? (Array String) "in")
            tryExtract (← ns.mapM find) (← key)
          | "premises" => tryPremises (← find (← IO.ofExcept (str "in")))
          | "show" =>
            let (_, n, claim) ← replaced (← find (← IO.ofExcept (str "in"))) (← key) fun _ e => pure e
            return [("ok", Json.bool true), ("claim", ← pretty claim), ("times", toJson n)]
          | "check" => tryCheck (← find (← IO.ofExcept (str "in")))
          | "recovers" =>
            tryRecovers (← find (← IO.ofExcept (str "in"))) (← find (← IO.ofExcept (str "original")))
              ((← IO.ofExcept (j.getObjValAs? (Array String) "by")).map String.toName)
          | "route" => tryRoute (← IO.ofExcept (str "in")).toName
          | k => throwError "unknown kind {k}"
        return match r with
          | .ok l => l
          | .error e => [("ok", Json.bool false), ("why", Json.str (e.take 600).toString)]) stop
      catch e => pure [("ok", Json.bool false), ("why", Json.str (if ← stop.isSet then s!"stopped after {secondsEach} s" else toString e))]
    return J (("job", j) :: r)

end Reasoning

unsafe def main : List String → IO UInt32
  | ["scan", wanted, list, out] => do Reasoning.scan wanted list out; return 0
  | ["try", jobs, list, out] => do Reasoning.attempt jobs list out; return 0
  | _ => do IO.eprintln "reasoning scan WANTED LIST OUT | reasoning try JOBS LIST OUT"; return 2
