/-
The finder's reader (CE-36): elaborated declarations of compiled modules, one JSON line per constant.

    dump names OLEAN...            one line per file: its module's constant names and direct imports (no import)
    dump run LIST                  LIST has lines `Module/Path<TAB>output.jsonl`; the modules are imported together
                                   (one `importModules`, extensions loaded) and each module's own constants are
                                   written, sorted by name.  Exit 3 when the import fails (e.g. two modules of the
                                   list declare one name): the driver then splits the list.

Nothing is elaborated and no name or text is interpreted: every structural field is read off `Expr`.

A *skeleton* of an expression is the expression with every constant replaced by its index in first-occurrence
order (the ordered constant list is kept beside the digest), binder names and `mdata` erased, universe levels
normalized with parameters by position, bound variables by de Bruijn index, and variables bound outside the
expression (the binders a side was peeled from) by first-occurrence index.  `d` is exact; `d0` is loose: binder
info and universe levels erased (only `Prop` against any other sort is kept).  Digests are 128 bits (two
independent 64-bit mixes).
-/
import Lean
open Lean

namespace Dump

/-! ## digests -/

@[inline] def mixB (x y : UInt64) : UInt64 :=
  let k1 : UInt64 := 0x9E3779B97F4A7C15
  let k2 : UInt64 := 0xBF58476D1CE4E5B9
  let k3 : UInt64 := 0x94D049BB133111EB
  let z : UInt64 := (x ^^^ (y + k1 + (x <<< 6) + (x >>> 2))) * k2
  let z : UInt64 := (z ^^^ (z >>> 29)) * k3
  z ^^^ (z >>> 31)

structure H4 where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  deriving Inhabited

@[inline] def H4.leaf (tag x y : UInt64) : H4 :=
  let a := mixHash (tag * 0x100000001B3 + 1) x
  let b := mixB (tag * 0x9E3779B1 + 7) y
  ⟨a, b, a, b⟩

/-- A leaf whose loose half (`c`, `d`) is hashed from other data than its exact half. -/
@[inline] def H4.leaf2 (tag x y x0 y0 : UInt64) : H4 :=
  ⟨mixHash (tag * 0x100000001B3 + 1) x, mixB (tag * 0x9E3779B1 + 7) y,
   mixHash (tag * 0x100000001B3 + 1) x0, mixB (tag * 0x9E3779B1 + 7) y0⟩

@[inline] def H4.mix (h g : H4) : H4 :=
  ⟨mixHash h.a g.a, mixB h.b g.b, mixHash h.c g.c, mixB h.d g.d⟩

@[inline] def H4.tag (t : UInt64) (h : H4) : H4 :=
  ⟨mixHash t h.a, mixB (t + 0x51) h.b, mixHash t h.c, mixB (t + 0x51) h.d⟩

/-- Mixed into the binder-info-keeping half only. -/
@[inline] def H4.tagBI (t : UInt64) (h : H4) : H4 :=
  ⟨mixHash (t + 0x7001) h.a, mixB (t + 0x7003) h.b, h.c, h.d⟩

def hex16 (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def H4.kept (h : H4) : String := hex16 h.a ++ hex16 h.b
def H4.erased (h : H4) : String := hex16 h.c ++ hex16 h.d

def natHash (n : Nat) : UInt64 × UInt64 := Id.run do
  let mut m := n
  let mut a : UInt64 := 0x1234567
  let mut b : UInt64 := 0x89abcdef
  let base : Nat := 18446744073709551616
  let mut fuel := 4096
  while fuel > 0 do
    fuel := fuel - 1
    let w := (m % base).toUInt64
    a := mixHash a w
    b := mixB b w
    m := m / base
    if m == 0 then break
  return (a, b)

def strHash (s : String) : UInt64 × UInt64 := Id.run do
  let mut a : UInt64 := 0x777
  let mut b : UInt64 := 0x999
  for ch in s.toList do
    a := mixHash a ch.toNat.toUInt64
    b := mixB b ch.toNat.toUInt64
  return (a, b)

partial def lvlHash (lps : Array Name) : Level → UInt64 × UInt64
  | .zero => (11, 13)
  | .succ l => let (a, b) := lvlHash lps l; (mixHash 17 a, mixB 19 b)
  | .max l m =>
    let (a, b) := lvlHash lps l; let (c, d) := lvlHash lps m
    (mixHash 23 (mixHash a c), mixB 29 (mixB b d))
  | .imax l m =>
    let (a, b) := lvlHash lps l; let (c, d) := lvlHash lps m
    (mixHash 31 (mixHash a c), mixB 37 (mixB b d))
  | .param n =>
    let i := ((lps.findIdx? (· == n)).getD 9999).toUInt64
    (mixHash 41 i, mixB 43 i)
  | .mvar _ => (47, 53)

structure Key where
  e : Expr
  d : Nat

instance : BEq Key := ⟨fun x y => x.d == y.d && x.e.equal y.e⟩
instance : Hashable Key := ⟨fun x => mixHash x.e.hash (hash x.d)⟩

structure St where
  consts : Array Name := #[]
  cmap : Std.HashMap Name Nat := {}
  vars : Array Nat := #[]
  vmap : Std.HashMap Nat Nat := {}
  memo : Std.HashMap Key H4 := {}
  size : Nat := 0

abbrev SkM := StateM St

def constIdx (n : Name) : SkM UInt64 := do
  let s ← get
  match s.cmap[n]? with
  | some i => return i.toUInt64
  | none =>
    let i := s.consts.size
    set { s with consts := s.consts.push n, cmap := s.cmap.insert n i }
    return i.toUInt64

def varIdx (k : Nat) : SkM UInt64 := do
  let s ← get
  match s.vmap[k]? with
  | some i => return i.toUInt64
  | none =>
    let i := s.vars.size
    set { s with vars := s.vars.push k, vmap := s.vmap.insert k i }
    return i.toUInt64

def biCode : BinderInfo → UInt64
  | .default => 1
  | .implicit => 2
  | .strictImplicit => 3
  | .instImplicit => 4

partial def go (lps : Array Name) (e : Expr) (depth : Nat) : SkM H4 := do
  match e with
  | .mdata _ b => go lps b depth
  | .bvar i =>
    if i < depth then
      return H4.leaf 2 i.toUInt64 i.toUInt64
    else
      let j ← varIdx (i - depth)
      return H4.leaf 3 j j
  | .sort l =>
    let (a, b) := lvlHash lps l.normalize
    let z := if l.normalize.isZero then 0 else 1          -- the loose half keeps only Prop against Sort
    return H4.leaf2 5 a b z z
  | .const n ls =>
    let i ← constIdx n
    let mut a : UInt64 := i
    let mut b : UInt64 := i
    for l in ls do
      let (x, y) := lvlHash lps l.normalize
      a := mixHash a x
      b := mixB b y
    return H4.leaf2 7 a b i i
  | .lit (.natVal n) => let (a, b) := natHash n; return H4.leaf 11 a b
  | .lit (.strVal s) => let (a, b) := strHash s; return H4.leaf 13 a b
  | .fvar id => let h := hash id.name; return H4.leaf 17 h h
  | .mvar id => let h := hash id.name; return H4.leaf 19 h h
  | _ =>
    let key : Key := ⟨e, if e.looseBVarRange > depth then depth + 1 else 0⟩
    if let some h := (← get).memo[key]? then
      return h
    let h ← match e with
      | .app f a =>
        let hf ← go lps f depth
        let ha ← go lps a depth
        pure <| H4.tag 101 (hf.mix ha)
      | .lam _ t b bi =>
        let ht ← go lps t depth
        let hb ← go lps b (depth + 1)
        pure <| H4.tagBI (biCode bi) (H4.tag 103 (ht.mix hb))
      | .forallE _ t b bi =>
        let ht ← go lps t depth
        let hb ← go lps b (depth + 1)
        pure <| H4.tagBI (biCode bi) (H4.tag 107 (ht.mix hb))
      | .letE _ t v b _ =>
        let ht ← go lps t depth
        let hv ← go lps v depth
        let hb ← go lps b (depth + 1)
        pure <| H4.tag 109 ((ht.mix hv).mix hb)
      | .proj s i b =>
        let j ← constIdx s
        let hb ← go lps b depth
        pure <| H4.tag 113 ((H4.leaf 127 j i.toUInt64).mix hb)
      | _ => pure (H4.leaf 131 0 0)
    modify fun s => { s with memo := s.memo.insert key h, size := s.size + 1 }
    return h

structure Skel where
  h : H4
  consts : Array Name
  vars : Array Nat
  size : Nat

def skel (lps : Array Name) (e : Expr) : Skel :=
  let (h, st) := (go lps e 0).run {}
  ⟨h, st.consts, st.vars, st.size⟩

/-! ## JSON -/

def nameJ (n : Name) : Json := Json.str (n.toString (escape := true))

def Skel.json (s : Skel) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("d", Json.str s.h.kept), ("d0", Json.str s.h.erased),
               ("c", Json.arr (s.consts.map nameJ)), ("n", toJson s.size)] ++ extra)

/-- An argument of an application, in a context of `n` peeled binders (positions outermost first). -/
def argDesc (n : Nat) (a : Expr) : String :=
  match a.consumeMData with
  | .bvar i => s!"v{n - 1 - i}"
  | a' =>
    match a'.getAppFn with
    | .const c _ => (if a'.hasLooseBVars then "a:" else "k:") ++ c.toString (escape := true)
    | _ => if a'.hasLooseBVars then "o" else "c"

/-- A side: head, argument descriptors, skeleton with outside variables by first occurrence. -/
def sideJson (lps : Array Name) (n : Nat) (e : Expr) : Json :=
  let e := e.consumeMData
  let s := skel lps e
  let head : Json := match e.getAppFn with
    | .const c _ => nameJ c
    | .bvar i => Json.str s!"v{n - 1 - i}"
    | _ => Json.null
  let shape : String := match e.getAppFn with
    | .const .. => "const"
    | .bvar .. => "var"
    | .lam .. => "lam"
    | .forallE .. => "forall"
    | .sort .. => "sort"
    | .lit .. => "lit"
    | .proj .. => "proj"
    | .letE .. => "let"
    | _ => "other"
  s.json [("head", head), ("shape", Json.str shape),
          ("args", Json.arr (e.getAppArgs.map fun a => Json.str (argDesc n a))),
          ("v", Json.arr (s.vars.map fun k => toJson (n - 1 - k)))]

structure Binder where
  name : Name
  type : Expr
  bi : BinderInfo
  dep : Bool
  deriving Inhabited

partial def peelForalls (e : Expr) (acc : Array Binder := #[]) : Array Binder × Expr :=
  match e with
  | .mdata _ b => peelForalls b acc
  | .forallE n t b bi => peelForalls b (acc.push ⟨n, t, bi, b.hasLooseBVar 0⟩)
  | _ => (acc, e)

partial def peelLambdas (e : Expr) (n : Nat := 0) : Nat × Expr :=
  match e with
  | .mdata _ b => peelLambdas b n
  | .lam _ _ b _ => peelLambdas b (n + 1)
  | _ => (n, e)

def closeForalls (bs : Array Binder) (body : Expr) : Expr :=
  bs.foldr (fun b acc => .forallE b.name b.type acc b.bi) body

def arrow (a b : Expr) : Expr := .forallE `a a (b.liftLooseBVars 0 1) .default

def biChar : BinderInfo → Char
  | .default => 'd'
  | .implicit => 'i'
  | .strictImplicit => 's'
  | .instImplicit => 'c'

/-- `(A → B) ∧ (B → A)` -/
def andConverse? (c : Expr) : Option (Expr × Expr) :=
  if c.isAppOfArity ``And 2 then
    match c.getArg! 0, c.getArg! 1 with
    | .forallE _ a b _, .forallE _ b' a' _ =>
      if !b.hasLooseBVar 0 && !a'.hasLooseBVar 0 then
        let b0 := b.lowerLooseBVars 1 1
        let a0 := a'.lowerLooseBVars 1 1
        if b0.equal b' && a0.equal a then some (a, b') else none
      else none
    | _, _ => none
  else none

/-- The statement read as an equivalence, with the statements derived from it (flip, halves, converse). -/
def statementJson (lps : Array Name) (ty : Expr) (props : Array Bool) : List (String × Json) := Id.run do
  let (bs, c) := peelForalls ty
  let c := c.consumeMData
  let n := bs.size
  let isHyp (j : Nat) : Bool := props.getD j (!(bs[j]!).dep) && (bs[j]!).bi != .instImplicit
  let mut hyps : Array Json := #[]
  for j in [0:n] do
    if isHyp j then
      let b := bs[j]!
      let (inner, core) := peelForalls b.type
      let s := sideJson lps j b.type
      let headCore : Json := match core.consumeMData.getAppFn with
        | .const k _ => nameJ k
        | _ => Json.null
      hyps := hyps.push (s.mergeObj (Json.mkObj [("pos", toJson j), ("dep", toJson b.dep),
        ("inner_binders", toJson inner.size), ("core_head", headCore)]))
  let side := sideJson lps n
  let closed (e : Expr) : Json := (skel lps (closeForalls bs e)).json
  let mut concl : List (String × Json) := [("self", side c)]
  let mut derived : List (String × Json) := []
  if c.isAppOfArity ``Iff 2 then
    let a := c.getArg! 0; let b := c.getArg! 1
    concl := [("kind", Json.str "iff"), ("lhs", side a), ("rhs", side b)] ++ concl
    derived := [("flip", closed (mkApp2 c.getAppFn b a)), ("mp", closed (arrow a b)), ("mpr", closed (arrow b a))]
  else if c.isAppOfArity ``Eq 3 then
    let t := c.getArg! 0; let a := c.getArg! 1; let b := c.getArg! 2
    concl := [("kind", Json.str "eq"), ("lhs", side a), ("rhs", side b), ("ety", side t)] ++ concl
    derived := [("flip", closed (mkApp3 c.getAppFn t b a))]
  else if c.isAppOfArity ``HEq 4 then
    concl := [("kind", Json.str "heq"), ("lhs", side (c.getArg! 1)), ("rhs", side (c.getArg! 3))] ++ concl
  else if let some (a, b) := andConverse? c then
    concl := [("kind", Json.str "and_conv"), ("lhs", side a), ("rhs", side b)] ++ concl
    derived := [("as_iff", closed (mkApp2 (mkConst ``Iff) a b)), ("as_iff_flip", closed (mkApp2 (mkConst ``Iff) b a)),
                ("mp", closed (arrow a b)), ("mpr", closed (arrow b a))]
  else
    concl := [("kind", Json.str "other")] ++ concl
  -- a trailing non-dependent hypothesis: the converse statement, and the pair read as an iff
  if n > 0 then
    let last := bs[n - 1]!
    if isHyp (n - 1) && !last.dep then
      let front := bs.extract 0 (n - 1)
      let c' := c.lowerLooseBVars 1 1
      let h := last.type
      derived := derived ++ [
        ("conv", (skel lps (closeForalls front (arrow c' h))).json),
        ("as_iff", (skel lps (closeForalls front (mkApp2 (mkConst ``Iff) h c'))).json),
        ("as_iff_flip", (skel lps (closeForalls front (mkApp2 (mkConst ``Iff) c' h))).json)]
      concl := concl ++ [("last_hyp", sideJson lps (n - 1) h), ("concl_lowered", sideJson lps (n - 1) c')]
  let res : String := match c with
    | .sort l => if l.normalize.isZero then "Prop" else "Sort"
    | _ => "other"
  return [("binders", Json.str (String.ofList (bs.toList.map (biChar ·.bi)))),
          ("bdep", Json.str (String.ofList (bs.toList.map fun b => if b.dep then '1' else '0'))),
          ("bprop", Json.str (String.ofList ((List.range n).map fun j => if props.getD j false then '1' else '0'))),
          ("bprop_known", toJson (props.size == n)),
          ("result", Json.str res),
          ("concl", Json.mkObj concl), ("hyps", Json.arr hyps), ("derived", Json.mkObj derived)]

/-! ## reading a module -/

def runMeta (env : Environment) (x : MetaM α) : IO (Option α) := do
  let ctx : Core.Context := { fileName := "<dump>", fileMap := default, maxHeartbeats := 2000000000 }
  try
    let (a, _) ← (x.run' {} {}).toIO ctx { env := env }
    return some a
  catch _ => return none

def binderProps (ty : Expr) : MetaM (Array Bool × Bool) := do
  let ps ← Meta.forallTelescope ty fun xs _ => xs.mapM fun x => do Meta.isProp (← Meta.inferType x)
  let p ← Meta.isProp ty
  return (ps, p)

def auxSuffixes : List String :=
  ["rec", "recOn", "casesOn", "below", "brecOn", "binductionOn", "ibelow", "noConfusion", "noConfusionType",
   "sizeOf_spec", "injEq", "inj", "ctorIdx", "toCtorIdx", "ofNat", "ctorElim", "ctorElimType", "elim",
   "induct", "induct_unfolding", "fun_cases", "fun_cases_unfolding", "mutual_induct", "congr_simp", "hcongr",
   "eq_def", "eq_unfold", "inst", "ndrec", "ndrecOn"]

def isAuxName (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  let u := privateToUserName n
  u.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n ||
  (match ci with | .recInfo _ => true | _ => false) ||
  (match u with
   | .str p s => !p.isAnonymous && env.contains (if isPrivateName n then n.getPrefix else p) &&
       (auxSuffixes.contains s || (s.startsWith "sizeOf_spec") || (s.startsWith "hcongr_") ||
        (s.startsWith "ctorElim") || (s.startsWith "noConfusion"))
   | _ => false)

def nameAuxOnly (n : Name) : Bool := (privateToUserName n).isInternalDetail

/-- The user declaration an auxiliary belongs to: the nearest prefix that is a constant and no auxiliary. -/
partial def parentOf (env : Environment) (n : Name) : Option Name :=
  let rec loop (p : Name) : Option Name :=
    if p.isAnonymous then none
    else
      let cands := if isPrivateName p then [p, privateToUserName p] else [p]
      match cands.find? (fun q => !q.isAnonymous && env.contains q && !nameAuxOnly q) with
      | some q => some q
      | none => loop p.getPrefix
  loop n.getPrefix

def rangeJson (env : Environment) (n : Name) : Json :=
  match (declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n) with
  | some r => Json.arr #[toJson r.range.pos.line, toJson r.range.endPos.line,
                         toJson r.selectionRange.pos.line, toJson r.range.pos.column, toJson r.range.endPos.column]
  | none => Json.null

def constJson (env : Environment) (modName : Name) (ci : ConstantInfo) : IO Json := do
  let n := ci.name
  let lps := ci.levelParams.toArray
  let tsk := skel lps ci.type
  let value? : Option Expr := match ci with
    | .defnInfo v => some v.value
    | .thmInfo v => some v.value
    | .opaqueInfo v => some v.value
    | _ => none
  let red := match getReducibilityStatusCore env n with
    | .reducible => "reducible"
    | .irreducible => "irreducible"
    | .implicitReducible => "implicit_reducible"
    | .instanceReducible => "instance_reducible"
    | .semireducible => "semireducible"
  let isInst := Meta.isInstanceCore env n
  let kind : String := match ci with
    | .axiomInfo _ => "axiom"
    | .defnInfo v => if isInst then "instance" else if v.hints.isAbbrev || red == "reducible" then "abbrev" else "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quot"
    | .inductInfo _ => if isStructure env n then "structure" else "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let range := rangeJson env n
  -- no source range of its own: generated (matcher splitters, `ofNat_ctorIdx`, derive handlers' helpers …)
  let aux := isAuxName env n ci || (range.isNull && !(ci matches .ctorInfo _))
  let projInfo := Environment.getProjectionFnInfo? env n
  let parent : Option Name := match ci with
    | .ctorInfo v => some v.induct
    | .recInfo _ => some n.getPrefix
    | _ => match projInfo with
      | some pi => some pi.ctorName.getPrefix
      | none => if aux then parentOf env n else none
  let doc ← findDocString? env n (includeBuiltin := false)
  let mut fields : List (String × Json) := [
    ("name", nameJ n), ("module", nameJ modName), ("kind", Json.str kind), ("reducibility", Json.str red),
    ("private", toJson (isPrivateName n)), ("auxiliary", toJson aux),
    ("parent", match parent with | some p => nameJ p | none => Json.null),
    ("projection", toJson projInfo.isSome),
    ("range", range), ("doc", toJson doc.isSome), ("levels", toJson lps.size),
    ("unsafe", toJson ci.isUnsafe), ("partial", toJson ci.isPartial),
    ("type", tsk.json)]
  if let some v := value? then
    let vsk := skel lps v
    fields := fields ++ [("value", vsk.json),
      ("sorry", toJson (tsk.consts.contains ``sorryAx || vsk.consts.contains ``sorryAx))]
  else
    fields := fields ++ [("sorry", toJson (tsk.consts.contains ``sorryAx))]
  -- statements and signatures
  let needShape := match ci with
    | .thmInfo _ | .defnInfo _ | .axiomInfo _ | .opaqueInfo _ => true
    | _ => false
  if needShape then
    let pr ← runMeta env (binderProps ci.type)
    let (props, isProp) := pr.getD (#[], match ci with | .thmInfo _ => true | _ => false)
    fields := fields ++ [("type_is_prop", toJson isProp)] ++ statementJson lps ci.type props
  else
    let (bs, c) := peelForalls ci.type
    let res : String := match c.consumeMData with
      | .sort l => if l.normalize.isZero then "Prop" else "Sort"
      | _ => "other"
    fields := fields ++ [("binders", Json.str (String.ofList (bs.toList.map (biChar ·.bi)))), ("result", Json.str res)]
  match ci with
  | .defnInfo v =>
    let (m, body) := peelLambdas v.value
    fields := fields ++ [("body", (sideJson lps m body).mergeObj (Json.mkObj [("params", toJson m)]))]
  | .inductInfo v =>
    let ctors ← v.ctors.toArray.mapM fun c => do
      match env.find? c with
      | some cc =>
        let s := skel lps cc.type
        let nf := match cc with | .ctorInfo x => x.numFields | _ => 0
        let label := match c with | .str _ l => l | _ => ""
        pure (s.json [("name", nameJ c), ("label", Json.str label), ("fields", toJson nf)])
      | none => pure (Json.mkObj [("name", nameJ c)])
    fields := fields ++ [("params", toJson v.numParams), ("indices", toJson v.numIndices),
      ("all", Json.arr (v.all.toArray.map nameJ)), ("ctors", Json.arr ctors),
      ("recursive", toJson v.isRec), ("class", toJson (isClass env n)),
      ("struct_fields", if isStructure env n then Json.arr ((getStructureFields env n).map nameJ) else Json.null)]
  | .ctorInfo v =>
    fields := fields ++ [("induct", nameJ v.induct), ("cidx", toJson v.cidx), ("fields", toJson v.numFields)]
  | _ => pure ()
  return Json.mkObj fields

def writeModule (env : Environment) (modName : Name) (out : System.FilePath) : IO Nat := do
  let some idx := env.getModuleIdx? modName | throw <| IO.userError s!"module {modName} is not in the environment"
  let md := env.header.moduleData[idx.toNat]!
  let mut rows : Array (String × String) := #[]
  for ci in md.constants do
    let j ← constJson env modName ci
    rows := rows.push (ci.name.toString (escape := true), j.compress)
  let sorted := rows.qsort (fun a b => a.1 < b.1)
  if let some dir := out.parent then IO.FS.createDirAll dir
  let tmp := out.withExtension "tmp"
  let h ← IO.FS.Handle.mk tmp .write
  for (_, line) in sorted do
    h.putStrLn line
  h.flush
  IO.FS.rename tmp out
  return sorted.size

unsafe def runList (list : System.FilePath) : IO UInt32 := do
  let lines := (← IO.FS.lines list).filter (!·.isEmpty)
  let items := lines.map fun l =>
    match l.splitOn "\t" with
    | [m, o] => ((m.splitOn "/").foldl (fun n c => Name.str n c) Name.anonymous, (o : System.FilePath))
    | _ => (Name.anonymous, ("" : System.FilePath))
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← try
      importModules (items.map fun (m, _) => { module := m }) {} (trustLevel := 1024) (leakEnv := true) (loadExts := true)
    catch e =>
      IO.eprintln s!"IMPORT_FAILED {e}"
      return 3
  for (m, o) in items do
    let k ← writeModule env m o
    IO.println s!"{m}\t{k}"
  return 0

def names (files : List String) : IO UInt32 := do
  for f in files do
    let (md, _) ← readModuleData f
    let j := Json.mkObj [("olean", Json.str f),
      ("imports", Json.arr (md.imports.map fun i => Json.str ("/".intercalate (i.module.components.map fun c =>
        match c with | .str _ s => s | .num _ k => toString k | .anonymous => "")))),
      ("consts", Json.arr (md.constNames.map nameJ))]
    IO.println j.compress
  return 0

end Dump

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "names" :: files => Dump.names files
  | ["run", list] => Dump.runList list
  | _ =>
    IO.eprintln "usage: dump names OLEAN... | dump run LIST"
    return 2
