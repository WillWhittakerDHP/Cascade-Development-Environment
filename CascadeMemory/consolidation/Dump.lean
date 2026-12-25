/-
The finder's reader (CE-36): elaborated declarations of compiled modules, one JSON line per constant.

    dump names OLEAN...            one line per file: its module's constant names and direct imports (no import)
    dump run LIST [POPULATION]     LIST has lines `Module/Path<TAB>output.jsonl`; the modules are imported together
                                   (one `importModules`, extensions loaded) and each module's own constants are
                                   written, sorted by name.  Exit 3 when the import fails (e.g. two modules of the
                                   list declare one name): the driver then splits the list.  Beside each `output.jsonl`,
                                   `output.attr` the attributes the module attaches to declarations of other modules, and
                                   `output.ext` holds the row (`externalJson`) of every constant of another module
                                   that the module's rows name; the driver keeps those outside the population for
                                   `externals.jsonl`.  POPULATION is accepted and ignored.

Nothing is elaborated and no name or text is interpreted: every structural field is read off `Expr`.  Who owns a
declaration (facts, version 2) is read from Lean's own records and from declaration ranges; a name never decides
it alone (see `ownOf`).

A *skeleton* of an expression is the expression with every constant replaced by its index in first-occurrence
order (the ordered constant list is kept beside the digest), binder names and `mdata` erased, universe levels
normalized with parameters by position, bound variables by de Bruijn index, and variables bound outside the
expression (the binders a side was peeled from) by first-occurrence index.  `d` is exact; `d0` is loose: binder
info and universe levels erased (only `Prop` against any other sort is kept).  Digests are 128 bits (two
independent 64-bit mixes).

A row that names an abbreviation of Cascade's has, beside its digests, the field `unfolded`: the same skeletons
taken after the abbreviations are written out (`Abbrevs`).  Nothing else in the row, nor its `.ext`, reads it.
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

/-- Which literals are references: names of constants (`isK`), names of namespaces (`isNs`); none by default. -/
structure Recog where
  isK : Name → Bool := fun _ => false
  isNs : Name → Bool := fun _ => false

/-- The modules a module sees: itself and its imports, transitively, by index. -/
partial def closureOf (env : Environment) (i : Nat) : ByteArray := Id.run do
  let n := env.header.moduleData.size
  let mut seen := ByteArray.mk (Array.replicate n 0)
  let mut todo := #[i]
  while !todo.isEmpty do
    let k := todo.back!
    todo := todo.pop
    if k < n && seen.get! k == 0 then
      seen := seen.set! k 1
      for imp in env.header.moduleData[k]!.imports do
        if let some j := env.getModuleIdx? imp.module then todo := todo.push j.toNat
  return seen

/-- For each namespace, the modules whose declarations register it (Lean registers every prefix of a declared
name as a namespace): what makes a namespace visible to a module. -/
def namespaceModules (env : Environment) : Std.HashMap Name (Array Nat) := Id.run do
  let mut m : Std.HashMap Name (Array Nat) := {}
  for i in [0:env.header.moduleData.size] do
    for c in env.header.moduleData[i]!.constNames do
      let mut p := (privateToUserName c).getPrefix
      while !p.isAnonymous do
        let a := m.getD p #[]
        if a.back? != some i then m := m.insert p (a.push i)
        p := p.getPrefix
  return m

/-- What a module's literals may refer to: the constants and namespaces it sees, never what else was imported
beside it (a row must not depend on how modules are grouped for reading). -/
def Recog.ofModule (env : Environment) (nsMods : Thunk (Std.HashMap Name (Array Nat))) (i : Nat) : Recog :=
  let vis := closureOf env i
  let sees (k : Nat) : Bool := k < vis.size && vis.get! k != 0
  { isK := fun n => match env.getModuleIdxFor? n with
      | some k => sees k.toNat
      | none => false
    isNs := fun n => env.isNamespace n && (nsMods.get.getD n #[]).any sees }

structure Key where
  e : Expr
  d : Nat
  plain : Bool := false

instance : BEq Key := ⟨fun x y => x.d == y.d && x.plain == y.plain && x.e.equal y.e⟩
instance : Hashable Key := ⟨fun x => mixHash x.e.hash (hash (2 * x.d + if x.plain then 1 else 0))⟩

structure St where
  consts : Array Name := #[]
  cmap : Std.HashMap Name Nat := {}
  vars : Array Nat := #[]
  vmap : Std.HashMap Nat Nat := {}
  memo : Std.HashMap Key H4 := {}
  size : Nat := 0
  /-- Name literals that name a constant (`isK`), in first-occurrence order, kept apart from `consts`. -/
  lits : Array Name := #[]
  lmap : Std.HashMap Name Nat := {}
  /-- String literals whose text is exactly a constant's full name (a derived `Repr` prints its constructors so). -/
  strs : Array Name := #[]
  smap : Std.HashMap Name Nat := {}
  /-- Name literals that name a namespace and no constant, as a quotation's `Syntax.Preresolved.namespace` (the
  current and the opened namespaces); a name literal written by hand that names a namespace stays verbatim. -/
  nss : Array Name := #[]
  nsmap : Std.HashMap Name Nat := {}
  rc : Recog := {}
  /-- Inside a name literal that names no constant: its parts are hashed as they are. -/
  plain : Nat := 0

abbrev SkM := StateM St

def pushIdx (sel : St → Array Name × Std.HashMap Name Nat) (put : St → Array Name → Std.HashMap Name Nat → St)
    (n : Name) : SkM UInt64 := do
  let s ← get
  let (arr, m) := sel s
  match m[n]? with
  | some i => return i.toUInt64
  | none =>
    let i := arr.size
    set (put s (arr.push n) (m.insert n i))
    return i.toUInt64

def strIdx (n : Name) : SkM UInt64 :=
  pushIdx (fun s => (s.strs, s.smap)) (fun s a m => { s with strs := a, smap := m }) n

def nsIdx (n : Name) : SkM UInt64 :=
  pushIdx (fun s => (s.nss, s.nsmap)) (fun s a m => { s with nss := a, nsmap := m }) n

/-- The constant a string literal names, when its text is exactly that constant's full name. -/
def strConst? (rc : Recog) (s : String) : Option Name :=
  if s.isEmpty then none else
  let n := s.toName
  if !n.isAnonymous && rc.isK n && (n.toString (escape := false) == s || n.toString == s) then some n else none

def litIdx (n : Name) : SkM UInt64 := do
  let s ← get
  match s.lmap[n]? with
  | some i => return i.toUInt64
  | none =>
    let i := s.lits.size
    set { s with lits := s.lits.push n, lmap := s.lmap.insert n i }
    return i.toUInt64

def strLit? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal k) => some k
  | e' => if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).consumeMData with
      | .lit (.natVal k) => some k
      | _ => none
    else none

/-- A `Name` written as a literal (`Lean.Name.mkStr p "s"`, `mkNum`, `mkStr1`…`mkStr8`, `str`, `num`,
`mkSimple`, `anonymous`): how a syntax kind's name, or a declaration's name in a quotation, is held in a value. -/
partial def nameLit? (e : Expr) : Option Name :=
  let e := e.consumeMData
  if e.isConstOf ``Lean.Name.anonymous then some .anonymous else
  match e.getAppFn with
  | .const f _ =>
    let args := e.getAppArgs
    if (f == ``Lean.Name.mkStr || f == ``Lean.Name.str) && args.size == 2 then do
      let p ← nameLit? args[0]!
      return .str p (← strLit? args[1]!)
    else if (f == ``Lean.Name.mkNum || f == ``Lean.Name.num) && args.size == 2 then do
      let p ← nameLit? args[0]!
      return .num p (← natLit? args[1]!)
    else if f == ``Lean.Name.mkSimple && args.size == 1 then do
      return .str .anonymous (← strLit? args[0]!)
    else if [``Lean.Name.mkStr1, ``Lean.Name.mkStr2, ``Lean.Name.mkStr3, ``Lean.Name.mkStr4, ``Lean.Name.mkStr5,
             ``Lean.Name.mkStr6, ``Lean.Name.mkStr7, ``Lean.Name.mkStr8].contains f && args.size ≥ 1 then
      args.foldlM (fun n a => return .str n (← strLit? a)) Name.anonymous
    else none
  | _ => none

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
  | .lit (.strVal s) =>
    let st0 ← get
    if st0.plain == 0 then
      if let some n := strConst? st0.rc s then
        -- a printed name of a constant (derived `Repr`): a reference, by its index among such strings
        let i ← strIdx n
        return H4.leaf 21 i i
    let (a, b) := strHash s; return H4.leaf 13 a b
  | .fvar id => let h := hash id.name; return H4.leaf 17 h h
  | .mvar id => let h := hash id.name; return H4.leaf 19 h h
  | _ =>
    let st0 ← get
    if st0.plain == 0 && e.isAppOfArity ``Lean.Syntax.Preresolved.namespace 1 then
      -- a quotation's preresolved namespace (the current and the opened ones, written by `namespace` and `open`):
      -- a reference to the namespace, when it names no constant (else `nl`) and the module sees the namespace
      if let some nm := nameLit? e.appArg! then
        if !st0.rc.isK nm && st0.rc.isNs nm then
          let i ← nsIdx nm
          let hf ← go lps e.appFn! depth
          return H4.tag 101 (hf.mix (H4.leaf 23 i i))
    if st0.plain == 0 then
      if let some nm := nameLit? e then
        if st0.rc.isK nm then
          -- a reference written as a name: by its index among such references, as a constant is by its index
          -- (the literal's builders, `Name.mkStr4` or `mkStr6`, are not visited: only the reference remains)
          let i ← litIdx nm
          return H4.leaf 15 i i
        else
          modify fun s => { s with plain := s.plain + 1 }
          let h ← go lps e depth
          modify fun s => { s with plain := s.plain - 1 }
          return h
    let key : Key := ⟨e, if e.looseBVarRange > depth then depth + 1 else 0, st0.plain > 0⟩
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
  lits : Array Name := #[]
  strs : Array Name := #[]
  nss : Array Name := #[]

/-- `rc`: which literals are references (`Recog.ofModule`); none by default. -/
def skel (lps : Array Name) (e : Expr) (rc : Recog := {}) : Skel :=
  let (h, st) := (go lps e 0).run { rc }
  ⟨h, st.consts, st.vars, st.size, st.lits, st.strs, st.nss⟩

/-- Every constant a skeleton names: its constants, name literals and printed names. -/
def Skel.refs (s : Skel) : Array Name := s.consts ++ s.lits ++ s.strs

/-! ## JSON -/

def nameJ (n : Name) : Json := Json.str (n.toString (escape := true))

def Skel.json (s : Skel) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("d", Json.str s.h.kept), ("d0", Json.str s.h.erased),
               ("c", Json.arr (s.consts.map nameJ)), ("n", toJson s.size)] ++
              (if s.lits.isEmpty then [] else [("nl", Json.arr (s.lits.map nameJ))]) ++
              (if s.strs.isEmpty then [] else [("sl", Json.arr (s.strs.map nameJ))]) ++
              (if s.nss.isEmpty then [] else [("ns", Json.arr (s.nss.map nameJ))]) ++ extra)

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

def nameAuxOnly (n : Name) : Bool := (privateToUserName n).isInternalDetail

/-- The nearest prefix of `n` that is a constant and carries no internal name. -/
partial def parentOf (env : Environment) (n : Name) : Option Name :=
  let rec loop (p : Name) : Option Name :=
    if p.isAnonymous then none
    else
      let cands := if isPrivateName p then [p, privateToUserName p] else [p]
      match cands.find? (fun q => !q.isAnonymous && env.contains q && !nameAuxOnly q) with
      | some q => some q
      | none => loop p.getPrefix
  loop n.getPrefix

/-! ## facts, version 2: ownership

`own.kind` is `generated` when Lean itself records that the constant is a component of another declaration
(a constructor, a recursor, an auxiliary recursor, `noConfusion`, a projection, a matcher, a reserved name such
as an equation or injectivity theorem, `ctorIdx`, a parent projection), or when the source says so: its
declaration range lies inside another declaration's range (a derived instance, a `where` or `let rec`
definition, a structure field).  Two weaker observations rest on the name: Lean's internal-detail names
(`_…`, `match_n`, `proof_n`, `eq_n`) and the components Lean derives eagerly from an inductive type or one of
its constructors (`Lean.isAutoDeclOrPrivate_Internal`'s tables: `sizeOf_spec`, `ctorElim`, `below`, …).  These
establish `generated` only for a constant that has no declaration range of its own or whose range lies inside
its parent: a declaration somebody wrote under such a name has an independent range, and is `authored`.
Everything else with a range is `authored`; a constant with no range and no record is `ambiguous`. -/

structure Rg where
  sl : Nat
  sc : Nat
  el : Nat
  ec : Nat
  deriving Inhabited, BEq

def Rg.startLe (a b : Rg) : Bool := a.sl < b.sl || (a.sl == b.sl && a.sc ≤ b.sc)
def Rg.endLe (a b : Rg) : Bool := a.el < b.el || (a.el == b.el && a.ec ≤ b.ec)
/-- `a` lies inside `b`, and is not all of it. -/
def Rg.inside (a b : Rg) : Bool := b.startLe a && a.endLe b && !(a == b)

def declRanges? (env : Environment) (n : Name) : Option DeclarationRanges :=
  declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n

def rgOf? (env : Environment) (n : Name) : Option Rg :=
  (declRanges? env n).map fun r => ⟨r.range.pos.line, r.range.pos.column, r.range.endPos.line, r.range.endPos.column⟩

/-- For the constants of one module that have a range: the constant whose range most narrowly contains it. -/
def enclosers (env : Environment) (names : Array Name) : Std.HashMap Name Name := Id.run do
  let mut rows : Array (Name × Rg) := #[]
  for n in names do
    if let some r := rgOf? env n then rows := rows.push (n, r)
  -- by start, then the wider range first, then by name: a container precedes what it contains
  let lt (x y : Name × Rg) : Bool :=
    if x.2.sl != y.2.sl then x.2.sl < y.2.sl
    else if x.2.sc != y.2.sc then x.2.sc < y.2.sc
    else if x.2.el != y.2.el then x.2.el > y.2.el
    else if x.2.ec != y.2.ec then x.2.ec > y.2.ec
    else x.1.toString < y.1.toString
  let sorted := rows.qsort lt
  let mut out : Std.HashMap Name Name := {}
  let mut stack : Array (Name × Rg) := #[]
  for (n, r) in sorted do
    while !stack.isEmpty && !(r.inside stack.back!.2 || r == stack.back!.2) do
      stack := stack.pop
    -- the innermost range that strictly contains this one (constants sharing a range do not own one another)
    let mut k := stack.size
    let mut found : Option Name := none
    while k > 0 do
      k := k - 1
      if r.inside stack[k]!.2 then
        found := some stack[k]!.1
        break
    if let some p := found then out := out.insert n p
    stack := stack.push (n, r)
  return out

/-- Components Lean derives from an inductive type or a constructor as soon as it is declared, by the names
Lean itself gives them (`Lean.isAutoDeclOrPrivate_Internal`).  Returns the scheme and the parent. -/
def autoScheme? (env : Environment) (n : Name) : Option (String × Name) :=
  match privateToUserName n with
  | .str p s =>
    let p := if env.contains p then p else if isPrivateName n then n.getPrefix else p
    match env.find? p with
    | some (.ctorInfo _) =>
      if ["injEq", "inj", "sizeOf_spec", "elim", "noConfusion", "hinj"].contains s then some (s, p) else none
    | some (.inductInfo _) =>
      if ["casesOn", "recOn", "brecOn", "below", "ndrec", "ndrecOn", "noConfusionType", "noConfusion", "ofNat",
          "toCtorIdx", "ctorIdx", "ctorElim", "ctorElimType", "binductionOn", "ibelow"].contains s
         || s.startsWith "brecOn_" || s.startsWith "below_" || s.startsWith "rec_" then some (s, p) else none
    | _ => none
  | _ => none

structure Own where
  kind : String
  parent : Option Name
  by_ : Array String
  rangeIndependent : Option Bool

def Own.json (o : Own) : Json :=
  Json.mkObj [("kind", Json.str o.kind),
    ("parent", match o.parent with | some p => Json.str (p.toString (escape := true)) | none => Json.null),
    ("by", Json.arr (o.by_.map Json.str)),
    ("range_independent", match o.rangeIndependent with | some b => toJson b | none => Json.null)]

def ownOf (env : Environment) (encl : Std.HashMap Name Name) (ci : ConstantInfo) : Own := Id.run do
  let n := ci.name
  let u := privateToUserName n
  let rg := rgOf? env n
  let encloser := encl[n]?
  -- what Lean records
  let mut strong : Array (String × Option Name) := #[]
  match ci with
  | .ctorInfo v => strong := strong.push ("constructor", some v.induct)
  | .recInfo v =>
    let p := n.getPrefix
    strong := strong.push ("recursor", if env.contains p then some p else v.all.head?)
  | _ => pure ()
  if isAuxRecursor env n then strong := strong.push ("aux_recursor", parentOf env n)
  if isNoConfusion env n then strong := strong.push ("no_confusion", parentOf env n)
  if let some pi := env.getProjectionFnInfo? n then
    let owner := match env.find? pi.ctorName with
      | some (.ctorInfo c) => c.induct
      | _ => pi.ctorName.getPrefix
    strong := strong.push ("projection", some owner)
  if Meta.isMatcherCore env n then strong := strong.push ("matcher", parentOf env n)
  if (isCtorIdxCore? env n).isSome then strong := strong.push ("ctor_idx", some n.getPrefix)
  if isReservedName env n then strong := strong.push ("reserved_name", parentOf env n)
  match n with
  | .str p _ =>
    if isStructure env p && (getStructureParentInfo env p).any (·.projFn == n) then
      strong := strong.push ("parent_projection", some p)
  | _ => pure ()
  -- the parent a range is compared with: the recorded one, else the enclosing declaration, else the prefix
  let named := parentOf env n
  let recorded : Option Name := strong.findSome? (·.2)
  let within (p : Option Name) : Option Bool := do
    let r ← rg
    match p.bind (rgOf? env) with
    | some pr => some (r.inside pr || r == pr)
    | none => some false
  let independent (p : Option Name) : Option Bool :=
    match rg with
    | none => none
    | some _ => some (encloser.isNone && !(within p).getD false)
  if !strong.isEmpty then
    return ⟨"generated", recorded, strong.map (·.1), independent recorded⟩
  -- names Lean gives to what it generates: decisive only without an independent range
  let mut weak : Array String := #[]
  let mut weakParent : Option Name := none
  if let some (s, p) := autoScheme? env n then
    weak := weak.push ("lean_scheme:" ++ s)
    weakParent := some p
  if u.isInternalDetail then
    weak := weak.push "internal_name"
    if weakParent.isNone then weakParent := named
  if !weak.isEmpty then
    let p := weakParent <|> encloser
    match independent p with
    | some true => return ⟨"authored", none, #["independent_range"] ++ weak.map ("name:" ++ ·), some true⟩
    | some false => return ⟨"generated", p, weak.push "range_within_parent", some false⟩
    | none => return ⟨"generated", p, weak.push "no_range", none⟩
  -- no record and no such name: the source decides
  match rg, encloser with
  | some _, some p => return ⟨"generated", some p, #["range_within_parent"], some false⟩
  | some _, none => return ⟨"authored", none, #["independent_range"], some true⟩
  | none, _ =>
    return ⟨"ambiguous", named, if named.isSome then #["no_range", "prefix_constant"] else #["no_range"], none⟩

/-! ## facts, version 2: attributes, axioms, computability -/

/-- The attributes one module attaches, read from that module's own entries in the simp, instance and ext
extensions (what its `.olean` exports), never from the state of the environment the reader imported: an
attribute is a declaration's when the module that declares it attaches it, and is then in force wherever the
declaration is imported, whatever else is imported beside it.  `attribute [simp] X` in another module is that
module's addition, recorded under it (`elsewhere`), not an attribute of `X`. -/
structure OwnA where
  simp : Bool := false
  simpNs : Option Name := none
  inst : Option Nat := none
  instNs : Option Name := none
  ext : Bool := false
  extNs : Option Name := none
  deriving Inhabited

structure ModAttrs where
  own : Std.HashMap Name OwnA := {}
  /-- `(declaration, attribute, scope namespace, priority)` for declarations of other modules. -/
  elsewhere : Array (Name × String × Option Name × Option Nat) := #[]
  deriving Inhabited

def simpDecl? : Meta.SimpEntry → Option Name
  | .thm t => match t.origin with
    | .decl d .. => some d
    | _ => none
  | .toUnfold d => some d
  | .toUnfoldThms d _ => some d

def ModAttrs.read (env : Environment) (i : ModuleIdx) : ModAttrs := Id.run do
  let mine (d : Name) : Bool := env.getModuleIdxFor? d == some i
  let mut own : Std.HashMap Name OwnA := {}
  let mut other : Array (Name × String × Option Name × Option Nat) := #[]
  for e in Meta.simpExtension.ext.getModuleEntries env i do
    let (ns, x) := match e with
      | .global x => (none, x)
      | .scoped ns x => (some ns, x)
    if let some d := simpDecl? x then
      if mine d then
        let o := own.getD d {}
        own := own.insert d (if ns.isNone then { o with simp := true } else
          if o.simp then o else { o with simp := true, simpNs := ns })
      else other := other.push (d, "simp", ns, none)
  for e in Meta.instanceExtension.ext.getModuleEntries env i do
    let (ns, x) := match e with
      | .global x => (none, x)
      | .scoped ns x => (some ns, x)
    if let some d := x.globalName? then
      if mine d then
        let o := own.getD d {}
        own := own.insert d { o with inst := some x.priority, instNs := if ns.isNone then none else ns }
      else other := other.push (d, "instance", ns, some x.priority)
  for e in Meta.Ext.extExtension.ext.getModuleEntries env i do
    let (ns, x) := match e with
      | .global x => (none, x)
      | .scoped ns x => (some ns, x)
    let d := x.declName
    if mine d then
      let o := own.getD d {}
      own := own.insert d (if ns.isNone then { o with ext := true, extNs := none } else
        if o.ext then o else { o with ext := true, extNs := ns })
    else other := other.push (d, "ext", ns, some x.priority)
  return { own, elsewhere := other }

/-- The module attributes of every module asked about, read once each. -/
abbrev AttrCache := Std.HashMap Nat ModAttrs

def ownAttrs (env : Environment) (cache : AttrCache) (n : Name) : OwnA × AttrCache :=
  match env.getModuleIdxFor? n with
  | none => ({}, cache)
  | some i =>
    match cache[i.toNat]? with
    | some m => (m.own.getD n {}, cache)
    | none => let m := ModAttrs.read env i; (m.own.getD n {}, cache.insert i.toNat m)

def redStr (env : Environment) (n : Name) : String :=
  match getReducibilityStatusCore env n with
  | .reducible => "reducible"
  | .irreducible => "irreducible"
  | .implicitReducible => "implicit_reducible"
  | .instanceReducible => "instance_reducible"
  | .semireducible => "semireducible"

/-- `simp`, `instance` and `ext` are true for an attribute the declaring module attaches, in force wherever the
declaration is imported or (`scoped`, which then names the namespace per attribute) inside one namespace. -/
def OwnA.json (a : OwnA) (env : Environment) (n : Name) : Json := Id.run do
  let mut scopes : List (String × Json) := []
  if let some ns := a.simpNs then scopes := scopes ++ [("simp", nameJ ns)]
  if let some ns := a.instNs then scopes := scopes ++ [("instance", nameJ ns)]
  if let some ns := a.extNs then scopes := scopes ++ [("ext", nameJ ns)]
  let fields : List (String × Json) := [
    ("simp", toJson a.simp),
    ("instance", toJson a.inst.isSome),
    ("inst_prio", match a.inst with | some p => toJson p | none => Json.null),
    ("reducibility", Json.str (redStr env n)),
    ("ext", toJson a.ext)]
  return Json.mkObj (if scopes.isEmpty then fields else fields ++ [("scoped", Json.mkObj scopes)])

instance : MonadEnv (ReaderT Environment Id) where
  getEnv := read
  modifyEnv _ := pure ()

/-- The axioms a constant depends on, transitively, as `#print axioms` reports them.  Lean stores the answer for
every imported declaration (`collectAxioms` reads it), so nothing is walked twice. -/
def axiomsOf (env : Environment) (n : Name) : Array String :=
  let m : ReaderT Environment Id (Array Name) := collectAxioms n
  ((m.run env).map (·.toString (escape := true))).qsort (· < ·)

/-- `na` where there is nothing to run: a proof, a type former, a constructor or recursor, an axiom. -/
def compOf (env : Environment) (ci : ConstantInfo) (isProp : Bool) : String :=
  match ci with
  | .defnInfo _ | .opaqueInfo _ =>
    if isProp then "na" else if isNoncomputable env ci.name then "noncomputable" else "computable"
  | _ => "na"

def rangeJson (env : Environment) (n : Name) : Json :=
  match declRanges? env n with
  | some r => Json.arr #[toJson r.range.pos.line, toJson r.range.endPos.line,
                         toJson r.selectionRange.pos.line, toJson r.range.pos.column, toJson r.range.endPos.column]
  | none => Json.null

/-- `isInst`: the declaring module makes it an instance everywhere (`ownAttrs`; a `scoped` instance is a
definition here, and `attrs.scoped` says where it is one), whatever module is imported beside it. -/
def kindOf (env : Environment) (ci : ConstantInfo) (isInst : Bool) : String :=
  let n := ci.name
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo v =>
    if isInst then "instance"
    else if v.hints.isAbbrev || getReducibilityStatusCore env n == .reducible then "abbrev" else "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- The complete binder list of a type, outermost first: binder info and the binder type's skeleton, with the
earlier binders it mentions by position (`v`, in first-occurrence order). -/
def bindJson (lps : Array Name) (ty : Expr) : Json × Array Name := Id.run do
  let (bs, _) := peelForalls ty
  let mut out : Array Json := #[]
  let mut used : Array Name := #[]
  for j in [0:bs.size] do
    let b := bs[j]!
    let s := skel lps b.type
    used := used ++ s.consts
    out := out.push (Json.mkObj [("bi", Json.str (String.singleton (biChar b.bi))),
      ("t", Json.mkObj [("d", Json.str s.h.kept), ("c", Json.arr (s.consts.map nameJ)),
                        ("v", Json.arr (s.vars.map fun k => toJson (j - 1 - k)))])])
  return (Json.arr out, used)

/-! ## abbreviations written out

The second reading of a declaration, for proposing candidates only.  What is unfolded is a definition that

  * is `@[reducible]` (`abbrev` included), safe, and declared by a Cascade module, foundation or corpus: one whose
    root package Lean finds neither in its own library nor among the project's `.lake/packages`;
  * is not Lean's own (an auxiliary recursor, a matcher, a derived scheme, an internal name), nor a structure
    projection: these belong to another declaration, and nobody writes them out;
  * does not give an instance (its type does not end in a class): which instance is meant is not a manner of writing;
  * is not a structure written out (its body is not a structure's constructor): projections are not reduced here, so
    replacing `Setting.polar` by its record would only hide the name, never meet another way of writing it.

The definition is replaced wherever it occurs, applied or not, by its value (its own abbreviations first), and the
application is beta-reduced; an abbreviation left without arguments is also eta-reduced. -/
structure Abbrevs where
  env : Environment
  /-- Root packages that are not Cascade's. -/
  outside : Std.HashSet Name := {}
  /-- Each constant asked about: an abbreviation's value written out, and every abbreviation that took. -/
  known : IO.Ref (Std.HashMap Name (Option (Expr × Array Name)))

/-- The root packages of an environment that Lean finds in its own library or under `.lake/packages`. -/
def outsideRoots (env : Environment) (sysroot : System.FilePath) : IO (Std.HashSet Name) := do
  let sp ← searchPathRef.get
  let mut seen : Std.HashSet Name := {}
  let mut out : Std.HashSet Name := {}
  for m in env.header.moduleNames do
    let r := m.getRoot
    if seen.contains r then continue
    seen := seen.insert r
    let pkg := r.toString (escape := false)
    for dir in sp do
      if (← (dir / pkg).isDir) || (← (dir / (pkg ++ ".olean")).pathExists) then
        let cs := dir.components
        if (cs.zip cs.tail).contains (".lake", "packages") || sysroot.components.isPrefixOf cs then
          out := out.insert r
        break
  return out

def Abbrevs.new (env : Environment) (sysroot : System.FilePath) : IO Abbrevs := do
  return { env, outside := ← outsideRoots env sysroot, known := ← IO.mkRef {} }

/-- The definition, when it is one that is written out. -/
def Abbrevs.unfolds? (ab : Abbrevs) (n : Name) : Option DefinitionVal := do
  let env := ab.env
  let .defnInfo v ← env.find? n | none
  guard (v.safety == .safe && getReducibilityStatusCore env n == .reducible)
  let i ← env.getModuleIdxFor? n
  guard !(ab.outside.contains (← env.header.moduleNames[i.toNat]?).getRoot)
  guard !((env.getProjectionFnInfo? n).isSome || isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n
    || (isCtorIdxCore? env n).isSome || isReservedName env n || (autoScheme? env n).isSome || nameAuxOnly n)
  if let .const c _ := (peelForalls v.type).2.consumeMData.getAppFn then guard !(isClass env c)
  if let .const c _ := (peelLambdas v.value).2.consumeMData.getAppFn then
    if let some (.ctorInfo k) := env.find? c then guard !(isStructure env k.induct)
  return v

structure UnfoldSt where
  memo : Std.HashMap Key Expr := {}
  used : Array Name := #[]

abbrev UnfoldM := StateT UnfoldSt IO

/-- Every beta-redex reduced: a value applied to a function can make new ones. -/
partial def betaAll (e : Expr) : Expr :=
  if (e.find? (·.isHeadBetaTarget)).isNone then e
  else e.replace fun x => if x.isHeadBetaTarget then some (betaAll x.headBeta) else none

mutual
/-- The value of an abbreviation with its own abbreviations written out, or `none` for any other constant. -/
partial def Abbrevs.value? (ab : Abbrevs) (n : Name) : IO (Option (Expr × Array Name)) := do
  if let some r := (← ab.known.get)[n]? then return r
  let r ← match ab.unfolds? n with
    | none => pure none
    | some v => do
      let (e, st) ← (ab.write v.value).run {}
      pure (some (e, st.used.foldl (fun a c => if a.contains c then a else a.push c) #[n]))
  ab.known.modify (·.insert n r)
  return r

/-- `e` with every abbreviation written out. -/
partial def Abbrevs.write (ab : Abbrevs) (e : Expr) : UnfoldM Expr := do
  match e with
  | .mdata _ b => ab.write b
  | .const n ls => ab.apply n ls #[]
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    let key : Key := ⟨e, 0, false⟩            -- a value is closed, so writing it out does not depend on where
    if let some r := (← get).memo[key]? then return r
    let r ← match e with
      | .app .. => do
        let args ← e.getAppArgs.mapM ab.write
        match e.getAppFn.consumeMData with
        | .const n ls => ab.apply n ls args
        | f => do
          let f' ← ab.write f
          pure (if f'.isLambda && !f.isLambda then betaAll (f'.beta args) else mkAppN f' args)
      | .lam n t b bi => return .lam n (← ab.write t) (← ab.write b) bi
      | .forallE n t b bi => return .forallE n (← ab.write t) (← ab.write b) bi
      | .letE n t v b nd => return .letE n (← ab.write t) (← ab.write v) (← ab.write b) nd
      | .proj s i b => return .proj s i (← ab.write b)
      | e => pure e
    modify fun s => { s with memo := s.memo.insert key r }
    return r
  | e => return e

partial def Abbrevs.apply (ab : Abbrevs) (n : Name) (ls : List Level) (args : Array Expr) : UnfoldM Expr := do
  match ← ab.value? n with
  | none => return mkAppN (.const n ls) args
  | some (v, used) =>
    modify fun s => { s with used := used.foldl (fun a c => if a.contains c then a else a.push c) s.used }
    let some ci := ab.env.find? n | return mkAppN (.const n ls) args
    let v := v.instantiateLevelParams ci.levelParams ls
    return if args.isEmpty then v.eta else betaAll (v.beta args)
end

/-- A second skeleton: what a canonical digest reads of one, and no more. -/
def Skel.brief (s : Skel) : Json :=
  Json.mkObj ([("d", Json.str s.h.kept), ("c", Json.arr (s.consts.map nameJ))] ++
    (if s.lits.isEmpty then [] else [("nl", Json.arr (s.lits.map nameJ))]) ++
    (if s.strs.isEmpty then [] else [("sl", Json.arr (s.strs.map nameJ))]) ++
    (if s.nss.isEmpty then [] else [("ns", Json.arr (s.nss.map nameJ))]))

/-- `unfolded`: for each part that names an abbreviation (`named`: the constants already read in it), its skeleton
with the abbreviations written out, and in `by` the abbreviations.  `none` when no part names one, which is most
declarations: they cost a lookup per constant. -/
def Abbrevs.json? (ab : Abbrevs) (lps : Array Name) (rc : Recog) (parts : List (String × Expr × Array Name)) :
    IO (Option Json) := do
  let mut out : List (String × Json) := []
  let mut used : Array Name := #[]
  for (label, e, named) in parts do
    if ← named.anyM fun c => return (← ab.value? c).isSome then
      let (e', st) ← (ab.write e).run {}
      used := st.used.foldl (fun a c => if a.contains c then a else a.push c) used
      out := out ++ [(label, (skel lps e' rc).brief)]
  if out.isEmpty then return none
  return some (Json.mkObj (out ++ [("by", Json.arr ((used.map (·.toString (escape := true))).qsort (· < ·) |>.map Json.str))]))

/-- What is read once for an environment (attributes) and once for a module (enclosing ranges). -/
structure Ctx where
  env : Environment
  attrs : ModAttrs
  encl : Std.HashMap Name Name
  rc : Recog := {}
  abbrevs : Abbrevs

/-- One declaration's row, and every constant its skeletons name. -/
def constJson (cx : Ctx) (modName : Name) (ci : ConstantInfo) : IO (Json × Array Name) := do
  let env := cx.env
  let n := ci.name
  let lps := ci.levelParams.toArray
  let rc := cx.rc
  let tsk := skel lps ci.type rc
  let mut used : Array Name := tsk.refs
  let value? : Option Expr := match ci with
    | .defnInfo v => some v.value
    | .thmInfo v => some v.value
    | .opaqueInfo v => some v.value
    | _ => none
  let red := redStr env n
  let oa := cx.attrs.own.getD n {}
  let kind := kindOf env ci (oa.inst.isSome && oa.instNs.isNone)
  let range := rangeJson env n
  let own := ownOf env cx.encl ci
  let projInfo := Environment.getProjectionFnInfo? env n
  let doc ← findDocString? env n (includeBuiltin := false)
  -- `auxiliary` and `parent` are the earlier names of `own.kind == "generated"` and `own.parent`
  let (bind, _) := bindJson lps ci.type
  let mut fields : List (String × Json) := [
    ("name", nameJ n), ("module", nameJ modName), ("kind", Json.str kind), ("reducibility", Json.str red),
    ("private", toJson (isPrivateName n)), ("auxiliary", toJson (own.kind == "generated")),
    ("parent", match own.parent with | some p => nameJ p | none => Json.null),
    ("own", own.json), ("attrs", oa.json env n), ("axioms", toJson (axiomsOf env n)),
    ("projection", toJson projInfo.isSome),
    ("range", range), ("doc", toJson doc.isSome), ("levels", toJson lps.size),
    ("unsafe", toJson ci.isUnsafe), ("partial", toJson ci.isPartial),
    ("type", tsk.json), ("bind", bind)]
  -- the parts a canonical digest reads (a theorem's is its statement)
  let mut parts : List (String × Expr × Array Name) := [("type", ci.type, tsk.consts)]
  if let some v := value? then
    let vsk := skel lps v rc
    if let .defnInfo _ := ci then parts := parts ++ [("value", v, vsk.consts)]
    used := used ++ vsk.refs
    fields := fields ++ [("value", vsk.json),
      ("sorry", toJson (tsk.consts.contains ``sorryAx || vsk.consts.contains ``sorryAx))]
  else
    fields := fields ++ [("sorry", toJson (tsk.consts.contains ``sorryAx))]
  -- statements and signatures
  let needShape := match ci with
    | .thmInfo _ | .defnInfo _ | .axiomInfo _ | .opaqueInfo _ => true
    | _ => false
  let mut typeIsProp := match ci with | .thmInfo _ => true | _ => false
  if needShape then
    let pr ← runMeta env (binderProps ci.type)
    let (props, isProp) := pr.getD (#[], typeIsProp)
    typeIsProp := isProp
    fields := fields ++ [("type_is_prop", toJson isProp)] ++ statementJson lps ci.type props
  else
    let (bs, c) := peelForalls ci.type
    let res : String := match c.consumeMData with
      | .sort l => if l.normalize.isZero then "Prop" else "Sort"
      | _ => "other"
    fields := fields ++ [("binders", Json.str (String.ofList (bs.toList.map (biChar ·.bi)))), ("result", Json.str res)]
  fields := fields ++ [("comp", Json.str (compOf env ci typeIsProp))]
  match ci with
  | .defnInfo v =>
    let (m, body) := peelLambdas v.value
    fields := fields ++ [("body", (sideJson lps m body).mergeObj (Json.mkObj [("params", toJson m)]))]
  | .inductInfo v =>
    let mut ctors : Array Json := #[]
    for c in v.ctors do
      match env.find? c with
      | some cc =>
        let s := skel lps cc.type rc
        used := used ++ s.refs
        parts := parts ++ [(c.toString (escape := true), cc.type, s.consts)]
        let nf := match cc with | .ctorInfo x => x.numFields | _ => 0
        let label := match c with | .str _ l => l | _ => ""
        ctors := ctors.push (s.json [("name", nameJ c), ("label", Json.str label), ("fields", toJson nf)])
      | none => ctors := ctors.push (Json.mkObj [("name", nameJ c)])
    fields := fields ++ [("params", toJson v.numParams), ("indices", toJson v.numIndices),
      ("all", Json.arr (v.all.toArray.map nameJ)), ("ctors", Json.arr ctors),
      ("recursive", toJson v.isRec), ("class", toJson (isClass env n)),
      ("struct_fields", if isStructure env n then Json.arr ((getStructureFields env n).map nameJ) else Json.null)]
  | .ctorInfo v =>
    fields := fields ++ [("induct", nameJ v.induct), ("cidx", toJson v.cidx), ("fields", toJson v.numFields)]
  | _ => pure ()
  if let some u ← cx.abbrevs.json? lps rc parts then fields := fields ++ [("unfolded", u)]
  return (Json.mkObj fields, used)

def writeLines (out : System.FilePath) (lines : Array String) : IO Unit := do
  if let some dir := out.parent then IO.FS.createDirAll dir
  let tmp := out.withExtension "tmp"
  let h ← IO.FS.Handle.mk tmp .write
  for line in lines do
    h.putStrLn line
  h.flush
  IO.FS.rename tmp out

/-- The row of a constant outside the population: where the defining context stops (design §14).  `value_d`
digests a definition's body with the names it mentions, or an inductive type's constructors; a proof has none. -/
def externalJson (env : Environment) (rcOf : Nat → Recog) (n : Name) (isInst : Bool) : Option Json := do
  let ci ← env.find? n
  let lps := ci.levelParams.toArray
  let rc := match env.getModuleIdxFor? n with | some k => rcOf k.toNat | none => {}
  let tsk := skel lps ci.type rc
  let modName := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
  let named (s : Skel) : H4 :=
    let h := s.consts.foldl (fun h c => let (a, b) := strHash (c.toString (escape := true)); h.mix (H4.leaf 211 a b)) s.h
    let h := s.lits.foldl (fun h c => let (a, b) := strHash (c.toString (escape := true)); h.mix (H4.leaf 229 a b)) h
    let h := s.strs.foldl (fun h c => let (a, b) := strHash (c.toString (escape := true)); h.mix (H4.leaf 233 a b)) h
    s.nss.foldl (fun h c => let (a, b) := strHash (c.toString (escape := true)); h.mix (H4.leaf 239 a b)) h
  let valueD : Json := match ci with
    | .defnInfo v => Json.str (named (skel lps v.value rc)).kept
    | .opaqueInfo v => Json.str (named (skel lps v.value rc)).kept
    | .inductInfo v =>
      let h := v.ctors.foldl (fun h c =>
        match env.find? c with
        | some cc =>
          let (a, b) := strHash (c.toString (escape := true))
          (h.mix (H4.leaf 223 a b)).mix (named (skel cc.levelParams.toArray cc.type rc))
        | none => h) (H4.leaf 227 0 0)
      Json.str h.kept
    | _ => Json.null
  return Json.mkObj [("name", nameJ n),
    ("root", match modName with | some m => Json.str m.getRoot.toString | none => Json.null),
    ("module", match modName with | some m => nameJ m | none => Json.null),
    ("kind", Json.str (kindOf env ci isInst)),
    ("type", Json.mkObj ([("d", Json.str tsk.h.kept), ("c", Json.arr (tsk.consts.map nameJ))] ++
      (if tsk.lits.isEmpty then [] else [("nl", Json.arr (tsk.lits.map nameJ))]) ++
      (if tsk.strs.isEmpty then [] else [("sl", Json.arr (tsk.strs.map nameJ))]) ++
      (if tsk.nss.isEmpty then [] else [("ns", Json.arr (tsk.nss.map nameJ))]))),
    ("value_d", valueD)]

/-- Writes one module's rows; returns their number and the constants of other modules they name. -/
def writeModule (env : Environment) (nsMods : Thunk (Std.HashMap Name (Array Nat))) (abbrevs : Abbrevs)
    (modName : Name) (out : System.FilePath) : IO (Nat × Array Name) := do
  let some idx := env.getModuleIdx? modName | throw <| IO.userError s!"module {modName} is not in the environment"
  let md := env.header.moduleData[idx.toNat]!
  let attrs := ModAttrs.read env idx
  let cx : Ctx := { env, attrs, encl := enclosers env md.constNames, rc := Recog.ofModule env nsMods idx.toNat,
                    abbrevs }
  -- what this module attaches to declarations of other modules: its own addition, kept apart from their rows
  let added := attrs.elsewhere.map fun (d, a, ns, prio) =>
    let j := Json.mkObj [("name", nameJ d), ("attr", Json.str a), ("module", nameJ modName),
      ("scoped", match ns with | some x => nameJ x | none => Json.null),
      ("prio", match prio with | some x => toJson x | none => Json.null)]
    (d.toString (escape := true) ++ "\t" ++ a, j.compress)
  writeLines (out.withExtension "attr") ((added.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))).map (·.2))
  let mut rows : Array (String × String) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut outside : Array Name := #[]
  for ci in md.constants do
    let (j, used) ← constJson cx modName ci
    rows := rows.push (ci.name.toString (escape := true), j.compress)
    for c in used do
      if !seen.contains c then
        seen := seen.insert c
        let own := match env.getModuleIdxFor? c with
          | some i => i == idx
          | none => true
        if !own && env.contains c then outside := outside.push c
  let sorted := rows.qsort (fun a b => a.1 < b.1)
  writeLines out (sorted.map (·.2))
  return (sorted.size, outside)

def pathName (l : String) : Name := (l.splitOn "/").foldl (fun n c => Name.str n c) Name.anonymous

unsafe def runList (list : System.FilePath) (population? : Option System.FilePath) : IO UInt32 := do
  let lines := (← IO.FS.lines list).filter (!·.isEmpty)
  let items := lines.map fun l =>
    match l.splitOn "\t" with
    | [m, o] => (pathName m, (o : System.FilePath))
    | _ => (Name.anonymous, ("" : System.FilePath))
  let _ := population?          -- accepted for older drivers; what is external is decided by the driver
  let sysroot ← findSysroot
  initSearchPath sysroot
  enableInitializersExecution
  let env ← try
      importModules (items.map fun (m, _) => { module := m }) {} (trustLevel := 1024) (leakEnv := true) (loadExts := true)
    catch e =>
      IO.eprintln s!"IMPORT_FAILED {e}"
      return 3
  let mut cache : Std.HashMap Name String := {}
  let mut attrCache : AttrCache := {}
  let nsMods : Thunk (Std.HashMap Name (Array Nat)) := Thunk.mk fun _ => namespaceModules env
  let abbrevs ← Abbrevs.new env sysroot
  let mut rcs : Std.HashMap Nat Recog := {}
  for (m, o) in items do
    let (k, outside) ← writeModule env nsMods abbrevs m o
    -- beside the rows: the row of every constant of another module they name (a function of this
    -- module's imports alone, so it is reused with the rows)
    let mut ext : Array (String × String) := #[]
    for c in outside do
      if !cache.contains c then
        let (oa, ac) := ownAttrs env attrCache c
        attrCache := ac
        -- an external row is read as its own module sees it, whichever module names it
        let k := ((env.getModuleIdxFor? c).map (·.toNat)).getD 0
        let rc ← match rcs[k]? with
          | some r => pure r
          | none => do let r := Recog.ofModule env nsMods k; rcs := rcs.insert k r; pure r
        if let some j := externalJson env (fun _ => rc) c (oa.inst.isSome && oa.instNs.isNone) then
          cache := cache.insert c j.compress
      if let some l := cache[c]? then ext := ext.push (c.toString (escape := true), l)
    writeLines (o.withExtension "ext") ((ext.qsort (fun a b => a.1 < b.1)).map (·.2))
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
  | ["run", list] => Dump.runList list none
  | ["run", list, population] => Dump.runList list (some population)
  | _ =>
    IO.eprintln "usage: dump names OLEAN... | dump run LIST [POPULATION]"
    return 2
