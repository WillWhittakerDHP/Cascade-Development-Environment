import Form.Graph

/-!
# Form.Pres — partial presentations of candidates, their completions, and the sandwich

## What is represented

A **presentation** `P : Pres` is what is *declared* about a candidate and its surroundings.
It does not fix a universe of members or connections.

* `refs` — the **declared referents** (identifiable: questions may name them).  Every other
  number is an *undeclared* leaf: an unrepresented member, anonymous by construction.
* `parent` — declared whole/part pairs `(part, whole)`.
* `openI` — referents whose **interior is open**: they may own undeclared leaves directly.  A
  declared referent that is not open and has no declared part is a **point** (known atomic: it
  is its own single leaf).  A referent that is not open and has declared parts is a **closed
  whole** (its leaves are exactly its parts' leaves).  *Unknown* (open) and *atomic* (point) are
  different declarations.  Interior openness concerns membership only; which connections may
  occur is governed by boundaries.
* `closedB` — referents whose **boundary is claimed closed**: a connection with exactly one leaf
  inside the referent **crosses** its boundary, and may do so only under an authorizing
  declaration in `possible` (see `lic`).  **Omission means open** (empty adjacency never closes a
  boundary).  Every closure is a cut of its own referent: a closure claim on a whole constrains
  connections between the whole and its outside (including from its parts to the outside), and
  says nothing about connections between its parts; a closure claim on a part constrains
  connections into and out of that part, including from the rest of its whole.  An open common
  ancestor does not override a part's closure.
  *Terminology:* a **closed whole** (interior not open, declared parts) and a **closed boundary**
  (`closedB`) are independent declarations; "closed" in `msgUnresolved` and `attach_split` refers to
  the interior, in `lic` and `closeB` to the boundary.
* `unsettled` — referents whose existence is unsettled.

Connections are stated **at referent level** in three lists with two different roles:

* `possible` — the **declared scope**: `(x, y)` permits a connection from some leaf of `x` to some
  leaf of `y`, and authorizes crossing every closed boundary that separates `x` from `y` (never a
  closed boundary below `x` or `y`).  Changing `possible` (or `closedB`) is a **scope revision**.
* `known` — **evidence**: some leaf of `x` connects to some leaf of `y`.  When `x` or `y` is not a
  point, the attachment inside it is *unresolved*: a known whole-level connection is never
  silently attached to every part.  Evidence **grants no permission**: adding a known connection
  restricts the completion family to those realizing it (`Form.Pres.observePresent_iff`); an
  observation outside the declared scope yields an empty family (reported `noAdmissible`), never
  a silent enlargement.
* `excluded` — **evidence**: no leaf of `x` connects to a leaf of `y`.

A **completion** `G : Comp` is a complete leaf graph: leaves, an ownership map (each leaf is owned
by at most one declared referent; unowned leaves are undeclared exterior members), and
connections.  `Completes P G` is the declarative admissibility condition.  The leaves of `x`
in `G` (`den`) are the leaves owned by `x` or by a declared descendant of `x`.

## The sandwich (`possYes_iff`, `possNo_iff`)

For the route question "some leaf of `S` reaches some leaf of `T` in `1 … ℓ` connections",
every completion maps homomorphically **into** `top P` (one leaf per holder plus one exterior hub,
all licensed connections) and, when every known connection is resolved to holders, `bot P`
(every non-point holder exploded into separate attachment leaves, known connections only) maps
homomorphically **into** every completion.  Both are themselves completions.  Hence the exact
possible answers are given by two executable searches, without enumerating completions, for
families with unbounded numbers of undeclared members and leaves.  This is the homomorphism analogue of
the two-search criterion for inclusion (`Cascade.Family.twoSearch_exact_iff`); neither is derived from
the other.
-/

namespace Form

/-- A partial presentation of a candidate and its surroundings. -/
structure Pres where
  refs : List Nat
  parent : List (Nat × Nat)
  openI : List Nat
  closedB : List Nat
  unsettled : List Nat
  known : List Edge
  possible : List Edge
  excluded : List Edge
  deriving Repr, DecidableEq, Inhabited

/-- A complete situation: leaves, ownership by declared referents, connections. -/
structure Comp where
  leaves : List Nat
  owner : Nat → Option Nat
  E : List Edge

namespace Pres
variable (P : Pres)

/-! ## Declared containment -/

def parentOf (o : Nat) : Option Nat := (P.parent.find? (fun p => p.1 == o)).map Prod.snd

/-- Ancestors-or-self along declared `parent`, with fuel. -/
def upsF : Nat → Nat → List Nat
  | 0, o => [o]
  | k + 1, o => o :: (match P.parentOf o with
      | some w => upsF k w
      | none => [])

/-- The referent `o` and its declared wholes (ancestors). -/
def ups (o : Nat) : List Nat := P.upsF P.refs.length o

theorem self_mem_upsF : ∀ k o, o ∈ P.upsF k o
  | 0, _ => by simp [upsF]
  | _ + 1, _ => by simp [upsF]

theorem self_mem_ups (o : Nat) : o ∈ P.ups o := P.self_mem_upsF _ o

def upsO : Option Nat → List Nat
  | none => []
  | some o => P.ups o

def hasChild (x : Nat) : Bool := P.parent.any (fun p => p.2 == x)

/-- Holders own leaves directly: open referents and points. -/
def isHolder (x : Nat) : Bool := decide (x ∈ P.refs) && (decide (x ∈ P.openI) || !P.hasChild x)

/-- A point: declared, not open, no declared part. -/
def isPoint (x : Nat) : Bool := decide (x ∈ P.refs) && !decide (x ∈ P.openI) && !P.hasChild x

def holders : List Nat := P.refs.filter P.isHolder

theorem mem_holders {x : Nat} : x ∈ P.holders ↔ P.isHolder x = true := by
  simp only [holders, List.mem_filter, and_iff_right_iff_imp]
  intro h; simp only [isHolder, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem isHolder_of_isPoint {x : Nat} (h : P.isPoint x = true) : P.isHolder x = true := by
  simp only [isPoint, isHolder, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true] at h ⊢
  exact ⟨h.1.1, Or.inr (by simp [h.2])⟩

theorem mem_refs_of_isHolder {x : Nat} (h : P.isHolder x = true) : x ∈ P.refs := by
  simp only [isHolder, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-! ## Licensing of connections: closure claims are cuts (a function of the owners only)

A connection between a leaf with owner `oa` and a leaf with owner `oc` **crosses the boundary**
of a declared referent `x` when exactly one of its two leaves lies inside `x`
(`x ∈ upsO oa` differs from `x ∈ upsO oc`).  A boundary claimed closed may be crossed only
under an **authorizing declaration** `d ∈ possible`: the connection's source lies inside `d.1`,
its target inside `d.2`, and `d` itself separates `x` (exactly one of `d.1`, `d.2` lies inside
`x`).  A whole-level declaration therefore authorizes crossing the whole's boundary, never a
closed boundary of one of its parts, and an open common ancestor never overrides a part's
closure.  Only `possible` (the declared scope) authorizes; `known` and `excluded` are evidence. -/

def excl (oa oc : Option Nat) : Bool :=
  P.excluded.any (fun e => decide (e.1 ∈ P.upsO oa) && decide (e.2 ∈ P.upsO oc))

/-- `x` is **not** crossed: both leaves inside `x` or both outside. -/
def sameSide (x : Nat) (oa oc : Option Nat) : Bool :=
  decide (x ∈ P.upsO oa) == decide (x ∈ P.upsO oc)

/-- The declaration `d` separates `x`: exactly one of its referents lies inside `x`. -/
def sepD (x : Nat) (d : Edge) : Bool :=
  !(decide (x ∈ P.ups d.1) == decide (x ∈ P.ups d.2))

/-- A crossing of the boundary of `x` by a connection with owners `oa`, `oc` is authorized by
the declared scope. -/
def auth (x : Nat) (oa oc : Option Nat) : Bool :=
  P.possible.any (fun d => decide (d.1 ∈ P.upsO oa) && decide (d.2 ∈ P.upsO oc) && P.sepD x d)

/-- A connection between leaves with owners `oa`, `oc` is **licensed**: not excluded, and every
closed boundary it crosses is crossed under an authorizing declaration.

Two consequences of this definition:
* **Self-loops.** A connection from a closed point to itself crosses no boundary, so it is always
  licensed unless excluded: closure alone never settles "x is not on a cycle"; that requires an
  explicit exclusion.
* **Exterior.** `upsO none = []`, so no `possible` declaration can authorize crossing a closed
  boundary to the exterior.  The only ways to admit an exterior connection are to open the
  boundary (`openBnd`, which admits every crossing of it) or to name the exterior party as a
  referent.  An explicit exterior token is not provided here; a consumer needing one would have
  to construct it with its own correspondence proof.

Both consequences, and that `possible` restricts only crossings of closed boundaries (with no
closure claim a known connection is admitted although `possible` is empty), are kernel-checked in
`Form.ContractChecks`. -/
def lic (oa oc : Option Nat) : Bool :=
  !P.excl oa oc && P.closedB.all (fun x => P.sameSide x oa oc || P.auth x oa oc)

theorem excl_iff {oa oc : Option Nat} :
    P.excl oa oc = true ↔ ∃ e ∈ P.excluded, e.1 ∈ P.upsO oa ∧ e.2 ∈ P.upsO oc := by
  simp [excl]

theorem sameSide_iff {x : Nat} {oa oc : Option Nat} :
    P.sameSide x oa oc = true ↔ (x ∈ P.upsO oa ↔ x ∈ P.upsO oc) := by
  simp [sameSide]

theorem sepD_iff {x : Nat} {d : Edge} : P.sepD x d = true ↔ ¬ (x ∈ P.ups d.1 ↔ x ∈ P.ups d.2) := by
  simp [sepD]

theorem auth_iff {x : Nat} {oa oc : Option Nat} :
    P.auth x oa oc = true ↔ ∃ d ∈ P.possible, d.1 ∈ P.upsO oa ∧ d.2 ∈ P.upsO oc ∧
      ¬ (x ∈ P.ups d.1 ↔ x ∈ P.ups d.2) := by
  simp only [auth, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, P.sepD_iff, and_assoc]

/-- **The licensing rule, spelled out.** -/
theorem lic_iff {oa oc : Option Nat} :
    P.lic oa oc = true ↔
      (¬ ∃ e ∈ P.excluded, e.1 ∈ P.upsO oa ∧ e.2 ∈ P.upsO oc) ∧
      ∀ x ∈ P.closedB, (x ∈ P.upsO oa ↔ x ∈ P.upsO oc) ∨
        ∃ d ∈ P.possible, d.1 ∈ P.upsO oa ∧ d.2 ∈ P.upsO oc ∧ ¬ (x ∈ P.ups d.1 ↔ x ∈ P.ups d.2) := by
  simp only [lic, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    P.sameSide_iff, P.auth_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, h2⟩
    have := (P.excl_iff).2 h; simp_all
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    cases h : P.excl oa oc
    · rfl
    · exact absurd ((P.excl_iff).1 h) h1

/-! ## Completions -/

/-- `a` is a leaf of `x` in `G`. -/
def den (G : Comp) (x a : Nat) : Prop := ∃ o, G.owner a = some o ∧ x ∈ P.ups o

def denB (G : Comp) (x a : Nat) : Bool := (G.owner a).any (fun o => decide (x ∈ P.ups o))

theorem denB_iff {G : Comp} {x a : Nat} : P.denB G x a = true ↔ P.den G x a := by
  unfold denB den
  cases G.owner a <;> simp

/-- **Declarative admissibility** of a complete situation. -/
structure Completes (G : Comp) : Prop where
  edges : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves
  own : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → P.isHolder o = true ∧ (P.isPoint o = true → a = o)
  pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a
  lic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true
  kn : ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2

/-- The route question between declared referents: some leaf of some `x ∈ S` reaches some leaf
of some `y ∈ T` by `1 … ℓ` connections. -/
def Ans (G : Comp) (S T : List Nat) (ℓ : Nat) : Prop :=
  RouteP G.E (fun a => ∃ x ∈ S, P.den G x a) (fun c => ∃ y ∈ T, P.den G y c) ℓ

/-! ## Executable consistency checks -/

/-- Every non-unsettled referent has a holder below it. -/
def presOK : Bool :=
  P.refs.all (fun x => decide (x ∈ P.unsettled) || P.holders.any (fun h => decide (x ∈ P.ups h)))

/-- Every known connection can be realized between holders by a licensed connection.

When this fails, `ask` and `askAlts` report `noAdmissible`.  That outcome does not distinguish
evidence that contradicts itself from evidence that the declared scope cannot realize (e.g. a
connection known at a closed whole whose declared parts are all closed points); the diagnostic
`unrealizedKnown` names the known connections that cannot be realized. -/
def knownOK : Bool :=
  P.known.all (fun e => P.holders.any (fun h => P.holders.any (fun h' =>
    decide (e.1 ∈ P.ups h) && decide (e.2 ∈ P.ups h') && P.lic (some h) (some h'))))

/-- **Diagnostic**: the known connections that no licensed connection between holders
realizes.  It is empty exactly when `knownOK` holds, so a `noAdmissible` caused by `knownOK` can
be reported with the offending connections named. -/
def unrealizedKnown : List Edge :=
  P.known.filter (fun e => !P.holders.any (fun h => P.holders.any (fun h' =>
    decide (e.1 ∈ P.ups h) && decide (e.2 ∈ P.ups h') && P.lic (some h) (some h'))))

theorem knownOK_iff_unrealized : P.knownOK = true ↔ P.unrealizedKnown = [] := by
  unfold knownOK unrealizedKnown
  rw [List.all_eq_true, List.filter_eq_nil_iff]
  constructor
  · intro h e he; rw [h e he]; decide
  · intro h e he; have := h e he; revert this; cases (P.holders.any _) <;> simp

/-- Structural sanity of the declared containment (checked, not assumed):
ancestor lists are transitively closed, stay among declared referents, and a proper ancestor
always has a declared part on the chain. -/
def struct : Bool :=
  P.refs.all (fun o => (P.ups o).all (fun x =>
    decide (x ∈ P.refs) && (P.ups x).all (fun y => decide (y ∈ P.ups o)) &&
    (x == o || (P.ups o).any (fun c => P.parentOf c == some x))))

/-- Every known connection is attached to holders known to exist, and every non-unsettled referent
has a non-unsettled holder below it.  (Otherwise a known whole-level connection, or the existence of
a closed whole, is a genuine disjunction over parts: see `Form.Pres.attach_split`.) -/
def resolved : Bool :=
  P.known.all (fun e => P.isHolder e.1 && P.isHolder e.2 && !decide (e.1 ∈ P.unsettled) &&
    !decide (e.2 ∈ P.unsettled) && P.lic (some e.1) (some e.2)) &&
  P.refs.all (fun x => decide (x ∈ P.unsettled) ||
    P.holders.any (fun h => !decide (h ∈ P.unsettled) && decide (x ∈ P.ups h)))

theorem struct_up {o x : Nat} (hs : P.struct = true) (ho : o ∈ P.refs) (hx : x ∈ P.ups o) :
    x ∈ P.refs ∧ (∀ y ∈ P.ups x, y ∈ P.ups o) ∧
      (x = o ∨ ∃ c ∈ P.ups o, P.parentOf c = some x) := by
  simp only [struct, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, List.any_eq_true] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs o ho x hx
  exact ⟨h1, h2, h3⟩

theorem hasChild_of_parentOf {c x : Nat} (h : P.parentOf c = some x) : P.hasChild x = true := by
  unfold parentOf at h
  cases hf : P.parent.find? (fun p => p.1 == c) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    unfold hasChild
    rw [List.any_eq_true]
    exact ⟨p, hm, by simp [h]⟩

/-- A point has no proper declared descendants. -/
theorem point_bottom {o x : Nat} (hs : P.struct = true) (ho : o ∈ P.refs) (hx : x ∈ P.ups o)
    (hp : P.isPoint x = true) : o = x := by
  rcases (P.struct_up hs ho hx).2.2 with h | ⟨c, _, hc⟩
  · exact h.symm
  · have := P.hasChild_of_parentOf hc
    simp [isPoint, this] at hp

/-! ## Termination and transport of the declared containment -/

/-- The declared parent chain from `o` ends within `k` steps. -/
def termB : Nat → Nat → Bool
  | 0, o => (P.parentOf o).isNone
  | k + 1, o => match P.parentOf o with
    | none => true
    | some w => termB k w

/-- Every declared chain ends within the fuel used by `ups`. -/
def term : Bool := P.refs.all (fun o => P.termB P.refs.length o)

/-- Once the chain has ended, more fuel changes nothing. -/
theorem upsF_stable : ∀ k o, P.termB k o = true → ∀ j, k ≤ j → P.upsF j o = P.upsF k o
  | 0, o, h, j, _ => by
    simp only [termB, Option.isNone_iff_eq_none] at h
    cases j with
    | zero => rfl
    | succ j => simp [upsF, h]
  | k + 1, o, h, j, hj => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [upsF]
    cases hp : P.parentOf o with
    | none => rfl
    | some w =>
      simp only [termB, hp] at h
      simp only [upsF_stable k w h j (by omega)]

/-- Containment computed in another presentation agrees wherever the declared parents agree. -/
theorem upsF_congr (Q : Pres) : ∀ k o, (∀ x ∈ P.upsF k o, Q.parentOf x = P.parentOf x) →
    Q.upsF k o = P.upsF k o
  | 0, o, _ => rfl
  | k + 1, o, h => by
    simp only [upsF]
    rw [h o (P.self_mem_upsF _ o)]
    cases hp : P.parentOf o with
    | none => rfl
    | some w =>
      simp only
      rw [upsF_congr Q k w (fun x hx => h x (by simp [upsF, hp, hx]))]

theorem mem_ups_parent {c w : Nat} (hn : 0 < P.refs.length) (h : P.parentOf c = some w) :
    w ∈ P.ups c := by
  unfold ups
  obtain ⟨k, hk⟩ : ∃ k, P.refs.length = k + 1 := ⟨P.refs.length - 1, by omega⟩
  rw [hk]; simp [upsF, h, P.self_mem_upsF]

/-! ## The top completion -/

def hub : Nat := P.refs.foldr max 0 + 1

theorem lt_hub {x : Nat} (hx : x ∈ P.refs) : x < P.hub := by
  unfold hub
  suffices h : ∀ l : List Nat, x ∈ l → x ≤ l.foldr max 0 by have := h _ hx; omega
  intro l hl
  induction l with
  | nil => simp at hl
  | cons y l ih =>
    simp only [List.mem_cons] at hl
    simp only [List.foldr_cons]
    rcases hl with rfl | hl
    · exact le_max_left _ _
    · exact le_trans (ih hl) (le_max_right _ _)

theorem hub_not_holder : P.hub ∉ P.holders := fun h =>
  absurd (P.lt_hub (P.mem_refs_of_isHolder ((P.mem_holders).1 h))) (lt_irrefl _)

def topOwner (a : Nat) : Option Nat := if a ∈ P.holders then some a else none

def topLeaves : List Nat := P.holders ++ [P.hub]

def topE : List Edge :=
  (P.topLeaves.flatMap (fun a => P.topLeaves.map (fun c => (a, c)))).filter
    (fun e => P.lic (P.topOwner e.1) (P.topOwner e.2))

/-- **The top completion**: one leaf per holder (bodies contracted), one exterior hub, every
licensed connection. -/
def top : Comp := ⟨P.topLeaves, P.topOwner, P.topE⟩

theorem mem_topE {e : Edge} :
    e ∈ P.topE ↔ e.1 ∈ P.topLeaves ∧ e.2 ∈ P.topLeaves ∧
      P.lic (P.topOwner e.1) (P.topOwner e.2) = true := by
  obtain ⟨a, c⟩ := e
  simp [topE, List.mem_flatMap, List.mem_map, and_assoc]

theorem den_top {x a : Nat} : P.den P.top x a ↔ a ∈ P.holders ∧ x ∈ P.ups a := by
  simp only [den, top, topOwner]
  by_cases h : a ∈ P.holders <;> simp [h]

theorem top_completes (h1 : P.presOK = true) (h2 : P.knownOK = true) : P.Completes P.top where
  edges e he := by
    have := (P.mem_topE).1 he; exact ⟨this.1, this.2.1⟩
  own a _ o ho := by
    simp only [top, topOwner] at ho
    split at ho
    · rename_i hh
      simp only [Option.some.injEq] at ho; subst ho
      exact ⟨(P.mem_holders).1 hh, fun _ => rfl⟩
    · cases ho
  pres x hx hm := by
    simp only [presOK, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      at h1
    rcases h1 x hx with h | ⟨h, hh, hxh⟩
    · exact absurd h hm
    · exact ⟨h, List.mem_append_left _ hh, (P.den_top).2 ⟨hh, hxh⟩⟩
  lic e he := ((P.mem_topE).1 he).2.2
  kn e he := by
    simp only [knownOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h2
    obtain ⟨h, hh, h', hh', ⟨hx, hy⟩, hl⟩ := h2 e he
    refine ⟨(h, h'), (P.mem_topE).2 ⟨List.mem_append_left _ hh, List.mem_append_left _ hh', ?_⟩,
      (P.den_top).2 ⟨hh, hx⟩, (P.den_top).2 ⟨hh', hy⟩⟩
    simpa [topOwner, hh, hh'] using hl

/-- The homomorphism of any completion into the top: a leaf goes to its owner, an unowned leaf
to the hub. -/
def toTop (G : Comp) (a : Nat) : Nat :=
  match G.owner a with
  | some o => o
  | none => P.hub

theorem toTop_spec {G : Comp} (hG : P.Completes G) {a : Nat} (ha : a ∈ G.leaves) :
    P.toTop G a ∈ P.topLeaves ∧ P.topOwner (P.toTop G a) = G.owner a := by
  unfold toTop
  cases ho : G.owner a with
  | none =>
    simp only [topLeaves, List.mem_append, List.mem_singleton, or_true, true_and, topOwner]
    simp [P.hub_not_holder]
  | some o =>
    have hh := (hG.own a ha o ho).1
    have hm : o ∈ P.holders := (P.mem_holders).2 hh
    exact ⟨List.mem_append_left _ hm, by simp [topOwner, hm]⟩

theorem toTop_edge {G : Comp} (hG : P.Completes G) {e : Edge} (he : e ∈ G.E) :
    (P.toTop G e.1, P.toTop G e.2) ∈ P.topE := by
  obtain ⟨h1, h2⟩ := hG.edges e he
  obtain ⟨l1, o1⟩ := P.toTop_spec hG h1
  obtain ⟨l2, o2⟩ := P.toTop_spec hG h2
  exact (P.mem_topE).2 ⟨l1, l2, by rw [o1, o2]; exact hG.lic e he⟩

theorem toTop_den {G : Comp} (hG : P.Completes G) {x a : Nat} (ha : a ∈ G.leaves)
    (h : P.den G x a) : P.den P.top x (P.toTop G a) := by
  obtain ⟨o, ho, hx⟩ := h
  refine ⟨o, ?_, hx⟩
  have h1 : P.toTop G a = o := by simp [toTop, ho]
  have h2 := (P.toTop_spec hG ha).2
  rw [h1] at h2
  rw [h1]; exact h2.trans ho

/-- Endpoints of a positive walk are leaves. -/
theorem RouteP_leaves {G : Comp} (hG : P.Completes G) {S T : Nat → Prop} {ℓ : Nat} :
    RouteP G.E S T ℓ ↔ RouteP G.E (fun a => S a ∧ a ∈ G.leaves) (fun c => T c ∧ c ∈ G.leaves) ℓ :=
  RouteP.restrict hG.edges

/-- **Every completion maps into the top**: a route in any completion is a route in the top. -/
theorem ans_top {G : Comp} (hG : P.Completes G) {S T : List Nat} {ℓ : Nat}
    (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ := by
  unfold Ans at h ⊢
  rw [P.RouteP_leaves hG] at h
  refine RouteP.map (P.toTop G) (fun e he => P.toTop_edge hG he) ?_ ?_ h
  · rintro a ⟨⟨x, hx, hd⟩, ha⟩; exact ⟨x, hx, P.toTop_den hG ha hd⟩
  · rintro c ⟨⟨y, hy, hd⟩, hc⟩; exact ⟨y, hy, P.toTop_den hG hc hd⟩

/-- Existence of a completion is exactly the two executable checks. -/
theorem nonempty_iff : (∃ G, P.Completes G) ↔ P.presOK = true ∧ P.knownOK = true := by
  constructor
  · rintro ⟨G, hG⟩
    constructor
    · simp only [presOK, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      intro x hx
      by_cases hm : x ∈ P.unsettled
      · exact Or.inl hm
      · obtain ⟨a, ha, o, ho, hxo⟩ := hG.pres x hx hm
        exact Or.inr ⟨o, (P.mem_holders).2 (hG.own a ha o ho).1, hxo⟩
    · simp only [knownOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      intro e he
      obtain ⟨f, hf, ⟨o, ho, h1⟩, ⟨o', ho', h2⟩⟩ := hG.kn e he
      obtain ⟨l1, l2⟩ := hG.edges f hf
      refine ⟨o, (P.mem_holders).2 (hG.own _ l1 o ho).1, o',
        (P.mem_holders).2 (hG.own _ l2 o' ho').1, ⟨h1, h2⟩, ?_⟩
      have := hG.lic f hf; rwa [ho, ho'] at this
  · rintro ⟨h1, h2⟩; exact ⟨_, P.top_completes h1 h2⟩

/-- **Possible yes, by one search on the top.** -/
theorem possYes_iff (S T : List Nat) (ℓ : Nat) :
    (∃ G, P.Completes G ∧ P.Ans G S T ℓ) ↔
      P.presOK = true ∧ P.knownOK = true ∧ P.Ans P.top S T ℓ := by
  constructor
  · rintro ⟨G, hG, h⟩
    obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨G, hG⟩
    exact ⟨h1, h2, P.ans_top hG h⟩
  · rintro ⟨h1, h2, h⟩; exact ⟨_, P.top_completes h1 h2, h⟩

/-! ## The bottom completion (resolved presentations) -/

def base : Nat := P.hub + 1

/-- The `i`-th known connection. -/
def kE (i : Nat) : Edge := P.known.getD i (0, 0)

theorem kE_mem {i : Nat} (hi : i < P.known.length) : P.kE i ∈ P.known := by
  simp [kE, List.getElem?_eq_getElem hi]

def srcLeaf (i : Nat) : Nat := if P.isPoint (P.kE i).1 then (P.kE i).1 else P.base + 2 * i
def dstLeaf (i : Nat) : Nat := if P.isPoint (P.kE i).2 then (P.kE i).2 else P.base + 2 * i + 1
def core (h : Nat) : Nat := if P.isPoint h then h else P.base + 2 * P.known.length + h

def coreHolders : List Nat := P.holders.filter (fun h => !decide (h ∈ P.unsettled))

def botLeaves : List Nat :=
  (List.range P.known.length).flatMap (fun i => [P.srcLeaf i, P.dstLeaf i]) ++
    P.coreHolders.map P.core

def botOwner (a : Nat) : Option Nat :=
  if a < P.base then (if P.isPoint a then some a else none)
  else if a < P.base + 2 * P.known.length then
    (if (a - P.base) % 2 = 0 then some (P.kE ((a - P.base) / 2)).1
     else some (P.kE ((a - P.base) / 2)).2)
  else some (a - P.base - 2 * P.known.length)

def botE : List Edge := (List.range P.known.length).map (fun i => (P.srcLeaf i, P.dstLeaf i))

/-- **The bottom completion**: non-point holders exploded into separate attachment leaves and a
core leaf; only known connections; no undeclared members. -/
def bot : Comp := ⟨P.botLeaves, P.botOwner, P.botE⟩

theorem point_lt_base {x : Nat} (h : P.isPoint x = true) : x < P.base := by
  have : x ∈ P.refs := P.mem_refs_of_isHolder (P.isHolder_of_isPoint h)
  have := P.lt_hub this; unfold base; omega

theorem botOwner_src {i : Nat} (hi : i < P.known.length) :
    P.botOwner (P.srcLeaf i) = some (P.kE i).1 := by
  unfold srcLeaf
  split
  · rename_i hp; simp [botOwner, P.point_lt_base hp, hp]
  · have h1 : ¬ P.base + 2 * i < P.base := by omega
    have h2 : P.base + 2 * i < P.base + 2 * P.known.length := by omega
    have h3 : (P.base + 2 * i - P.base) % 2 = 0 := by omega
    have h4 : (P.base + 2 * i - P.base) / 2 = i := by omega
    simp only [botOwner, h1, h2, h3, h4, ite_false, ite_true]

theorem botOwner_dst {i : Nat} (hi : i < P.known.length) :
    P.botOwner (P.dstLeaf i) = some (P.kE i).2 := by
  unfold dstLeaf
  split
  · rename_i hp; simp [botOwner, P.point_lt_base hp, hp]
  · have h1 : ¬ P.base + 2 * i + 1 < P.base := by omega
    have h2 : P.base + 2 * i + 1 < P.base + 2 * P.known.length := by omega
    have h3 : ¬ (P.base + 2 * i + 1 - P.base) % 2 = 0 := by omega
    have h4 : (P.base + 2 * i + 1 - P.base) / 2 = i := by omega
    simp only [botOwner, h1, h2, h3, h4, ite_false, ite_true]

theorem botOwner_core {h : Nat} (hh : h ∈ P.coreHolders) : P.botOwner (P.core h) = some h := by
  unfold core
  split
  · rename_i hp; simp [botOwner, P.point_lt_base hp, hp]
  · have h1 : ¬ P.base + 2 * P.known.length + h < P.base := by omega
    have h2 : ¬ P.base + 2 * P.known.length + h < P.base + 2 * P.known.length := by omega
    have h3 : P.base + 2 * P.known.length + h - P.base - 2 * P.known.length = h := by omega
    simp only [botOwner, h1, h2, h3, ite_false]

theorem mem_coreHolders {h : Nat} : h ∈ P.coreHolders ↔ P.isHolder h = true ∧ h ∉ P.unsettled := by
  simp [coreHolders, P.mem_holders]

theorem mem_botLeaves {a : Nat} :
    a ∈ P.botLeaves ↔ (∃ i < P.known.length, a = P.srcLeaf i ∨ a = P.dstLeaf i) ∨
      ∃ h ∈ P.coreHolders, a = P.core h := by
  simp only [botLeaves, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, List.mem_map]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨h, hh, rfl⟩)
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr ⟨h, hh, rfl⟩
  · rintro (⟨i, hi, h⟩ | ⟨h, hh, rfl⟩)
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr ⟨h, hh, rfl⟩

theorem resolved_known {e : Edge} (hr : P.resolved = true) (he : e ∈ P.known) :
    P.isHolder e.1 = true ∧ P.isHolder e.2 = true ∧ e.1 ∉ P.unsettled ∧ e.2 ∉ P.unsettled ∧
      P.lic (some e.1) (some e.2) = true := by
  simp only [resolved, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hr
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hr.1 e he
  exact ⟨h1, h2, h3, h4, h5⟩

theorem resolved_pres {x : Nat} (hr : P.resolved = true) (hx : x ∈ P.refs) (hm : x ∉ P.unsettled) :
    ∃ h ∈ P.coreHolders, x ∈ P.ups h := by
  simp only [resolved, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hr
  rcases hr.2 x hx with h | ⟨h, hh, hm', hxh⟩
  · exact absurd h hm
  · exact ⟨h, (P.mem_coreHolders).2 ⟨(P.mem_holders).1 hh, hm'⟩, hxh⟩

theorem bot_completes (hr : P.resolved = true) : P.Completes P.bot where
  edges e he := by
    simp only [bot, botE, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact ⟨(P.mem_botLeaves).2 (Or.inl ⟨i, hi, Or.inl rfl⟩),
      (P.mem_botLeaves).2 (Or.inl ⟨i, hi, Or.inr rfl⟩)⟩
  own a ha o ho := by
    change a ∈ P.botLeaves at ha
    change P.botOwner a = some o at ho
    rcases (P.mem_botLeaves).1 ha with ⟨i, hi, rfl | rfl⟩ | ⟨h, hh, rfl⟩
    · rw [P.botOwner_src hi, Option.some.injEq] at ho; subst ho
      refine ⟨(P.resolved_known hr (P.kE_mem hi)).1, fun hp => ?_⟩
      simp [srcLeaf, hp]
    · rw [P.botOwner_dst hi, Option.some.injEq] at ho; subst ho
      refine ⟨(P.resolved_known hr (P.kE_mem hi)).2.1, fun hp => ?_⟩
      simp [dstLeaf, hp]
    · rw [P.botOwner_core hh, Option.some.injEq] at ho; subst ho
      refine ⟨((P.mem_coreHolders).1 hh).1, fun hp => ?_⟩
      simp [core, hp]
  pres x hx hm := by
    obtain ⟨h, hh, hxh⟩ := P.resolved_pres hr hx hm
    exact ⟨P.core h, (P.mem_botLeaves).2 (Or.inr ⟨h, hh, rfl⟩), h, P.botOwner_core hh, hxh⟩
  lic e he := by
    simp only [bot, botE, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    change P.lic (P.botOwner (P.srcLeaf i)) (P.botOwner (P.dstLeaf i)) = true
    rw [P.botOwner_src hi, P.botOwner_dst hi]
    exact (P.resolved_known hr (P.kE_mem hi)).2.2.2.2
  kn e he := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hk : P.kE i = P.known[i] := by simp [kE, List.getElem?_eq_getElem hi]
    refine ⟨(P.srcLeaf i, P.dstLeaf i), ?_, ⟨_, P.botOwner_src hi, ?_⟩, ⟨_, P.botOwner_dst hi, ?_⟩⟩
    · simp only [bot, botE, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
    · rw [hk]; exact P.self_mem_ups _
    · rw [hk]; exact P.self_mem_ups _

/-- In any completion, a leaf of a point is the point itself. -/
theorem point_leaf {G : Comp} (hs : P.struct = true) (hG : P.Completes G) {x a : Nat}
    (hp : P.isPoint x = true) (ha : a ∈ G.leaves) (hd : P.den G x a) : a = x := by
  obtain ⟨o, ho, hxo⟩ := hd
  have hh := hG.own a ha o ho
  have := P.point_bottom hs (P.mem_refs_of_isHolder hh.1) hxo hp
  subst this; exact hh.2 hp

/-- Leaves of `x` transfer to leaves of every declared whole of `x`. -/
theorem den_up {G : Comp} (hs : P.struct = true) (hG : P.Completes G) {x z a : Nat}
    (ha : a ∈ G.leaves) (hd : P.den G x a) (hz : z ∈ P.ups x) : P.den G z a := by
  obtain ⟨o, ho, hxo⟩ := hd
  have hor := P.mem_refs_of_isHolder (hG.own a ha o ho).1
  exact ⟨o, ho, (P.struct_up hs hor hxo).2.1 z hz⟩

/-- **The bottom maps into every completion** (resolved presentations): a route in the bottom
is a route in every completion. -/
theorem bot_ans {G : Comp} (hs : P.struct = true) (hr : P.resolved = true) (hG : P.Completes G)
    {S T : List Nat} {ℓ : Nat} (h : P.Ans P.bot S T ℓ) : P.Ans G S T ℓ := by
  -- choose realizations of the known connections and leaves for the core holders
  have hg : ∀ i, ∃ g : Edge, i < P.known.length →
      g ∈ G.E ∧ P.den G (P.kE i).1 g.1 ∧ P.den G (P.kE i).2 g.2 := by
    intro i
    by_cases hi : i < P.known.length
    · obtain ⟨f, hf, h1, h2⟩ := hG.kn _ (P.kE_mem hi); exact ⟨f, fun _ => ⟨hf, h1, h2⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hi⟩
  choose g hg using hg
  have hc : ∀ h, ∃ c : Nat, h ∈ P.coreHolders → c ∈ G.leaves ∧ P.den G h c := by
    intro h
    by_cases hh : h ∈ P.coreHolders
    · obtain ⟨hH, hm⟩ := (P.mem_coreHolders).1 hh
      obtain ⟨a, ha, hd⟩ := hG.pres h (P.mem_refs_of_isHolder hH) hm
      exact ⟨a, fun _ => ⟨ha, hd⟩⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose c hc using hc
  let f : Nat → Nat := fun a =>
    if a < P.base then a
    else if a < P.base + 2 * P.known.length then
      (if (a - P.base) % 2 = 0 then (g ((a - P.base) / 2)).1 else (g ((a - P.base) / 2)).2)
    else c (a - P.base - 2 * P.known.length)
  have fsrc : ∀ i < P.known.length, f (P.srcLeaf i) = (g i).1 := by
    intro i hi
    obtain ⟨hgE, hd1, _⟩ := hg i hi
    unfold srcLeaf
    split
    · rename_i hp
      have hlt := P.point_lt_base hp
      simp only [f, hlt, ite_true]
      exact (P.point_leaf hs hG hp (hG.edges _ hgE).1 hd1).symm
    · have h1 : ¬ P.base + 2 * i < P.base := by omega
      have h2 : P.base + 2 * i < P.base + 2 * P.known.length := by omega
      have h3 : (P.base + 2 * i - P.base) % 2 = 0 := by omega
      have h4 : (P.base + 2 * i - P.base) / 2 = i := by omega
      simp only [f, h1, h2, h3, h4, ite_false, ite_true]
  have fdst : ∀ i < P.known.length, f (P.dstLeaf i) = (g i).2 := by
    intro i hi
    obtain ⟨hgE, _, hd2⟩ := hg i hi
    unfold dstLeaf
    split
    · rename_i hp
      have hlt := P.point_lt_base hp
      simp only [f, hlt, ite_true]
      exact (P.point_leaf hs hG hp (hG.edges _ hgE).2 hd2).symm
    · have h1 : ¬ P.base + 2 * i + 1 < P.base := by omega
      have h2 : P.base + 2 * i + 1 < P.base + 2 * P.known.length := by omega
      have h3 : ¬ (P.base + 2 * i + 1 - P.base) % 2 = 0 := by omega
      have h4 : (P.base + 2 * i + 1 - P.base) / 2 = i := by omega
      simp only [f, h1, h2, h3, h4, ite_false, ite_true]
  have fcore : ∀ h ∈ P.coreHolders, f (P.core h) = c h := by
    intro h hh
    obtain ⟨hcl, hcd⟩ := hc h hh
    unfold core
    split
    · rename_i hp
      simp only [f, P.point_lt_base hp, ite_true]
      exact (P.point_leaf hs hG hp hcl hcd).symm
    · have h1 : ¬ P.base + 2 * P.known.length + h < P.base := by omega
      have h2 : ¬ P.base + 2 * P.known.length + h < P.base + 2 * P.known.length := by omega
      have h3 : P.base + 2 * P.known.length + h - P.base - 2 * P.known.length = h := by omega
      simp only [f, h1, h2, h3, ite_false]
  -- endpoint transport
  have hden : ∀ z a, a ∈ P.botLeaves → P.den P.bot z a → P.den G z (f a) := by
    intro z a ha hd
    obtain ⟨o, ho, hzo⟩ := hd
    change P.botOwner a = some o at ho
    rcases (P.mem_botLeaves).1 ha with ⟨i, hi, rfl | rfl⟩ | ⟨h, hh, rfl⟩
    · rw [P.botOwner_src hi, Option.some.injEq] at ho; subst ho
      obtain ⟨hgE, hd1, _⟩ := hg i hi
      rw [fsrc i hi]; exact P.den_up hs hG (hG.edges _ hgE).1 hd1 hzo
    · rw [P.botOwner_dst hi, Option.some.injEq] at ho; subst ho
      obtain ⟨hgE, _, hd2⟩ := hg i hi
      rw [fdst i hi]; exact P.den_up hs hG (hG.edges _ hgE).2 hd2 hzo
    · rw [P.botOwner_core hh, Option.some.injEq] at ho; subst ho
      obtain ⟨hcl, hcd⟩ := hc h hh
      rw [fcore h hh]; exact P.den_up hs hG hcl hcd hzo
  unfold Ans at h ⊢
  rw [P.RouteP_leaves (P.bot_completes hr)] at h
  refine RouteP.map f ?_ ?_ ?_ h
  · intro e he
    simp only [bot, botE, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp only
    rw [fsrc i hi, fdst i hi]; exact (hg i hi).1
  · rintro a ⟨⟨x, hx, hd⟩, ha⟩; exact ⟨x, hx, hden x a ha hd⟩
  · rintro a ⟨⟨x, hx, hd⟩, ha⟩; exact ⟨x, hx, hden x a ha hd⟩

/-- **Possible no, by one search on the bottom** (resolved presentations). -/
theorem possNo_iff (hs : P.struct = true) (hr : P.resolved = true) (S T : List Nat) (ℓ : Nat) :
    (∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ) ↔ ¬ P.Ans P.bot S T ℓ := by
  constructor
  · rintro ⟨G, hG, hn⟩ hb; exact hn (P.bot_ans hs hr hG hb)
  · intro hn; exact ⟨_, P.bot_completes hr, hn⟩

/-! ## Executable answers -/

def topSet (S : List Nat) : List Nat := P.holders.filter (fun h => S.any (fun x => decide (x ∈ P.ups h)))

def botSet (S : List Nat) : List Nat := P.botLeaves.filter (fun a => S.any (fun x => P.denB P.bot x a))

theorem top_edges : ∀ e ∈ P.topE, e.1 ∈ P.topLeaves ∧ e.2 ∈ P.topLeaves :=
  fun e he => ⟨((P.mem_topE).1 he).1, ((P.mem_topE).1 he).2.1⟩

theorem ans_top_iff (S T : List Nat) (ℓ : Nat) :
    P.Ans P.top S T ℓ ↔ routeB P.topE (P.topSet S) (P.topSet T) ℓ = true := by
  rw [routeB_iff]
  unfold Ans
  apply RouteP.congr_on (L := P.topLeaves) P.top_edges
  · intro a _
    simp only [topSet, List.mem_filter, List.any_eq_true, decide_eq_true_eq, P.den_top]
    constructor
    · rintro ⟨x, hx, h1, h2⟩; exact ⟨h1, x, hx, h2⟩
    · rintro ⟨h1, x, hx, h2⟩; exact ⟨x, hx, h1, h2⟩
  · intro a _
    simp only [topSet, List.mem_filter, List.any_eq_true, decide_eq_true_eq, P.den_top]
    constructor
    · rintro ⟨x, hx, h1, h2⟩; exact ⟨h1, x, hx, h2⟩
    · rintro ⟨h1, x, hx, h2⟩; exact ⟨x, hx, h1, h2⟩

theorem bot_edges : ∀ e ∈ P.botE, e.1 ∈ P.botLeaves ∧ e.2 ∈ P.botLeaves := by
  intro e he
  simp only [botE, List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he
  exact ⟨(P.mem_botLeaves).2 (Or.inl ⟨i, hi, Or.inl rfl⟩),
    (P.mem_botLeaves).2 (Or.inl ⟨i, hi, Or.inr rfl⟩)⟩

theorem ans_bot_iff (S T : List Nat) (ℓ : Nat) :
    P.Ans P.bot S T ℓ ↔ routeB P.botE (P.botSet S) (P.botSet T) ℓ = true := by
  rw [routeB_iff]
  unfold Ans
  apply RouteP.congr_on (L := P.botLeaves) P.bot_edges
  · intro a ha; simp [botSet, ha, P.denB_iff]
  · intro a ha; simp [botSet, ha, P.denB_iff]

/-- Outcomes, pairwise distinct. -/
inductive Out where
  /-- the question is outside the supported class, or a needed interpretation is missing -/
  | unsupported (why : String)
  /-- the declarations are jointly unsatisfiable -/
  | noAdmissible
  /-- exact: one realized completion answers yes and one answers no -/
  | underdetermined
  /-- exact: every completion gives this answer, and there is a completion -/
  | determined (b : Bool)
  /-- resource refusal (more alternatives than the declared budget): not a semantic verdict -/
  | refused (budget : Nat)
  deriving Repr, DecidableEq

/-- Whether an outcome is a declined (unsupported) question. -/
def Out.unsup : Out → Bool
  | .unsupported _ => true
  | _ => false

/-- Endpoints must be declared referents known to exist (the route question presupposes them). -/
def endpointsOK (S T : List Nat) : Bool :=
  (S ++ T).all (fun x => decide (x ∈ P.refs) && !decide (x ∈ P.unsettled))

/-- The reason given when yes is possible but the presentation is not `resolved`, so `no` is not
decided here.  `resolved` has two parts with different remedies, and the message names both
rather than advising splitting when no attachment can be split: a known connection attached to a
closed whole is split into exact alternatives (`askAlts`); unsettled existence where the bottom
completion needs it — a known connection with an endpoint of unsettled existence, or a settled
referent with no settled holder below it (e.g. a closed whole all of whose parts are of unsettled
existence) — needs existence evidence.  When no attachment can be split (`splitStep = none`), a
question `ask` declines stays unsupported at every fuel and positive budget
(`Form.Pres.askAlts_noSplit_unsupported`).  When an attachment can also be split, splitting
does not settle existence either (attaching changes known connections only, not `unsettled`); that
is read off the definitions and is not proved as a theorem. -/
def msgUnresolved : String :=
  "yes is possible; the presentation is not resolved, so whether no is possible is not decided \
  here.  If a known connection is attached to a closed whole, split the attachment into exact \
  alternatives (askAlts).  If instead existence is unsettled where it matters (a known connection \
  to a referent of unsettled existence, or a settled closed whole whose parts are all of unsettled \
  existence), splitting cannot help: supply existence evidence (establish / normalize)"

/-- Every number mentioned by the presentation is a declared referent. -/
def mentionsOK : Bool :=
  P.parent.all (fun q => decide (q.1 ∈ P.refs) && decide (q.2 ∈ P.refs)) &&
  P.openI.all (fun x => decide (x ∈ P.refs)) && P.closedB.all (fun x => decide (x ∈ P.refs)) &&
  P.unsettled.all (fun x => decide (x ∈ P.refs)) &&
  (P.known ++ P.possible ++ P.excluded).all
    (fun e => decide (e.1 ∈ P.refs) && decide (e.2 ∈ P.refs))

/-- Well-formed declarations: everything mentioned is declared, containment is sane and
terminating, and each part has one declared whole.  Malformed declarations (for instance a
connection naming an undeclared endpoint) are declined, never reported as contradictory evidence. -/
def wellDeclared : Bool :=
  P.mentionsOK && P.struct && P.term && decide (P.parent.map Prod.fst).Nodup

def msgMalformed : String :=
  "malformed declarations: an undeclared referent is mentioned, containment is insane or \
  non-terminating, or a part has two declared wholes"

theorem wellDeclared_struct (h : P.wellDeclared = true) : P.struct = true := by
  simp only [wellDeclared, Bool.and_eq_true] at h; exact h.1.1.2

theorem wellDeclared_mentions (h : P.wellDeclared = true) : P.mentionsOK = true := by
  simp only [wellDeclared, Bool.and_eq_true] at h; exact h.1.1.1

theorem wellDeclared_term (h : P.wellDeclared = true) : P.term = true := by
  simp only [wellDeclared, Bool.and_eq_true] at h; exact h.1.2

/-- **The executable procedure** for one presentation: at most two searches. -/
def ask (S T : List Nat) (ℓ : Nat) : Out :=
  if !P.endpointsOK S T then .unsupported "an endpoint is not a declared referent known to exist"
  else if !P.wellDeclared then .unsupported msgMalformed
  else if !(P.presOK && P.knownOK) then .noAdmissible
  else if !routeB P.topE (P.topSet S) (P.topSet T) ℓ then .determined false
  else if !(P.struct && P.resolved) then
    .unsupported msgUnresolved
  else if routeB P.botE (P.botSet S) (P.botSet T) ℓ then .determined true
  else .underdetermined

theorem ask_ne_refused (S T : List Nat) (ℓ b : Nat) : P.ask S T ℓ ≠ .refused b := by
  unfold ask
  split; · simp
  split; · simp
  split; · simp
  split; · simp
  split; · simp
  split <;> simp

theorem ask_noAdmissible {S T : List Nat} {ℓ : Nat} (h : P.ask S T ℓ = .noAdmissible) :
    ¬ ∃ G, P.Completes G := by
  rw [P.nonempty_iff]
  unfold ask at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hc; simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hc
    rintro ⟨h1, h2⟩; rcases hc with hc | hc <;> simp_all
  · split at h; · cases h
    split at h; · cases h
    split at h <;> cases h

theorem ask_determined {S T : List Nat} {ℓ : Nat} {b : Bool} (h : P.ask S T ℓ = .determined b) :
    (∃ G, P.Completes G) ∧ ∀ G, P.Completes G → (P.Ans G S T ℓ ↔ b = true) := by
  unfold ask at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i _ hc
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hc
  have hne : ∃ G, P.Completes G := ⟨_, P.top_completes hc.1 hc.2⟩
  split at h
  · rename_i ht
    simp only [Option.some.injEq, Out.determined.injEq] at h; subst h
    refine ⟨hne, fun G hG => ⟨fun ha => ?_, fun h => by cases h⟩⟩
    have := (P.ans_top_iff S T ℓ).1 (P.ans_top hG ha); simp_all
  · split at h; · cases h
    rename_i ht hsr
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hsr
    split at h
    · rename_i hb
      simp only [Out.determined.injEq] at h; subst h
      exact ⟨hne, fun G hG => ⟨fun _ => rfl,
        fun _ => P.bot_ans hsr.1 hsr.2 hG ((P.ans_bot_iff S T ℓ).2 hb)⟩⟩
    · cases h

theorem ask_underdetermined {S T : List Nat} {ℓ : Nat} (h : P.ask S T ℓ = .underdetermined) :
    P.Completes P.top ∧ P.Ans P.top S T ℓ ∧ P.Completes P.bot ∧ ¬ P.Ans P.bot S T ℓ := by
  unfold ask at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i _ hc
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hc
  split at h; · cases h
  rename_i ht
  simp only [Bool.not_eq_true', Bool.not_eq_false] at ht
  split at h; · cases h
  rename_i hsr
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hsr
  split at h; · cases h
  rename_i hb
  simp only [Bool.not_eq_true] at hb
  exact ⟨P.top_completes hc.1 hc.2, (P.ans_top_iff S T ℓ).2 ht, P.bot_completes hsr.2,
    fun h' => by have := (P.ans_bot_iff S T ℓ).1 h'; simp_all⟩

/-- **Completeness of the classification**: on supported inputs (declared, existing endpoints;
well-declared, resolved), `ask` never declines. -/
theorem ask_supported {S T : List Nat} {ℓ : Nat} (he : P.endpointsOK S T = true)
    (hw : P.wellDeclared = true) (hs : P.struct = true) (hr : P.resolved = true) :
    ∀ why, P.ask S T ℓ ≠ .unsupported why := by
  intro why h
  unfold ask at h
  simp only [he, hw, Bool.not_true, Bool.false_eq_true, ite_false, hs, hr, Bool.and_self] at h
  split at h; · cases h
  split at h; · cases h
  split at h <;> cases h

end Pres
end Form
