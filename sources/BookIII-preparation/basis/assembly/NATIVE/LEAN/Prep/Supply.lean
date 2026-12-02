import Prep.Request

/-!
# Prep.Supply — inspectable supplies of meaning, and the representations *constructed* from them

A `Supply` is **data** a caller (for instance an inspection method) hands over to give a relation
slot a meaning.  It contains primitive facts only — a bearer table; a selection of the
organization's blob edges with, for each, the condition under which that edge carries the
relation, a step bound and a descent rule.  It contains **no formula for the slot, no answer
table and no proof**.  Two things are then defined *independently of each other*:

* `Supply.Sem` — the declarative meaning of the relation, over interpretations, the declarative
  Harel constituency `FinHigraph.ConstituentOf` (σ* via `ReflTransGen`) and an inductive
  gated walk `GWalk`.  It mentions no formula.  It does use one executable helper, the
  admitted-edge filter `Descent.edgesOf` (shared with the construction); `mem_edgesOf` states
  what that filter means as a proposition.
* `Supply.compile` — the formula that preparation **constructs** from the supply and the
  input's organization.

`compile_correct` proves them equal for every input, interpretation, law list and environment.
The formula is constructed by `compile`, not by the supplier (contrast `Cascade.Vocab`, where the
supplier hands over `translate` *and* its proof `correct`).

## Harel content actually used — and what is merely supplied

For `link edges ℓ dm`, two descriptions `x`, `y` are related when `x` refers to a bearer `b`,
`y` to a bearer `c`; some blob `a` with `b` among its σ*-constituents and some blob `z` with `c`
among its σ*-constituents are joined by a walk of **at least one** and at most `ℓ` admitted
supplied edges, every one of whose gates holds **in the same interpretation**.

* **Hierarchy (σ\*)** enters through constituency at the two ends of a walk: an edge drawn at a
  *whole* reaches the bearers of its atomic descendants only under `Descent.all`.
* **Edges are blob-to-blob (set-to-set).**  Harel 1988 leaves the member-level reading of a
  whole-level edge to the application, and names the all-to-all reading as common but optional.
  That choice is therefore a field of the supply (`Descent`): `all` is all-to-all descent at the
  ends; `atomic` admits only supplied edges both of whose blobs are atomic.
* **Edge meaning is application-supplied**: which edges carry the relation, and when (`Gate`).
  The organization's edges are untyped, so the *selection* is not derived from Harel structure;
  the organization only whitelists it (`Prep.Supply.problems`).  `GWalk` walks the *admitted
  supplied* edge list; no theorem here relates it to `Cascade.FinHigraph.Walk` or to the
  `reaches` atom.
* π (orthogonal components) is **not** used by this construction; it remains available to
  requests through the core `member` / `inComponent` atoms in `base` formulas.

## Two constructions for one meaning

`linkFml` uses a backward frontier (`back1`) when no admitted edge is gated, and a bounded
unrolling (`gReach1`) otherwise; the switch is syntactic (`allAlways`), so a single gated edge
unrolls the whole link.  The unrolling is a formula *tree*: its size grows like (out-degree)^ℓ
per endpoint pair.  Both are proved exact for the same `Sem` (`linkFml_correct`).  The
exponential growth is a property of **this construction**, not of the relation: when no admitted
edge is gated the backward frontier gives a formula of size `O(n²)` (`linkFml_size_static`), and
no sub-exponential construction for gated links is given here.
-/

namespace Prep
open Cascade Inquiry Cascade.FinHigraph

/-! ## Gates: conditions under which an edge carries the relation -/

/-- A gate is a condition on attributes of *declared descriptions* (e.g. "the valve is open").
Its terms are description literals, so its meaning does not depend on bound variables.
`attr a d v` requires `d` to refer; hence `not (attr a d true)` holds when `d` fails to refer
(it is not the same as `attr a d false`).  Two supplied edges with the same endpoints and
different gates act as one edge gated by their disjunction. -/
inductive Gate where
  | always
  | attr (a d : Nat) (v : Bool)
  | not (g : Gate)
  | and (g h : Gate)
  | or (g h : Gate)
  deriving Repr, Inhabited, DecidableEq

/-- Declarative meaning of a gate in an interpretation (no formula involved). -/
def Gate.Holds (W : World) : Gate → Prop
  | .always => True
  | .attr a d v => ∃ b, W.ref d = some b ∧ W.val a b = v
  | .not g => ¬ g.Holds W
  | .and g h => g.Holds W ∧ h.Holds W
  | .or g h => g.Holds W ∨ h.Holds W

/-- The formula of a gate. -/
def Gate.toFml : Gate → Fml
  | .always => .tt
  | .attr a d v => .attrIs a (.d d) v
  | .not g => .not g.toFml
  | .and g h => .and g.toFml h.toFml
  | .or g h => .or g.toFml h.toFml

/-- Descriptions a gate mentions. -/
def Gate.descs : Gate → List Nat
  | .always => []
  | .attr _ d _ => [d]
  | .not g => g.descs
  | .and g h => g.descs ++ h.descs
  | .or g h => g.descs ++ h.descs

def Gate.isAlways : Gate → Bool
  | .always => true
  | _ => false

theorem fsem_tt (I : Input) (W : World) (L : List Law) (env : List Nat) :
    fsem I W L env .tt ↔ True := by rw [fsem]

theorem fsem_ff (I : Input) (W : World) (L : List Law) (env : List Nat) :
    fsem I W L env .ff ↔ False := by rw [fsem]

theorem Gate.fsem_toFml (I : Input) (W : World) (L : List Law) (env : List Nat) :
    ∀ g : Gate, fsem I W L env g.toFml ↔ g.Holds W
  | .always => by simp only [Gate.toFml, Gate.Holds]; exact fsem_tt I W L env
  | .attr a d v => by simp only [Gate.toFml, Gate.Holds]; rw [fsem]; rfl
  | .not g => by simp only [Gate.toFml, Gate.Holds]; rw [fsem_not, Gate.fsem_toFml I W L env g]
  | .and g h => by
    simp only [Gate.toFml, Gate.Holds]
    rw [fsem_and, Gate.fsem_toFml I W L env g, Gate.fsem_toFml I W L env h]
  | .or g h => by
    simp only [Gate.toFml, Gate.Holds]
    rw [fsem_or, Gate.fsem_toFml I W L env g, Gate.fsem_toFml I W L env h]

/-! ## Supplies -/

/-- A supplied, gated blob edge (endpoints are blob indices of the input's organization). -/
structure GEdge where
  src : Nat
  dst : Nat
  gate : Gate
  deriving Repr, Inhabited

/-- How a blob-level edge reaches bearers: Harel leaves this to the application. -/
inductive Descent where
  /-- all-to-all: every σ*-constituent of the source blob relates to every one of the target. -/
  | all
  /-- only edges drawn between the atomic blobs that hold the bearers count. -/
  | atomic
  deriving Repr, Inhabited, DecidableEq

/-- Supplied meaning data for one relation slot. -/
inductive Supply where
  /-- unary: the argument refers to one of the listed bearers (a positional / zone table).
  The listed bearers are not checked against the organization or the candidate lists. -/
  | table (bs : List Nat)
  /-- binary: a gated organizational link of at least one and at most `ℓ` admitted supplied
  edges. -/
  | link (edges : List GEdge) (ℓ : Nat) (dm : Descent)
  deriving Repr, Inhabited

def Supply.arity : Supply → Nat
  | .table _ => 1
  | .link _ _ _ => 2

/-- A walk of exactly `k` supplied edges all of whose gates hold in `W`. -/
inductive GWalk (W : World) (n : Nat) (edges : List GEdge) : Nat → Fin n → Fin n → Prop
  | nil (a : Fin n) : GWalk W n edges 0 a a
  | cons {k : Nat} {a m z : Fin n} (e : GEdge) :
      e ∈ edges → e.src = a.val → e.dst = m.val → e.gate.Holds W →
      GWalk W n edges k m z → GWalk W n edges (k + 1) a z

/-- A blob index as a `Fin`, when in range. -/
def toFin? (n x : Nat) : Option (Fin n) := if h : x < n then some ⟨x, h⟩ else none

theorem toFin?_eq_some {n x : Nat} {m : Fin n} : toFin? n x = some m ↔ x = m.val := by
  unfold toFin?
  split
  · rename_i h
    constructor
    · intro e; cases e; rfl
    · intro e; subst e; rfl
  · rename_i h
    constructor
    · intro e; cases e
    · intro e; subst e; exact absurd m.isLt h

/-- Which blobs may serve as endpoints under a descent rule. -/
def Descent.Allows (O : Org) : Descent → Fin O.n → Prop
  | .all, _ => True
  | .atomic, a => O.H.sub a = []

def Descent.allows (O : Org) : Descent → Fin O.n → Bool
  | .all, _ => true
  | .atomic, a => (O.H.sub a).isEmpty

theorem Descent.allows_iff (O : Org) (dm : Descent) (a : Fin O.n) :
    dm.allows O a = true ↔ dm.Allows O a := by
  cases dm <;> simp [Descent.allows, Descent.Allows]

/-- Which supplied edges a descent rule admits.  Under `atomic` **every edge of a walk** must
join two atomic blobs, so a walk never passes through a whole.  (Constraining only the two end
blobs would not suffice: a two-step walk could then pass through a non-atomic blob.) -/
def Descent.edgeOK (O : Org) : Descent → GEdge → Bool
  | .all, _ => true
  | .atomic, e =>
    match toFin? O.n e.src, toFin? O.n e.dst with
    | some a, some z => (O.H.sub a).isEmpty && (O.H.sub z).isEmpty
    | _, _ => false

/-- The supplied edges a descent rule admits. -/
def Descent.edgesOf (O : Org) (dm : Descent) (edges : List GEdge) : List GEdge :=
  edges.filter (dm.edgeOK O)

/-- **What the admitted-edge filter means** (declaratively): a supplied edge is admitted iff
the descent rule is `all`, or both of its blobs exist and are atomic. -/
theorem mem_edgesOf (O : Org) (dm : Descent) (edges : List GEdge) (e : GEdge) :
    e ∈ dm.edgesOf O edges ↔
      e ∈ edges ∧ (dm = .all ∨ ∃ a z : Fin O.n, e.src = a.val ∧ e.dst = z.val ∧
        O.H.sub a = [] ∧ O.H.sub z = []) := by
  unfold Descent.edgesOf
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  cases dm with
  | all => simp [Descent.edgeOK]
  | atomic =>
    simp only [Descent.edgeOK, reduceCtorEq, false_or]
    constructor
    · intro h
      split at h
      · rename_i a z ha hz
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        exact ⟨a, z, toFin?_eq_some.mp ha, toFin?_eq_some.mp hz, h.1, h.2⟩
      · cases h
    · rintro ⟨a, z, ha, hz, h1, h2⟩
      rw [toFin?_eq_some.mpr ha, toFin?_eq_some.mpr hz]
      simp [h1, h2]

/-- **The declarative meaning of a binary link** (on evaluated descriptions `x`, `y`): `x` and
`y` refer to bearers `b`, `c`; `b` is a σ*-constituent of a blob `a` and `c` of a blob `z`, both
allowed by the descent rule; and there is a walk from `a` to `z` of **at least one** and at most
`ℓ` admitted supplied edges whose gates all hold in `W`.

*At least one edge.*  If the empty walk were allowed, then under `Descent.all` any two bearers
sharing a containing blob would be linked by every supply, including the empty one.  With the
requirement, every link uses a supplied edge (`not_linkSem_nil`, `linkSem_uses_edge`).

*Descent happens at the two ends only.*  Under `Descent.all` and `ℓ ≥ 2` this relation is in
general not the composition of its one-step relation: a walk does not descend into a blob and
re-ascend from a different constituent between edges. -/
def LinkSem (edges : List GEdge) (ℓ : Nat) (dm : Descent) (I : Input) (W : World)
    (x y : Nat) : Prop :=
  ∃ b c, W.ref x = some b ∧ W.ref y = some c ∧
    ∃ a z : Fin I.org.n, dm.Allows I.org a ∧ dm.Allows I.org z ∧
      ConstituentOf I.org.H I.org.μ a b ∧ ConstituentOf I.org.H I.org.μ z c ∧
      ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ GWalk W I.org.n (dm.edgesOf I.org edges) k a z

/-- **The declarative meaning of a supply.**  A supply applied to the wrong number of arguments
means nothing (`False`); there is no default argument. -/
def Supply.Sem : Supply → SlotSem
  | .table bs, _, W, [x] => ∃ b, W.ref x = some b ∧ b ∈ bs
  | .link edges ℓ dm, I, W, [x, y] => LinkSem edges ℓ dm I W x y
  | _, _, _, _ => False

/-- No walk of length ≥ 1 exists over an empty edge list. -/
theorem not_gwalk_nil_edges (W : World) {n k : Nat} {a z : Fin n}
    (h : GWalk W n [] (k + 1) a z) : False := by
  cases h with
  | cons e he _ _ _ _ => cases he

/-- **A link needs a supplied edge**: with an empty supplied list nothing is related. -/
theorem not_linkSem_nil (ℓ : Nat) (dm : Descent) (I : Input) (W : World) (x y : Nat) :
    ¬ LinkSem [] ℓ dm I W x y := by
  rintro ⟨b, c, _, _, a, z, _, _, _, _, k, hk1, _, hw⟩
  have he : dm.edgesOf I.org [] = [] := rfl
  rw [he] at hw
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact not_gwalk_nil_edges W hw

/-- **A vacuous link relates nothing**: if the step bound is 0 or the descent rule admits none
of the supplied edges, the relation is empty.  (`Prep.prepare` reports such a supply as
`vacuousLink` instead of answering "no": it treats it as a defective supply.  The relation
itself is perfectly determinate — the empty one.) -/
theorem not_linkSem_vacuous (edges : List GEdge) (ℓ : Nat) (dm : Descent) (I : Input)
    (W : World) (x y : Nat) (h : ℓ = 0 ∨ (dm.edgesOf I.org edges).isEmpty = true) :
    ¬ LinkSem edges ℓ dm I W x y := by
  rintro ⟨b, c, _, _, a, z, _, _, _, _, k, hk1, hk2, hw⟩
  rcases h with h | h
  · omega
  · rw [List.isEmpty_iff.mp h] at hw
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact not_gwalk_nil_edges W hw

/-- **Every link uses a supplied edge whose gate holds.** -/
theorem linkSem_uses_edge (edges : List GEdge) (ℓ : Nat) (dm : Descent) (I : Input) (W : World)
    (x y : Nat) (h : LinkSem edges ℓ dm I W x y) : ∃ e ∈ edges, e.gate.Holds W := by
  obtain ⟨b, c, _, _, a, z, _, _, _, _, k, hk1, _, hw⟩ := h
  cases hw with
  | nil => omega
  | cons e he _ _ hg _ => exact ⟨e, (List.mem_filter.mp he).1, hg⟩

/-! ## Construction 1: bounded unrolling (general, gated) -/

/-- Successor steps out of blob `a`: gate and target of every supplied edge leaving `a`. -/
def stepsFrom (n : Nat) (edges : List GEdge) (a : Fin n) : List (Gate × Fin n) :=
  (edges.filter (fun e => e.src == a.val)).filterMap
    (fun e => (toFin? n e.dst).map (fun m => (e.gate, m)))

theorem mem_stepsFrom {n : Nat} {edges : List GEdge} {a : Fin n} {p : Gate × Fin n} :
    p ∈ stepsFrom n edges a ↔ ∃ e ∈ edges, e.src = a.val ∧ e.dst = p.2.val ∧ e.gate = p.1 := by
  unfold stepsFrom
  simp only [List.mem_filterMap, List.mem_filter, beq_iff_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨e, ⟨he, hs⟩, m, hm, rfl⟩
    exact ⟨e, he, hs, toFin?_eq_some.mp hm, rfl⟩
  · rintro ⟨e, he, hs, hd, hg⟩
    refine ⟨e, ⟨he, hs⟩, p.2, toFin?_eq_some.mpr hd, ?_⟩
    rw [hg]

/-- The formula "`a` reaches `z` by at most `k` gated supplied edges, possibly none" (a formula
tree): `a` is `z`, or some supplied edge out of `a` is active and its target reaches `z` within
`k-1`.  (There is no separate "stay at `a`" disjunct: it would be redundant and would double the
tree at every level even for out-degree 1.) -/
def gReach (n : Nat) (edges : List GEdge) (z : Fin n) : Nat → Fin n → Fml
  | 0, a => if a = z then .tt else .ff
  | k + 1, a =>
    if a = z then .tt
    else ((stepsFrom n edges a).map
      (fun p => Fml.and p.1.toFml (gReach n edges z k p.2))).foldr Fml.or .ff

theorem fsem_gReach (I : Input) (W : World) (L : List Law) (env : List Nat) {n : Nat}
    (edges : List GEdge) (z : Fin n) :
    ∀ (k : Nat) (a : Fin n),
      fsem I W L env (gReach n edges z k a) ↔ ∃ j, j ≤ k ∧ GWalk W n edges j a z
  | 0, a => by
    simp only [gReach]
    split
    · rename_i h
      subst h
      rw [fsem_tt]
      exact ⟨fun _ => ⟨0, le_refl _, GWalk.nil _⟩, fun _ => trivial⟩
    · rename_i h
      rw [fsem_ff]
      constructor
      · exact False.elim
      · rintro ⟨j, hj, hw⟩
        have hj0 : j = 0 := by omega
        subst hj0
        cases hw
        exact h rfl
  | k + 1, a => by
    rw [gReach]
    split
    · rename_i h
      subst h
      rw [fsem_tt]
      exact ⟨fun _ => ⟨0, by omega, GWalk.nil _⟩, fun _ => trivial⟩
    · rename_i h
      rw [fsem_orFold]
      constructor
      · rintro ⟨p, hp, hf⟩
        rw [fsem_and, Gate.fsem_toFml, fsem_gReach I W L env edges z k p.2] at hf
        obtain ⟨hg, j, hj, hw⟩ := hf
        obtain ⟨e, he, hs, hd, hge⟩ := mem_stepsFrom.mp hp
        exact ⟨j + 1, by omega, GWalk.cons e he hs hd (by rw [hge]; exact hg) hw⟩
      · rintro ⟨j, hj, hw⟩
        cases hw with
        | nil => exact absurd rfl h
        | @cons j' _ m _ e he hs hd hg hw' =>
          refine ⟨(e.gate, m), mem_stepsFrom.mpr ⟨e, he, hs, hd, rfl⟩, ?_⟩
          rw [fsem_and, Gate.fsem_toFml, fsem_gReach I W L env edges z k m]
          exact ⟨hg, j', by omega, hw'⟩

/-- "`a` reaches `z` by **at least one** and at most `ℓ` gated supplied edges": a first active
edge, then at most `ℓ-1` more. -/
def gReach1 (n : Nat) (edges : List GEdge) (z : Fin n) (ℓ : Nat) (a : Fin n) : Fml :=
  match ℓ with
  | 0 => .ff
  | k + 1 => ((stepsFrom n edges a).map
      (fun p => Fml.and p.1.toFml (gReach n edges z k p.2))).foldr Fml.or .ff

theorem fsem_gReach1 (I : Input) (W : World) (L : List Law) (env : List Nat) {n : Nat}
    (edges : List GEdge) (z : Fin n) (ℓ : Nat) (a : Fin n) :
    fsem I W L env (gReach1 n edges z ℓ a) ↔ ∃ j, 1 ≤ j ∧ j ≤ ℓ ∧ GWalk W n edges j a z := by
  cases ℓ with
  | zero =>
    simp only [gReach1]
    rw [fsem_ff]
    constructor
    · exact False.elim
    · rintro ⟨j, h1, h2, _⟩; omega
  | succ k =>
    simp only [gReach1]
    rw [fsem_orFold]
    constructor
    · rintro ⟨p, hp, hf⟩
      rw [fsem_and, Gate.fsem_toFml, fsem_gReach I W L env edges z k p.2] at hf
      obtain ⟨hg, j, hj, hw⟩ := hf
      obtain ⟨e, he, hs, hd, hge⟩ := mem_stepsFrom.mp hp
      exact ⟨j + 1, by omega, by omega, GWalk.cons e he hs hd (by rw [hge]; exact hg) hw⟩
    · rintro ⟨j, h1, h2, hw⟩
      cases hw with
      | nil => omega
      | @cons j' _ m _ e he hs hd hg hw' =>
        refine ⟨(e.gate, m), mem_stepsFrom.mpr ⟨e, he, hs, hd, rfl⟩, ?_⟩
        rw [fsem_and, Gate.fsem_toFml, fsem_gReach I W L env edges z k m]
        exact ⟨hg, j', by omega, hw'⟩

/-! ## Construction 2: backward frontier (ungated edges, polynomial) -/

/-- Blobs from which `z` is reachable within `k` supplied edges (possibly none), ignoring gates. -/
def back (n : Nat) (edges : List GEdge) (z : Fin n) : Nat → List (Fin n)
  | 0 => [z]
  | k + 1 =>
    -- `B` is bound once: without this sharing the compiled code would recompute the frontier
    -- for `k` for every blob and every edge, which is exponential in `k`.
    let B := back n edges z k
    (List.finRange n).filter (fun a =>
      decide (a ∈ B) || edges.any (fun e => e.src == a.val && B.any (fun m => e.dst == m.val)))

/-- Blobs from which `z` is reachable by **at least one** and at most `ℓ` supplied edges. -/
def back1 (n : Nat) (edges : List GEdge) (z : Fin n) (ℓ : Nat) : List (Fin n) :=
  match ℓ with
  | 0 => []
  | k + 1 =>
    let B := back n edges z k
    (List.finRange n).filter (fun a =>
      edges.any (fun e => e.src == a.val && B.any (fun m => e.dst == m.val)))

/-- Every supplied edge is ungated. -/
def allAlways (edges : List GEdge) : Bool := edges.all (fun e => e.gate.isAlways)

theorem holds_of_allAlways {edges : List GEdge} (h : allAlways edges = true) (W : World)
    {e : GEdge} (he : e ∈ edges) : e.gate.Holds W := by
  have := List.all_eq_true.mp h e he
  cases hg : e.gate <;> simp_all [Gate.isAlways, Gate.Holds]

theorem mem_back (W : World) {n : Nat} {edges : List GEdge} (hall : allAlways edges = true)
    (z : Fin n) :
    ∀ (k : Nat) (a : Fin n), a ∈ back n edges z k ↔ ∃ j, j ≤ k ∧ GWalk W n edges j a z
  | 0, a => by
    simp only [back, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_refl _, GWalk.nil _⟩
    · rintro ⟨j, hj, hw⟩
      have hj0 : j = 0 := by omega
      subst hj0
      cases hw
      rfl
  | k + 1, a => by
    simp only [back, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (h | ⟨e, he, hs, m, hm, hd⟩)
      · obtain ⟨j, hj, hw⟩ := (mem_back W hall z k a).mp h
        exact ⟨j, by omega, hw⟩
      · obtain ⟨j, hj, hw⟩ := (mem_back W hall z k m).mp hm
        exact ⟨j + 1, by omega, GWalk.cons e he hs hd (holds_of_allAlways hall W he) hw⟩
    · rintro ⟨j, hj, hw⟩
      cases hw with
      | nil => exact Or.inl ((mem_back W hall _ k _).mpr ⟨0, by omega, GWalk.nil _⟩)
      | @cons j' _ m _ e he hs hd hg hw' =>
        exact Or.inr ⟨e, he, hs, m, (mem_back W hall z k m).mpr ⟨j', by omega, hw'⟩, hd⟩

theorem mem_back1 (W : World) {n : Nat} {edges : List GEdge} (hall : allAlways edges = true)
    (z : Fin n) (ℓ : Nat) (a : Fin n) :
    a ∈ back1 n edges z ℓ ↔ ∃ j, 1 ≤ j ∧ j ≤ ℓ ∧ GWalk W n edges j a z := by
  cases ℓ with
  | zero =>
    simp only [back1, List.not_mem_nil, false_iff]
    rintro ⟨j, h1, h2, _⟩; omega
  | succ k =>
    simp only [back1, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨e, he, hs, m, hm, hd⟩
      obtain ⟨j, hj, hw⟩ := (mem_back W hall z k m).mp hm
      exact ⟨j + 1, by omega, by omega,
        GWalk.cons e he hs hd (holds_of_allAlways hall W he) hw⟩
    · rintro ⟨j, h1, h2, hw⟩
      cases hw with
      | nil => omega
      | @cons j' _ m _ e he hs hd hg hw' =>
        exact ⟨e, he, hs, m, (mem_back W hall z k m).mpr ⟨j', by omega, hw'⟩, hd⟩

/-! ## The constructed link formula -/

theorem fsem_constituent_fin (I : Input) (W : World) (L : List Law) (env : List Nat)
    (a : Fin I.org.n) (t : Tm) :
    fsem I W L env (.constituent a.val t) ↔
      ∃ b, W.ref (t.eval env) = some b ∧ ConstituentOf I.org.H I.org.μ a b := by
  rw [fsem]
  constructor
  · rintro ⟨b, hb, _, hc⟩; exact ⟨b, hb, hc⟩
  · rintro ⟨b, hb, hc⟩; exact ⟨b, hb, a.isLt, hc⟩

/-- Endpoint pairs `(a, z)` to be tested (`es` = the admitted edges). -/
def linkPairs (O : Org) (es : List GEdge) (ℓ : Nat) (dm : Descent) :
    List (Fin O.n × Fin O.n) :=
  let ends := (List.finRange O.n).filter (dm.allows O)
  if allAlways es then
    ends.flatMap (fun z => ((back1 O.n es z ℓ).filter (dm.allows O)).map (fun a => (a, z)))
  else
    ends.flatMap (fun z => ends.map (fun a => (a, z)))

/-- The test formula for one endpoint pair. -/
def linkTest (O : Org) (es : List GEdge) (ℓ : Nat) (t u : Tm) (p : Fin O.n × Fin O.n) : Fml :=
  if allAlways es then
    .and (.constituent p.1.val t) (.constituent p.2.val u)
  else
    .and (.and (.constituent p.1.val t) (.constituent p.2.val u)) (gReach1 O.n es p.2 ℓ p.1)

/-- **The formula preparation constructs for a link.**  What preparation reads from the
organization here is: the number of blobs, which blobs are atomic, and (in `Supply.problems`)
its edge list.  The σ*/μ reasoning is *delegated* to the core `constituent` atom, whose
meaning is the declarative `ConstituentOf` and whose evaluation by the core procedure uses the
proved `Cascade.Org.constSet`. -/
def linkFml (O : Org) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm) : Fml :=
  ((linkPairs O (dm.edgesOf O edges) ℓ dm).map
    (linkTest O (dm.edgesOf O edges) ℓ t u)).foldr Fml.or .ff

theorem linkPairs_static {O : Org} {es : List GEdge} (h : allAlways es = true)
    (ℓ : Nat) (dm : Descent) :
    linkPairs O es ℓ dm =
      ((List.finRange O.n).filter (dm.allows O)).flatMap
        (fun z => ((back1 O.n es z ℓ).filter (dm.allows O)).map (fun a => (a, z))) := by
  simp [linkPairs, h]

theorem linkPairs_dynamic {O : Org} {es : List GEdge} (h : allAlways es = false)
    (ℓ : Nat) (dm : Descent) :
    linkPairs O es ℓ dm =
      ((List.finRange O.n).filter (dm.allows O)).flatMap
        (fun z => ((List.finRange O.n).filter (dm.allows O)).map (fun a => (a, z))) := by
  simp [linkPairs, h]

theorem linkTest_static {O : Org} {es : List GEdge} (h : allAlways es = true)
    (ℓ : Nat) (t u : Tm) (p : Fin O.n × Fin O.n) :
    linkTest O es ℓ t u p = .and (.constituent p.1.val t) (.constituent p.2.val u) := by
  simp [linkTest, h]

theorem linkTest_dynamic {O : Org} {es : List GEdge} (h : allAlways es = false)
    (ℓ : Nat) (t u : Tm) (p : Fin O.n × Fin O.n) :
    linkTest O es ℓ t u p =
      .and (.and (.constituent p.1.val t) (.constituent p.2.val u))
        (gReach1 O.n es p.2 ℓ p.1) := by
  simp [linkTest, h]

/-- **Exactness of the constructed link formula**, for both constructions. -/
theorem linkFml_correct (I : Input) (W : World) (L : List Law) (env : List Nat)
    (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm) :
    fsem I W L env (linkFml I.org edges ℓ dm t u) ↔
      LinkSem edges ℓ dm I W (t.eval env) (u.eval env) := by
  unfold linkFml LinkSem
  generalize Descent.edgesOf I.org dm edges = es
  rw [fsem_orFold]
  cases hall : allAlways es with
  | true =>
    -- backward frontier
    rw [linkPairs_static hall]
    simp only [linkTest_static hall, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, List.mem_map, Descent.allows_iff]
    constructor
    · rintro ⟨x, ⟨z, hzA, a, ⟨ha, haA⟩, rfl⟩, hf⟩
      rw [fsem_and, fsem_constituent_fin, fsem_constituent_fin] at hf
      obtain ⟨⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩ := hf
      exact ⟨b, c, hb, hc, a, z, haA, hzA, hcb, hcc, (mem_back1 W hall z ℓ a).mp ha⟩
    · rintro ⟨b, c, hb, hc, a, z, haA, hzA, hcb, hcc, hw⟩
      refine ⟨(a, z), ⟨z, hzA, a, ⟨(mem_back1 W hall z ℓ a).mpr hw, haA⟩, rfl⟩, ?_⟩
      rw [fsem_and, fsem_constituent_fin, fsem_constituent_fin]
      exact ⟨⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩
  | false =>
    -- bounded unrolling
    rw [linkPairs_dynamic hall]
    simp only [linkTest_dynamic hall, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, List.mem_map, Descent.allows_iff]
    constructor
    · rintro ⟨x, ⟨z, hzA, a, haA, rfl⟩, hf⟩
      rw [fsem_and, fsem_and, fsem_constituent_fin, fsem_constituent_fin, fsem_gReach1] at hf
      obtain ⟨⟨⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩, hw⟩ := hf
      exact ⟨b, c, hb, hc, a, z, haA, hzA, hcb, hcc, hw⟩
    · rintro ⟨b, c, hb, hc, a, z, haA, hzA, hcb, hcc, hw⟩
      refine ⟨(a, z), ⟨z, hzA, a, haA, rfl⟩, ?_⟩
      rw [fsem_and, fsem_and, fsem_constituent_fin, fsem_constituent_fin, fsem_gReach1]
      exact ⟨⟨⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩, hw⟩

/-! ## Compilation of a supply, and its exactness -/

/-- **The formula preparation constructs for a supplied slot.**  On an argument list of
the wrong length the result is `ff`, matching `Supply.Sem` (`False`); `Prep.prepare` never uses
that branch for a `ready` result, because an arity mismatch is reported as a need first. -/
def Supply.compile (I : Input) : Supply → List Tm → Fml
  | .table bs, [t] => (bs.map (fun b => Fml.refIs t b)).foldr Fml.or .ff
  | .link edges ℓ dm, [t, u] => linkFml I.org edges ℓ dm t u
  | _, _ => .ff

/-- **Exactness of compilation**: for every input, interpretation, law list and environment, the
constructed formula means exactly the supply's declarative meaning.  No hypothesis on the
supply, the organization or the arity is needed. -/
theorem Supply.compile_correct (I : Input) (W : World) (L : List Law) (env : List Nat)
    (s : Supply) (args : List Tm) :
    fsem I W L env (s.compile I args) ↔ s.Sem I W (args.map (Tm.eval env)) := by
  cases s with
  | table bs =>
    match args with
    | [] => exact fsem_ff I W L env
    | [t] =>
      show fsem I W L env ((bs.map (fun b => Fml.refIs t b)).foldr Fml.or .ff) ↔
        ∃ b, W.ref (t.eval env) = some b ∧ b ∈ bs
      rw [fsem_orFold]
      constructor
      · rintro ⟨b, hb, hf⟩; rw [fsem] at hf; exact ⟨b, hf, hb⟩
      · rintro ⟨b, hf, hb⟩; exact ⟨b, hb, by rw [fsem]; exact hf⟩
    | _ :: _ :: _ => exact fsem_ff I W L env
  | link edges ℓ dm =>
    match args with
    | [] => exact fsem_ff I W L env
    | [_] => exact fsem_ff I W L env
    | [t, u] => exact linkFml_correct I W L env edges ℓ dm t u
    | _ :: _ :: _ :: _ => exact fsem_ff I W L env

/-! ## Size of the constructed representation (proved for the polynomial construction)

These are theorems about the *actual* `compile` output, in the formula-size measure
`Cascade.Fml.size`.  They bound the representation handed to the evaluator; they are **not**
bounds on running time, and no polynomial bound is proved for the unrolled construction, whose
formula tree grows exponentially in `ℓ` when blobs have out-degree ≥ 2. -/

theorem length_back1_le {n : Nat} (edges : List GEdge) (z : Fin n) (ℓ : Nat) :
    (back1 n edges z ℓ).length ≤ n := by
  cases ℓ with
  | zero => simp [back1]
  | succ k =>
    simp only [back1]
    exact (List.length_filter_le _ _).trans (by simp)

theorem length_flatMap_le {α β : Type} (f : α → List β) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).length ≤ c) → (l.flatMap f).length ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := length_flatMap_le f c l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add h2 h1

/-- With ungated edges at most `n²` endpoint pairs are tested (`n` = number of blobs). -/
theorem linkPairs_length_static {O : Org} {es : List GEdge} (h : allAlways es = true)
    (ℓ : Nat) (dm : Descent) : (linkPairs O es ℓ dm).length ≤ O.n * O.n := by
  rw [linkPairs_static h]
  have h1 : ((List.finRange O.n).filter (dm.allows O)).length ≤ O.n :=
    (List.length_filter_le _ _).trans (by simp)
  refine (length_flatMap_le _ O.n _ (fun z _ => ?_)).trans (Nat.mul_le_mul_right _ h1)
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (length_back1_le es z ℓ)

/-- **Size bound, ungated link**: if every admitted edge is ungated, the constructed formula
has size at most `4·n² + 1`, independently of the step bound `ℓ` and of the number of supplied
edges.  (Formula *size* only: the time to compute it is not bounded here and grows with `ℓ`.) -/
theorem linkFml_size_static {O : Org} {edges : List GEdge} {dm : Descent}
    (h : allAlways (dm.edgesOf O edges) = true) (ℓ : Nat) (t u : Tm) :
    (linkFml O edges ℓ dm t u).size ≤ 4 * (O.n * O.n) + 1 := by
  unfold linkFml
  have hs := size_orFold (k := 3) (linkTest O (dm.edgesOf O edges) ℓ t u)
    (fun p => by rw [linkTest_static h]; simp [Fml.size]) (linkPairs O (dm.edgesOf O edges) ℓ dm)
  have hl := linkPairs_length_static (O := O) h ℓ dm
  omega

/-- **Size bound, table**: at most `2·|table| + 1`. -/
theorem table_size (I : Input) (bs : List Nat) (t : Tm) :
    ((Supply.table bs).compile I [t]).size ≤ 2 * bs.length + 1 := by
  show ((bs.map (fun b => Fml.refIs t b)).foldr Fml.or .ff).size ≤ _
  have := size_orFold (k := 1) (fun b => Fml.refIs t b) (fun _ => by simp [Fml.size]) bs
  omega

end Prep
