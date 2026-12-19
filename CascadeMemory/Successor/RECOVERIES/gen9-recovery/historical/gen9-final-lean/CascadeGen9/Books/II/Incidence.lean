import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.II.Routes
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Reach

/-!
# Book II · The organizational-relation field: membership, overlap, links, adjacency readings, routes,
# connectedness and disconnection over possible accounts (2March04)

STATUS: 2March04 Steward construction, proposed, **not seated**. Imports Book II `Routes` (and through it
`Relations`, `Organization`, Book I `Patterns`, `Lifting`) and the proposed Book I chapter `Reach`. No
location, orientation, physical direction, distance, geometry or physical law enters: "directed" means
only that an abstract relation is ordered.

## Why a new test language (and why a two-sorted vertex type)

2March01's `OrgFrame` and 2March02's `RelFrame` fix **one** whole per frame (`mem s b`: `b` belongs to *the*
whole), and their relations are between bearers of one sort. The Owner's field needs several wholes in one
account, nesting between wholes, and links of three type signatures (member–member, whole–whole,
member–whole), and asks about routes that alternate between members and wholes. A route is a chain of one
homogeneous step relation, so alternation needs one vertex type containing both sorts. The smallest such
construction is the sum `M ⊕ W` with the membership relation read as an undirected two-sorted step
(Book I `Reach.incStep`); the existing single-sort bearer relation cannot express "a member and a whole
are one step apart" without encoding wholes as bearers, which would erase the type distinction the Owner
asks to keep. The sum is used only for route grammars; every other relation keeps its own signature.

**Not the deferred interface incidence.** "Incidence" here is part–whole membership read as a two-sorted
step. It is **not** the interface incidence kept deferred at the Book II boundary (coverage B2-R13, map
X-04: ends, contacts, which part of an assembly makes a connection); no end, contact, side or position is
represented, and nothing here earns that construction.

## The account (`OrgAccount M W`), complete and fixed

For one account: `mem a w` (immediate membership: member `a` belongs to whole `w`), `sub v w` (`v` is an
immediate subwhole of `w`), and three optional primitive link relations `lmm` (member–member), `lww`
(whole–whole), `lmw` (member–whole), each ordered (directed) and uninterpreted. An undirected reading is
`OneStep.Connected` or the explicit pattern `LinksSymm`. A family is `F : σ → Prop` with `A : σ → OrgAccount
M W`. **Every inference that needs several facts uses one account `A s`** (all theorems below are stated
in one account or quantify over accounts with each account's own facts).

## Ledger of candidate relations (signature · primitive/derived · definition)

* Membership `mem : M → W → Prop` (primitive); containment `Contains : W → M → Prop` — a **definitional
  collapse** (argument flip, `contains_iff_mem`).
* Inherited membership `MemIn : M → W → Prop` (derived: immediate membership in a whole `Within` `w`,
  `Within` = reflexive-transitive `sub`).
* Co-membership `CoMem : M → M → Prop` (immediate, = Book I `Reach.CoIn mem`); inherited `CoMemIn`.
* Overlap `Overlap : W → W → Prop` (one shared immediate member, = `Reach.ShareIn mem`); `Overlap2` (two
  distinct shared members); `OverlapIn` (one shared inherited member); `SharedSub` (a common subwhole,
  reflexive `Within`).
* Primitive links `lmm`, `lww`, `lmw` (primitive, optional); `links` collects them on `M ⊕ W`.
* Adjacency readings (each a *named reading*, none installed as "adjacency"): `AdjPrim` (a primitive link),
  `AdjSharedMember` (wholes sharing a member: collapses with `Overlap`), `AdjCoMem` (members sharing a
  whole: collapses with `CoMem`), `AdjOverlap` (wholes sharing an inherited member: `OverlapIn`),
  `AdjOneStep g` (a route of length one in grammar `g`: collapses with `g`), `AdjUnmediated g` (a step of
  `g` with no intermediate reached by routes avoiding both ends; implied by, and strictly weaker than,
  2March03 `Routes.AdjacencyCandidate`).
* Route grammars on `M ⊕ W`: `inc` (membership, undirected, alternating sorts), `links` (primitive links,
  directed), `nest` (immediate nesting, undirected); unions are written explicitly.
* Connectedness: `Conn g` = Book I `Reach.Linked g` (undirected, length zero allowed, an equivalence:
  weak connectivity for a directed grammar; one-sided reachability is `Route`; strong connectivity is not
  defined here); `DirectlyConnected g` = Book I `OneStep.Connected g`; components `Reach.component`; local connectedness
  of a whole `LocallyConnectedIn` (routes among its members staying among its members).
* Disconnection: `¬ Conn g x y` in one complete account, characterized by a cut (`Reach.not_linked_iff_cut`);
  kept apart from "no known route" (a record), from membership in different wholes, from disjointness and
  from non-adjacency.

## Results (see the 2March04 return's RELATION_LEDGER and COMBINATION_MATRIX for the full tables)

* **Necessary distinctions, by finite witness:** immediate vs inherited membership/co-membership/overlap
  (`Examples.inherited_not_immediate`); one vs two shared members (`Examples.one_shared_fragile`,
  `Examples.one_shared_distinct_under_pattern`); shared subwhole vs shared member (`Examples.empty_shared_sub`,
  `Examples.overlap_without_sharedSub`); primitive link vs co-membership in both directions
  (`Examples.matrix_members`); whole link vs overlap in both directions (`Examples.matrix_wholes_links`);
  primitive step vs unmediated step (`Examples.prim_mediated`); connected vs directly connected
  (`Examples.matrix_members`); local vs whole-account connectedness (`Examples.global_not_local`); nesting
  as a route level (`Examples.nest_adds_route`).
* **Definitional collapses:** containment/membership; `AdjSharedMember`/`Overlap`; `AdjCoMem`/`CoMem`;
  `AdjOneStep g`/`g`; `DirectlyConnected` in the link grammar / undirected primitive adjacency; directly
  connected member–whole in the incidence grammar / membership (`directlyConnected_inc_iff`);
  and `AdjUnmediated` is implied by 2March03 `Routes.AdjacencyCandidate` (`adjUnmediated_of_adjacencyCandidate`)
  but not conversely: the 2March03 form is defeated by detours through an end
  (`Examples.candidate_defeated_by_endpoint_detour`) — a **material finding about the 2March03 definition**,
  reported, not silently changed.
* **Equivalences under an explicit pattern:** `NestClosed` makes inherited and immediate membership,
  co-membership and overlap coincide (`memIn_iff_mem_of_closed`, `coMemIn_iff_coMem_of_closed`,
  `overlapIn_iff_overlap_of_closed`) and makes an inhabited shared subwhole give an immediate shared member
  (`overlap_of_sharedSub_closed`); `PairDetermines` makes two shared members force identity of the wholes
  (`eq_of_overlap2`), and does not for one (`Examples.one_shared_distinct_under_pattern`);
  `LinkFromCoMem` / `LinkWithinWhole` make co-membership imply / be implied by a member link
  (`lmm_of_coMem`, `coMem_of_lmm`).
* **The pair (grammar, reading) decides the cells.** In the incidence grammar, *immediate* co-membership
  and overlap are the one-step relations of the projected member and whole graphs, and every incidence
  route between two members (two wholes) is a route of co-membership (of overlap) (`members_route_iff`,
  `wholes_route_iff`, calling Book I `Reach`). So "overlapping yet disconnected" and "co-members yet
  disconnected" are **impossible** for the immediate readings in the incidence grammar (`route_of_overlap`,
  `route_of_coMem`); **possible** for the inherited readings and for a shared subwhole there
  (`Examples.inherited_needs_nesting`), until nesting is added as a route level (`route_of_overlapIn`,
  `route_of_coMemIn`, `conn_of_sharedSub`); and **possible** in the primitive-link grammar
  (`Examples.matrix_wholes_links`, `Examples.matrix_members`, `Examples.matrix_in_links`). The projection
  theorem identifies incidence routes with co-membership/overlap routes; the link grammar is a different
  relation, related to them only by the matrix witnesses (no theorem identifies them).
* **Inference earned:** the members-only route through a shared member (`routeVia_through_shared_member`),
  the step 2March01 recorded as waiting on Book I `routeVia_trans` (now `Reach.routeVia_trans`); two shared
  members survive the withdrawal of any one member (`overlap2_robust`).
* **Families:** possible / every-account / one-route-for-all / refuted / unresolved verdicts are kept apart.
  Every account has co-members and an incidence route, while no single whole and no single route serves
  all accounts (`Examples.every_not_particular`); pooled memberships manufacture a co-membership and a
  route present in no account (`Examples.pooled_comembership`).

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookII.Incidence

open Cascade.QuestionStatus CascadeGen9.BookI CascadeGen9.BookI.OneStep CascadeGen9.BookI.Summaries

universe u v w

/-- **A complete organizational account** at a stated grain. -/
structure OrgAccount (M : Type u) (W : Type v) where
  /-- immediate membership: member `a` belongs to whole `w` -/
  mem : M → W → Prop
  /-- immediate nesting: `sub v w`, whole `v` is an immediate subwhole of whole `w` -/
  sub : W → W → Prop
  /-- primitive member–member link (ordered, uninterpreted) -/
  lmm : M → M → Prop
  /-- primitive whole–whole link (ordered, uninterpreted) -/
  lww : W → W → Prop
  /-- primitive member–whole link (ordered, uninterpreted; not membership) -/
  lmw : M → W → Prop

/-! ## §1 Derived relations and patterns in one account -/

namespace OrgAccount

variable {M : Type u} {W : Type v} (X : OrgAccount M W)

/-- Containment: whole `w` contains member `a`. -/
def Contains (w : W) (a : M) : Prop := X.mem a w

/-- **Definitional collapse**: containment is membership with the arguments flipped. -/
theorem contains_iff_mem (w : W) (a : M) : X.Contains w a ↔ X.mem a w := Iff.rfl

/-- `v` lies within `w`: a finite chain of immediate nestings, possibly empty. -/
def Within (v w : W) : Prop := Relation.ReflTransGen X.sub v w

/-- Inherited membership: immediate membership in a whole within `w`. -/
def MemIn (a : M) (w : W) : Prop := ∃ v, X.mem a v ∧ X.Within v w

/-- Immediate co-membership (Book I `Reach.CoIn` of membership). -/
def CoMem (a b : M) : Prop := Reach.CoIn X.mem a b

/-- Inherited co-membership. -/
def CoMemIn (a b : M) : Prop := Reach.CoIn X.MemIn a b

/-- Overlap: one shared immediate member (Book I `Reach.ShareIn` of membership). -/
def Overlap (w w' : W) : Prop := Reach.ShareIn X.mem w w'

/-- Overlap by two distinct shared immediate members. -/
def Overlap2 (w w' : W) : Prop :=
  ∃ a b, a ≠ b ∧ X.mem a w ∧ X.mem a w' ∧ X.mem b w ∧ X.mem b w'

/-- Overlap by a shared inherited member. -/
def OverlapIn (w w' : W) : Prop := Reach.ShareIn X.MemIn w w'

/-- A shared subwhole (reflexive: a whole lies within itself). -/
def SharedSub (w w' : W) : Prop := ∃ v, X.Within v w ∧ X.Within v w'

/-! ### Patterns (account predicates; each a named premise, never part of a primitive) -/

/-- Membership is closed under nesting. -/
def NestClosed : Prop := ∀ a v w, X.mem a v → X.sub v w → X.mem a w

/-- Two distinct members belong together to at most one whole. -/
def PairDetermines : Prop :=
  ∀ a b w w', a ≠ b → X.mem a w → X.mem b w → X.mem a w' → X.mem b w' → w = w'

/-- Distinct co-members are linked (a link-from-incidence pattern). -/
def LinkFromCoMem : Prop := ∀ a b, a ≠ b → X.CoMem a b → X.lmm a b

/-- Member links lie within wholes. -/
def LinkWithinWhole : Prop := ∀ a b, X.lmm a b → X.CoMem a b

/-- Member links are symmetric. -/
def LinksSymm : Prop := ∀ a b, X.lmm a b → X.lmm b a

/-! ### Route grammars on `M ⊕ W` -/

/-- The incidence grammar: membership read as an undirected two-sorted step. -/
def inc : M ⊕ W → M ⊕ W → Prop := Reach.incStep X.mem

/-- The primitive-link grammar (directed). -/
def links : M ⊕ W → M ⊕ W → Prop
  | .inl a, .inl b => X.lmm a b
  | .inr v, .inr w => X.lww v w
  | .inl a, .inr w => X.lmw a w
  | .inr _, .inl _ => False

/-- The nesting grammar (undirected immediate nesting). -/
def nest : M ⊕ W → M ⊕ W → Prop
  | .inr v, .inr w => X.sub v w ∨ X.sub w v
  | _, _ => False

/-- Local connectedness of a whole by member links: any two distinct members of `w` are joined by an
undirected member-link route through members of `w` only. -/
def LocallyConnectedIn (w : W) : Prop :=
  Reach.LocallyConnected (Connected X.lmm) {a | X.mem a w}

/-! ### Membership and nesting -/

theorem memIn_of_mem {a : M} {w : W} (h : X.mem a w) : X.MemIn a w := ⟨w, h, .refl⟩

theorem coMemIn_of_coMem {a b : M} (h : X.CoMem a b) : X.CoMemIn a b :=
  let ⟨w, ha, hb⟩ := h; ⟨w, X.memIn_of_mem ha, X.memIn_of_mem hb⟩

theorem overlapIn_of_overlap {w w' : W} (h : X.Overlap w w') : X.OverlapIn w w' :=
  let ⟨a, ha, hb⟩ := h; ⟨a, X.memIn_of_mem ha, X.memIn_of_mem hb⟩

theorem mem_of_within_closed (hc : X.NestClosed) {a : M} {v w : W} (hav : X.mem a v)
    (hvw : X.Within v w) : X.mem a w := by
  induction hvw with
  | refl => exact hav
  | tail _ hs ih => exact hc _ _ _ ih hs

/-- **Under `NestClosed`, inherited membership is immediate membership.** -/
theorem memIn_iff_mem_of_closed (hc : X.NestClosed) {a : M} {w : W} : X.MemIn a w ↔ X.mem a w :=
  ⟨fun ⟨_, hav, hvw⟩ => X.mem_of_within_closed hc hav hvw, X.memIn_of_mem⟩

theorem coMemIn_iff_coMem_of_closed (hc : X.NestClosed) {a b : M} : X.CoMemIn a b ↔ X.CoMem a b := by
  simp only [CoMemIn, CoMem, Reach.CoIn, X.memIn_iff_mem_of_closed hc]

theorem overlapIn_iff_overlap_of_closed (hc : X.NestClosed) {w w' : W} :
    X.OverlapIn w w' ↔ X.Overlap w w' := by
  simp only [OverlapIn, Overlap, Reach.ShareIn, X.memIn_iff_mem_of_closed hc]

/-! ### Overlap variants -/

theorem overlap_of_overlap2 {w w' : W} (h : X.Overlap2 w w') : X.Overlap w w' :=
  let ⟨a, _, _, ha, ha', _, _⟩ := h; ⟨a, ha, ha'⟩

/-- **Two shared members survive the withdrawal of any one member.** -/
theorem overlap2_robust {w w' : W} (h : X.Overlap2 w w') (x : M) :
    ∃ a, a ≠ x ∧ X.mem a w ∧ X.mem a w' := by
  obtain ⟨a, b, hab, ha, ha', hb, hb'⟩ := h
  by_cases hax : a = x
  · subst hax; exact ⟨b, fun h => hab h.symm, hb, hb'⟩
  · exact ⟨a, hax, ha, ha'⟩

/-- **Under `PairDetermines`, two shared members force the wholes to be one.** -/
theorem eq_of_overlap2 (hp : X.PairDetermines) {w w' : W} (h : X.Overlap2 w w') : w = w' :=
  let ⟨a, b, hab, ha, ha', hb, hb'⟩ := h; hp a b w w' hab ha hb ha' hb'

/-- **A shared subwhole with a member gives a shared inherited member** (inhabitation is the premise). -/
theorem overlapIn_of_sharedSub {v w w' : W} (hv : X.Within v w) (hv' : X.Within v w') {a : M}
    (ha : X.mem a v) : X.OverlapIn w w' :=
  ⟨a, ⟨v, ha, hv⟩, ⟨v, ha, hv'⟩⟩

/-- **…and an immediate shared member under `NestClosed`.** -/
theorem overlap_of_sharedSub_closed (hc : X.NestClosed) {v w w' : W} (hv : X.Within v w)
    (hv' : X.Within v w') {a : M} (ha : X.mem a v) : X.Overlap w w' :=
  (X.overlapIn_iff_overlap_of_closed hc).mp (X.overlapIn_of_sharedSub hv hv' ha)

/-! ### Links and co-membership under patterns -/

theorem lmm_of_coMem (hp : X.LinkFromCoMem) {a b : M} (hab : a ≠ b) (h : X.CoMem a b) : X.lmm a b :=
  hp a b hab h

theorem coMem_of_lmm (hp : X.LinkWithinWhole) {a b : M} (h : X.lmm a b) : X.CoMem a b := hp a b h

/-! ### The incidence grammar and its projections (Book I `Reach`, called) -/

/-- **No one-step incidence route joins two members** (nor two wholes). -/
theorem not_inc_members (a b : M) : ¬ X.inc (.inl a) (.inl b) := Reach.not_incStep_inl_inl X.mem a b

theorem not_inc_wholes (w w' : W) : ¬ X.inc (.inr w) (.inr w') := Reach.not_incStep_inr_inr X.mem w w'

/-- **Co-membership is the two-step incidence relation between members.** -/
theorem coMem_iff_two_step {a b : M} :
    X.CoMem a b ↔ ∃ w, X.inc (.inl a) (.inr w) ∧ X.inc (.inr w) (.inl b) := Iff.rfl

/-- **Incidence routes between members are routes of co-membership.** -/
theorem members_route_iff {a b : M} : Route X.inc (.inl a) (.inl b) ↔ Route X.CoMem a b :=
  Reach.route_inl_inl_iff X.mem

/-- **Incidence routes between wholes are routes of overlap.** -/
theorem wholes_route_iff {w w' : W} : Route X.inc (.inr w) (.inr w') ↔ Route X.Overlap w w' :=
  Reach.route_inr_inr_iff X.mem

/-- In the incidence grammar overlapping wholes are joined by a route. -/
theorem route_of_overlap {w w' : W} (h : X.Overlap w w') : Route X.inc (.inr w) (.inr w') :=
  X.wholes_route_iff.mpr (.single h)

/-- In the incidence grammar co-members are joined by a route. -/
theorem route_of_coMem {a b : M} (h : X.CoMem a b) : Route X.inc (.inl a) (.inl b) :=
  X.members_route_iff.mpr (.single h)

/-- **Directly connected member–whole in the incidence grammar is membership** (definitional collapse). -/
theorem directlyConnected_inc_iff {a : M} {w : W} : Connected X.inc (.inl a) (.inr w) ↔ X.mem a w :=
  or_self_iff

/-! ### Inherited readings need the nesting level (review R1) -/

/-- The incidence grammar with the nesting level added. -/
def incNest : M ⊕ W → M ⊕ W → Prop := fun p q => X.inc p q ∨ X.nest p q

theorem incNest_symm {p q : M ⊕ W} (h : X.incNest p q) : X.incNest q p := by
  rcases h with h | h
  · exact Or.inl (Reach.incStep_symm X.mem h)
  · right
    rcases p with a | v <;> rcases q with b | w <;> simp only [nest] at h ⊢
    exact h.symm

theorem within_up {v w : W} (h : X.Within v w) : Relation.ReflTransGen X.incNest (.inr v) (.inr w) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (Or.inr (Or.inl hs))

theorem within_down {v w : W} (h : X.Within v w) :
    Relation.ReflTransGen X.incNest (.inr w) (.inr v) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hs ih =>
    have st : X.incNest (.inr c) (.inr b) := Or.inr (show X.nest (.inr c) (.inr b) from Or.inr hs)
    exact Relation.ReflTransGen.head st ih

/-- **Inherited overlap gives a route once nesting is a route level.** -/
theorem route_of_overlapIn {w w' : W} (h : X.OverlapIn w w') : Route X.incNest (.inr w) (.inr w') := by
  obtain ⟨a, ⟨v, hav, hvw⟩, ⟨v', hav', hvw'⟩⟩ := h
  have s1 : X.incNest (.inr v) (.inl a) := Or.inl hav
  have s2 : X.incNest (.inl a) (.inr v') := Or.inl hav'
  exact Relation.TransGen.trans_left (Relation.TransGen.tail' (X.within_down hvw) s1 |>.tail s2)
    (X.within_up hvw')

/-- **Inherited co-membership gives a route once nesting is a route level.** -/
theorem route_of_coMemIn {a b : M} (h : X.CoMemIn a b) : Route X.incNest (.inl a) (.inl b) := by
  obtain ⟨w, ⟨v, hav, hvw⟩, ⟨v', hbv', hv'w⟩⟩ := h
  have s1 : X.incNest (.inl a) (.inr v) := Or.inl hav
  have s2 : X.incNest (.inr v') (.inl b) := Or.inl hbv'
  exact Relation.TransGen.tail (Relation.TransGen.trans_left (.single s1)
    ((X.within_up hvw).trans (X.within_down hv'w))) s2

/-- A shared subwhole links the two wholes through the nesting level (length zero when they coincide). -/
theorem conn_of_sharedSub {w w' : W} (h : X.SharedSub w w') :
    Relation.ReflTransGen X.incNest (.inr w) (.inr w') :=
  let ⟨_, hv, hv'⟩ := h; (X.within_down hv).trans (X.within_up hv')

/-! ### The link grammar on `M ⊕ W` reduces to its sorted parts when there are no member–whole links
(review R8) -/

theorem conn_links_wholes (h0 : ∀ a w, ¬ X.lmw a w) {w w' : W} :
    Reach.Linked X.links (.inr w) (.inr w') ↔ Reach.Linked X.lww w w' := by
  constructor
  · intro h
    have key : ∀ p, Reach.Linked X.links (.inr w) p → ∃ u, p = .inr u ∧ Reach.Linked X.lww w u := by
      intro p hp
      induction hp with
      | refl => exact ⟨w, rfl, .refl⟩
      | @tail q r _ hst ih =>
        obtain ⟨u, rfl, hu⟩ := ih
        rcases r with b | u'
        · rcases hst with h | h
          · exact (show False from h).elim
          · exact absurd (show X.lmw b u from h) (h0 b u)
        · exact ⟨u', rfl, hu.tail hst⟩
    obtain ⟨u, hu, hl⟩ := key _ h
    cases hu; exact hl
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hst ih => exact ih.tail hst

theorem conn_links_members (h0 : ∀ a w, ¬ X.lmw a w) {a b : M} :
    Reach.Linked X.links (.inl a) (.inl b) ↔ Reach.Linked X.lmm a b := by
  constructor
  · intro h
    have key : ∀ p, Reach.Linked X.links (.inl a) p → ∃ c, p = .inl c ∧ Reach.Linked X.lmm a c := by
      intro p hp
      induction hp with
      | refl => exact ⟨a, rfl, .refl⟩
      | @tail q r _ hst ih =>
        obtain ⟨c, rfl, hc⟩ := ih
        rcases r with d | u
        · exact ⟨d, rfl, hc.tail hst⟩
        · rcases hst with h | h
          · exact absurd (show X.lmw c u from h) (h0 c u)
          · exact (show False from h).elim
    obtain ⟨c, hc, hl⟩ := key _ h
    cases hc; exact hl
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hst ih => exact ih.tail hst

/-! ### Local connectedness: the members-only route through a shared member -/

/-- **The 2March01 waiting step.** Two wholes, each locally connected by member links, sharing a member:
every member of the first reaches every member of the second by an undirected member-link route through
members of the two wholes only (Book I `Reach.routeVia_of_shared`, built on `Reach.routeVia_trans`). -/
theorem routeVia_through_shared_member {w w' : W} (hw : X.LocallyConnectedIn w)
    (hw' : X.LocallyConnectedIn w') {m : M} (hm : X.mem m w) (hm' : X.mem m w') {a b : M}
    (ha : X.mem a w) (hb : X.mem b w') :
    a = b ∨ RouteVia (Connected X.lmm) ({x | X.mem x w} ∪ {x | X.mem x w'}) a b :=
  Reach.routeVia_of_shared hw hw' hm hm' ha hb

end OrgAccount

/-! ## §2 Adjacency readings (each a named reading at an explicit signature and grammar) -/

section Readings

variable {M : Type u} {W : Type v} (X : OrgAccount M W)

/-- Primitive adjacency, **ordered** (any of the three signatures, by the sorts of the ends; there is no
whole-to-member direction). The undirected adjacency reading is `Connected (AdjPrim X)`. -/
def AdjPrim : M ⊕ W → M ⊕ W → Prop := X.links

/-- Adjacency of wholes as sharing a member. -/
def AdjSharedMember (w w' : W) : Prop := X.Overlap w w'

/-- Adjacency of members as co-membership. -/
def AdjCoMem (a b : M) : Prop := X.CoMem a b

/-- Adjacency of wholes as overlap by an inherited member. -/
def AdjOverlap (w w' : W) : Prop := X.OverlapIn w w'

theorem adjSharedMember_iff (w w' : W) : AdjSharedMember X w w' ↔ X.Overlap w w' := Iff.rfl

theorem adjCoMem_iff (a b : M) : AdjCoMem X a b ↔ X.CoMem a b := Iff.rfl

end Readings

section Generic

variable {α : Type u}

/-- Adjacency as a route of length one in grammar `g` (Book I `Summaries.PathIn` with no intermediate). -/
def AdjOneStep (g : α → α → Prop) (x y : α) : Prop := PathIn g x [] y

/-- **Definitional collapse**: a route of length one is a step. -/
theorem adjOneStep_iff (g : α → α → Prop) (x y : α) : AdjOneStep g x y ↔ g x y := Iff.rfl

/-- Adjacency as an unmediated step of `g` (relative to the vertices registered in `α`): a step between
distinct ends such that no other registered vertex `m` is reached from `x` and reaches `y` by routes whose
interior avoids both ends. (Corrected after review R2: the 2March03 form, `Routes.AdjacencyCandidate`,
allows the detour routes to pass through an end and is then defeated by `x → y → m → y`, so it fails for
almost every step of a symmetric grammar (informal extent, not proved; 2March05 note); see `Examples.candidate_defeated_by_endpoint_detour`.) Even
corrected, in an undirected grammar the reading holds exactly for a step with no other path between its
ends (a bridge step: an edge of a cycle is mediated), which is far from ordinary "adjacent"; it is a named
reading, not a proposal for the word. -/
def AdjUnmediated (g : α → α → Prop) (x y : α) : Prop :=
  x ≠ y ∧ g x y ∧ ¬ ∃ m, m ≠ x ∧ m ≠ y ∧ RouteVia g {z | z ≠ x ∧ z ≠ y} x m ∧
    RouteVia g {z | z ≠ x ∧ z ≠ y} m y

theorem step_of_adjUnmediated {g : α → α → Prop} {x y : α} (h : AdjUnmediated g x y) : g x y := h.2.1

/-- Directly connected: a step of `g` one way or the other (Book I `OneStep.Connected`). -/
def DirectlyConnected (g : α → α → Prop) (x y : α) : Prop := Connected g x y

/-- Connectedness in grammar `g`: Book I `Reach.Linked` (undirected; length zero allowed). -/
def Conn (g : α → α → Prop) (x y : α) : Prop := Reach.Linked g x y

/-- **A step is connected** (adjacent and connected, for every reading that is a step of the same
grammar). -/
theorem conn_of_step {g : α → α → Prop} {x y : α} (h : g x y) : Conn g x y :=
  .single (Or.inl h)

/-- **Directly connected collapses with undirected primitive adjacency** in any grammar. -/
theorem directlyConnected_iff (g : α → α → Prop) (x y : α) :
    DirectlyConnected g x y ↔ g x y ∨ g y x := Iff.rfl

end Generic

/-- The 2March03 definition unfolded (traceability for the reported defect). -/
theorem adjacencyCandidate_iff_inline {σ : Type u} {B : Type v} {ι : Type w}
    (R : Relations.RelFrame σ B ι) (n : ι) (s : σ) (a b : B) :
    Routes.AdjacencyCandidate R n s a b ↔
      (a ≠ b ∧ R.rel n s a b ∧ ¬ ∃ m, m ≠ a ∧ m ≠ b ∧ Route (R.rel n s) a m ∧ Route (R.rel n s) m b) :=
  Iff.rfl

/-- **The 2March03 adjacency candidate implies the corrected unmediated reading** of a named relation
(the converse fails: `Examples.candidate_defeated_by_endpoint_detour`). -/
theorem adjUnmediated_of_adjacencyCandidate {σ : Type u} {B : Type v} {ι : Type w}
    (R : Relations.RelFrame σ B ι) {n : ι} {s : σ} {a b : B} (h : Routes.AdjacencyCandidate R n s a b) :
    AdjUnmediated (R.rel n s) a b :=
  ⟨h.1, h.2.1, fun ⟨m, ham, hmb, h₁, h₂⟩ => h.2.2 ⟨m, ham, hmb, routeVia_route h₁, routeVia_route h₂⟩⟩

/-! ## §3 Finite witnesses -/

namespace Examples

/-- A Boolean-table closure check turns a cut into a non-route (finite controls only). -/
theorem not_route_of_table {α : Type u} {r : α → α → Prop} (rb : α → α → Bool)
    (hr : ∀ x y, r x y → rb x y = true) (S : α → Bool)
    (hS : ∀ x y, S x = true → rb x y = true → S y = true) {a b : α} (ha : S a = true)
    (hb : S b = false) : ¬ Route r a b :=
  Reach.not_route_of_closed (S := {x | S x = true}) (fun x y hx hxy => hS x y hx (hr x y hxy)) ha
    (by simp [hb])

/-- Members of the matrix account. -/
inductive Mb | a | b | c | d | e | f | g | h
  deriving DecidableEq

instance : Fintype Mb :=
  Fintype.ofList [.a, .b, .c, .d, .e, .f, .g, .h] (by intro x; cases x <;> simp)

/-- Wholes of the matrix account. -/
inductive Wh | W1 | W2 | W3 | W4 | W5 | W6 | W7
  deriving DecidableEq

instance : Fintype Wh :=
  Fintype.ofList [.W1, .W2, .W3, .W4, .W5, .W6, .W7] (by intro x; cases x <;> simp)

open Mb Wh

def memZ : Mb → Wh → Bool
  | .a, .W1 | .b, .W1 | .b, .W2 | .e, .W2 | .e, .W5 | .c, .W3 | .d, .W4 | .f, .W6 | .g, .W6
  | .g, .W7 => true
  | _, _ => false

def lmmZ : Mb → Mb → Bool
  | .c, .d | .f, .g | .g, .h => true
  | _, _ => false

def lwwZ : Wh → Wh → Bool
  | .W3, .W4 | .W6, .W7 => true
  | _, _ => false

/-- **The matrix account `Z`** (one complete account, no nesting, no member–whole links):
`a b ∈ W1`; `b e ∈ W2`; `e ∈ W5`; `c ∈ W3`; `d ∈ W4`; `f g ∈ W6`; `g ∈ W7`; member links `c → d`,
`f → g`, `g → h`; whole links `W3 → W4`, `W6 → W7`. -/
def Z : OrgAccount Mb Wh where
  mem x y := memZ x y = true
  sub _ _ := False
  lmm x y := lmmZ x y = true
  lww x y := lwwZ x y = true
  lmw _ _ := False

/-- Boolean incidence table of `Z`. -/
def incZ : Mb ⊕ Wh → Mb ⊕ Wh → Bool
  | .inl x, .inr y => memZ x y
  | .inr y, .inl x => memZ x y
  | _, _ => false

theorem incZ_sound : ∀ p q, Z.inc p q → incZ p q = true := by
  rintro (x | y) (x' | y') h <;> first | exact h | exact h.elim

/-- **Wholes: shared member × route, in two grammars** (account `Z`).
Whole-link grammar `lww`: shared + route (`W6, W7`); shared + no route (`W1, W2`: overlapping yet
disconnected); no shared + route (`W3, W4`: disjoint yet directly linked); no shared + no route (`W1, W3`).
Incidence grammar: shared ⇒ route (`OrgAccount.route_of_overlap`, so the second cell is impossible); no
shared + route (`W1, W5`, through `W2`); no shared + no route (`W1, W3`). -/
theorem matrix_wholes_links :
    (Z.Overlap .W6 .W7 ∧ Route Z.lww .W6 .W7) ∧
    (Z.Overlap .W1 .W2 ∧ ¬ Conn Z.lww .W1 .W2) ∧
    (¬ Z.Overlap .W3 .W4 ∧ Z.lww .W3 .W4) ∧
    (¬ Z.Overlap .W1 .W3 ∧ ¬ Conn Z.lww .W1 .W3) ∧
    (Route Z.inc (.inr .W1) (.inr .W2)) ∧
    (¬ Z.Overlap .W1 .W5 ∧ Route Z.inc (.inr .W1) (.inr .W5)) ∧
    (¬ Conn Z.inc (.inr .W1) (.inr .W3)) := by
  have hcutW : ∀ (T : Wh → Bool), (∀ x y, T x = true → (lwwZ x y = true ∨ lwwZ y x = true) → T y = true) →
      ∀ {p q : Wh}, T p = true → T q = false → ¬ Conn Z.lww p q := by
    intro T hT p q hp hq hc
    refine (Reach.not_linked_iff_cut.mpr ⟨{x | T x = true}, fun x y hx hxy => hT x y hx hxy, hp,
      by simp [hq]⟩) hc
  refine ⟨⟨⟨.g, rfl, rfl⟩, .single rfl⟩, ⟨⟨.b, rfl, rfl⟩, ?_⟩, ⟨?_, rfl⟩, ⟨?_, ?_⟩,
    Z.route_of_overlap ⟨.b, rfl, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · exact hcutW (fun x => x == .W1) (by decide) rfl rfl
  · rintro ⟨x, h1, h2⟩; cases x <;> simp_all [Z, memZ]
  · rintro ⟨x, h1, h2⟩; cases x <;> simp_all [Z, memZ]
  · exact hcutW (fun x => x == .W1) (by decide) rfl rfl
  · rintro ⟨x, h1, h2⟩; cases x <;> simp_all [Z, memZ]
  · exact (Z.wholes_route_iff).mpr ((Relation.TransGen.single (show Z.Overlap .W1 .W2 from
      ⟨.b, rfl, rfl⟩)).tail (show Z.Overlap .W2 .W5 from ⟨.e, rfl, rfl⟩))
  · intro hc
    have hne : (Sum.inr Wh.W1 : Mb ⊕ Wh) ≠ .inr .W3 := by decide
    have hr := Reach.route_of_linked_ne hc hne
    let S : Mb ⊕ Wh → Bool := fun p => p == .inl .a || p == .inl .b || p == .inl .e ||
      p == .inr .W1 || p == .inr .W2 || p == .inr .W5
    refine not_route_of_table (r := Connected Z.inc) (fun p q => incZ p q || incZ q p)
      (fun p q h => by
        rcases h with h | h
        · simp [incZ_sound p q h]
        · simp [incZ_sound q p h]) S (by decide) rfl rfl hr

/-- **Members: shared whole × route, and the adjacency cells** (account `Z`, member-link grammar).
Shared + route (`f, g`); shared + no route (`a, b`: co-membership without primitive adjacency, and
co-members disconnected by links); no shared + route (`c, d`: primitive adjacency without co-membership);
no shared + no route (`a, c`); adjacent and connected (`c, d`); nonadjacent but connected by a longer
route (`f, h`); and connected without being directly connected (`f, h`). In the incidence grammar co-members
are always joined (`OrgAccount.route_of_coMem`) and `a, e` are joined without sharing a whole. -/
theorem matrix_members :
    (Z.CoMem .f .g ∧ Z.lmm .f .g) ∧
    (Z.CoMem .a .b ∧ ¬ Z.lmm .a .b ∧ ¬ Z.lmm .b .a ∧ ¬ Conn Z.lmm .a .b) ∧
    (¬ Z.CoMem .c .d ∧ Z.lmm .c .d) ∧
    (¬ Z.CoMem .a .c ∧ ¬ Conn Z.lmm .a .c) ∧
    Conn Z.lmm .c .d ∧
    (Route Z.lmm .f .h ∧ ¬ Connected Z.lmm .f .h) ∧
    (¬ Z.CoMem .a .e ∧ Route Z.inc (.inl .a) (.inl .e)) := by
  have hcut : ∀ (T : Mb → Bool), (∀ x y, T x = true → (lmmZ x y = true ∨ lmmZ y x = true) → T y = true) →
      ∀ {p q : Mb}, T p = true → T q = false → ¬ Conn Z.lmm p q := by
    intro T hT p q hp hq hc
    refine (Reach.not_linked_iff_cut.mpr ⟨{x | T x = true}, fun x y hx hxy => hT x y hx hxy, hp,
      by simp [hq]⟩) hc
  refine ⟨⟨⟨.W6, rfl, rfl⟩, rfl⟩, ⟨⟨.W1, rfl, rfl⟩, show ¬ (lmmZ .a .b = true) by decide,
    show ¬ (lmmZ .b .a = true) by decide, ?_⟩, ⟨?_, rfl⟩, ⟨?_, ?_⟩,
    conn_of_step (g := Z.lmm) (show Z.lmm .c .d from rfl),
    ⟨(Relation.TransGen.single (show Z.lmm .f .g from rfl)).tail (show Z.lmm .g .h from rfl), ?_⟩,
    ⟨?_, (Z.members_route_iff).mpr ((Relation.TransGen.single (show Z.CoMem .a .b from
      ⟨.W1, rfl, rfl⟩)).tail (show Z.CoMem .b .e from ⟨.W2, rfl, rfl⟩))⟩⟩
  · exact hcut (fun x => x == .a) (by decide) rfl rfl
  · rintro ⟨x, h1, h2⟩; cases x <;> simp_all [Z, memZ]
  · rintro ⟨x, h1, h2⟩; cases x <;> simp_all [Z, memZ]
  · exact hcut (fun x => x == .a) (by decide) rfl rfl
  · rintro (h | h)
    · exact absurd (show lmmZ .f .h = true from h) (by decide)
    · exact absurd (show lmmZ .h .f = true from h) (by decide)
  · rintro ⟨x, h1, h2⟩; cases x <;> simp_all [Z, memZ]

/-- **The matrix in the combined link grammar on `M ⊕ W`** (review R8). `Z` has no member–whole links, so
connection in `Z.links` reduces to `Z.lww` between wholes and `Z.lmm` between members
(`OrgAccount.conn_links_wholes`, `OrgAccount.conn_links_members`); the cells read the same. Also, in the
incidence grammar, `a` and `c` (no shared whole) are not joined. -/
theorem matrix_in_links :
    ¬ Reach.Linked Z.links (.inr .W1) (.inr .W2) ∧ Reach.Linked Z.links (.inr .W3) (.inr .W4) ∧
      ¬ Reach.Linked Z.links (.inl .a) (.inl .b) ∧ Reach.Linked Z.links (.inl .c) (.inl .d) ∧
      ¬ Route Z.inc (.inl .a) (.inl .c) := by
  have h0 : ∀ x y, ¬ Z.lmw x y := fun _ _ h => h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Z.conn_links_wholes h0]; exact matrix_wholes_links.2.1.2
  · rw [Z.conn_links_wholes h0]; exact conn_of_step (g := Z.lww) matrix_wholes_links.2.2.1.2
  · rw [Z.conn_links_members h0]; exact matrix_members.2.1.2.2.2
  · rw [Z.conn_links_members h0]; exact matrix_members.2.2.2.2.1
  · intro h
    let S : Mb ⊕ Wh → Bool := fun p => p == .inl .a || p == .inl .b || p == .inl .e ||
      p == .inr .W1 || p == .inr .W2 || p == .inr .W5
    exact not_route_of_table (r := Z.inc) incZ incZ_sound S (by decide) rfl rfl h

/-- **Primitive step versus unmediated step**: in the triangle `x → y`, `x → z`, `z → y` the step `x → y`
is primitive and mediated by `z`. -/
theorem prim_mediated :
    let g : Fin 3 → Fin 3 → Prop := fun i j => (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
    g 0 1 ∧ ¬ AdjUnmediated g 0 1 := by
  intro g
  have s1 : g 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have s2 : g 2 1 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  exact ⟨Or.inl ⟨rfl, rfl⟩, fun ⟨_, _, hno⟩ =>
    hno ⟨2, by decide, by decide, .single ⟨s1, Or.inl rfl⟩, .single ⟨s2, Or.inl rfl⟩⟩⟩

/-- **The 2March03 candidate is defeated by a detour through an end** (review R2, probe P1). On the
undirected path `0 — 1 — 2` the step `0 — 1` is unmediated in the corrected reading, while the 2March03
form fails: `0 → 1 → 2` and `2 → 1` are routes through the end `1`. The second conjunct is the 2March03
`Routes.AdjacencyCandidate` in its unfolded form (`adjacencyCandidate_iff_inline`) with `R.rel n s := g`. -/
theorem candidate_defeated_by_endpoint_detour :
    let g : Fin 3 → Fin 3 → Prop := fun i j =>
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
    AdjUnmediated g 0 1 ∧
      ¬ ((0 : Fin 3) ≠ 1 ∧ g 0 1 ∧ ¬ ∃ m, m ≠ 0 ∧ m ≠ 1 ∧ Route g 0 m ∧ Route g m 1) := by
  intro g
  have g01 : g 0 1 := Or.inl ⟨rfl, rfl⟩
  refine ⟨⟨by decide, g01, ?_⟩, fun ⟨_, _, hno⟩ => hno ⟨2, by decide, by decide,
    (Relation.TransGen.single g01).tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    .single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩⟩
  rintro ⟨m, hm0, hm1, h₁, -⟩
  obtain ⟨c, ⟨hc, hcI⟩, -⟩ := Relation.TransGen.head'_iff.mp h₁
  revert hm0 hm1 hc hcI
  fin_cases m <;> fin_cases c <;> simp [g]

/-! ### Nesting -/

/-- Wholes for the nesting controls. -/
inductive Wn | U | W | V
  deriving DecidableEq

/-- **Account `N`**: `U` is an immediate subwhole of `W`; `a ∈ U`, `b ∈ W` (immediate); `V` unused. -/
def N : OrgAccount Bool Wn where
  mem x y := (x = false ∧ y = .U) ∨ (x = true ∧ y = .W)
  sub v w := v = .U ∧ w = .W
  lmm _ _ := False
  lww _ _ := False
  lmw _ _ := False

/-- **Immediate and inherited relations differ under nesting.** In `N`: `a` (`false`) and `b` (`true`)
are inherited co-members (both in `W`) but not immediate co-members; `U` and `W` share an inherited
member and a subwhole but no immediate member; and `N` is not nest-closed. -/
theorem inherited_not_immediate :
    N.CoMemIn false true ∧ ¬ N.CoMem false true ∧ N.OverlapIn .U .W ∧ ¬ N.Overlap .U .W ∧
      N.SharedSub .U .W ∧ ¬ N.NestClosed := by
  have hUW : N.Within .U .W := .single ⟨rfl, rfl⟩
  refine ⟨⟨.W, ⟨.U, Or.inl ⟨rfl, rfl⟩, hUW⟩, N.memIn_of_mem (Or.inr ⟨rfl, rfl⟩)⟩, ?_,
    ⟨false, N.memIn_of_mem (Or.inl ⟨rfl, rfl⟩), ⟨.U, Or.inl ⟨rfl, rfl⟩, hUW⟩⟩, ?_,
    ⟨.U, .refl, hUW⟩, fun hc => ?_⟩
  · rintro ⟨w, h1, h2⟩; simp [N] at h1 h2; rcases h1 with ⟨-, rfl⟩; simp_all
  · rintro ⟨x, h1, h2⟩; simp [N] at h1 h2; cases x <;> simp_all
  · have := hc false .U .W (Or.inl ⟨rfl, rfl⟩) ⟨rfl, rfl⟩; simp [N] at this

/-- **Nesting as a route level.** In `N` the incidence grammar does not join `a` to `b`; adding the
nesting grammar does (`a — U — W — b`). -/
theorem nest_adds_route :
    ¬ Route N.inc (.inl false) (.inl true) ∧
      Route (fun p q => N.inc p q ∨ N.nest p q) (.inl false) (.inl true) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := (N.members_route_iff).mp h
    refine Reach.not_route_of_closed (S := {false}) ?_ rfl (by simp) this
    rintro x y hx ⟨w, h1, h2⟩
    simp only [Set.mem_singleton_iff] at hx; subst hx
    simp [N] at h1 h2; rcases h1 with rfl; rcases h2 with ⟨rfl, -⟩ | ⟨-, h⟩
    · rfl
    · cases h
  · have s1 : N.inc (.inl false) (.inr .U) := Or.inl ⟨rfl, rfl⟩
    have s2 : N.nest (.inr .U) (.inr .W) := Or.inl ⟨rfl, rfl⟩
    have s3 : N.inc (.inr .W) (.inl true) := Or.inr ⟨rfl, rfl⟩
    let r : Bool ⊕ Wn → Bool ⊕ Wn → Prop := fun p q => N.inc p q ∨ N.nest p q
    have t1 : Route r (.inl false) (.inr .U) := .single (Or.inl s1)
    have t2 : Route r (.inl false) (.inr .W) := t1.tail (Or.inr s2)
    exact t2.tail (Or.inl s3)

/-- **An empty shared subwhole gives no shared member.** `U` lies within `W` and within `V` and has no
member; `W` and `V` share no member, immediate or inherited. -/
def E : OrgAccount Bool Wn where
  mem x y := (x = false ∧ y = .W) ∨ (x = true ∧ y = .V)
  sub v w := v = .U ∧ (w = .W ∨ w = .V)
  lmm _ _ := False
  lww _ _ := False
  lmw _ _ := False

theorem within_E {v w : Wn} (h : E.Within v w) : v = w ∨ (v = .U ∧ (w = .W ∨ w = .V)) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    obtain ⟨rfl, h⟩ := hs
    rcases ih with rfl | ⟨-, h' | h'⟩
    · exact Or.inr ⟨rfl, h⟩
    · cases h'
    · cases h'

theorem empty_shared_sub : E.SharedSub .W .V ∧ ¬ E.OverlapIn .W .V ∧ ¬ E.Overlap .W .V := by
  refine ⟨⟨.U, .single ⟨rfl, Or.inl rfl⟩, .single ⟨rfl, Or.inr rfl⟩⟩, ?_, fun h => ?_⟩
  · rintro ⟨x, ⟨v, hv, hvw⟩, ⟨v', hv', hvw'⟩⟩
    rcases within_E hvw with rfl | ⟨rfl, -⟩ <;> rcases within_E hvw' with rfl | ⟨rfl, -⟩ <;>
      simp_all [E]
  · obtain ⟨x, h1, h2⟩ := h; simp [E] at h1 h2; cases x <;> simp_all

/-- **Inherited readings: disconnected in the incidence grammar, connected with nesting** (review R1,
probes P2, P3). In `N`, `U` and `W` overlap by an inherited member and `a`, `b` are inherited co-members,
yet neither pair is joined in the incidence grammar; in `E`, `W` and `V` share a subwhole and are not
joined in the incidence grammar. With the nesting level (`incNest`) each pair is joined
(`OrgAccount.route_of_overlapIn`, `OrgAccount.route_of_coMemIn`, `OrgAccount.conn_of_sharedSub`). -/
theorem inherited_needs_nesting :
    (N.OverlapIn .U .W ∧ ¬ Route N.inc (.inr .U) (.inr .W) ∧ Route N.incNest (.inr .U) (.inr .W)) ∧
    (N.CoMemIn false true ∧ ¬ Route N.inc (.inl false) (.inl true) ∧
      Route N.incNest (.inl false) (.inl true)) ∧
    (E.SharedSub .W .V ∧ ¬ Route E.inc (.inr .W) (.inr .V) ∧
      Relation.ReflTransGen E.incNest (.inr .W) (.inr .V)) := by
  obtain ⟨hci, -, hoi, hno, -, -⟩ := inherited_not_immediate
  obtain ⟨hss, -, hnoE⟩ := empty_shared_sub
  refine ⟨⟨hoi, fun h => ?_, N.route_of_overlapIn hoi⟩,
    ⟨hci, nest_adds_route.1, N.route_of_coMemIn hci⟩, ⟨hss, fun h => ?_, E.conn_of_sharedSub hss⟩⟩
  · refine Reach.not_route_of_closed (S := {Wn.U}) ?_ rfl (by simp) ((N.wholes_route_iff).mp h)
    rintro x y hx ⟨m, h1, h2⟩
    simp only [Set.mem_singleton_iff] at hx ⊢; subst hx
    cases m <;> cases y <;> simp [N] at h1 h2 ⊢
  · refine Reach.not_route_of_closed (S := {Wn.W}) ?_ rfl (by simp) ((E.wholes_route_iff).mp h)
    rintro x y hx ⟨m, h1, h2⟩
    simp only [Set.mem_singleton_iff] at hx ⊢; subst hx
    cases m <;> cases y <;> simp [E] at h1 h2 ⊢

/-- **Overlap without a shared subwhole** (no nesting in `Z`): `W1` and `W2` share `b` and share no
subwhole. -/
theorem overlap_without_sharedSub : Z.Overlap .W1 .W2 ∧ ¬ Z.SharedSub .W1 .W2 := by
  refine ⟨⟨.b, rfl, rfl⟩, fun ⟨v, h1, h2⟩ => ?_⟩
  have e : ∀ {x y : Wh}, Z.Within x y → x = y := by
    intro x y h; induction h with
    | refl => rfl
    | tail _ hs _ => exact hs.elim
  have := (e h1).symm.trans (e h2); cases this

/-! ### One versus two shared members -/

/-- **One shared member is fragile; two are robust** (`OrgAccount.overlap2_robust`). Account `T1`: `a ∈ W`,
`a ∈ V`, `b ∈ W`; withdrawing `a` leaves no shared member. -/
def T1 : OrgAccount Bool Bool where
  mem x y := x = false ∨ (x = true ∧ y = true)
  sub _ _ := False
  lmm _ _ := False
  lww _ _ := False
  lmw _ _ := False

theorem one_shared_fragile :
    T1.Overlap true false ∧ ¬ T1.Overlap2 true false ∧
      ¬ ∃ x, x ≠ false ∧ T1.mem x true ∧ T1.mem x false := by
  refine ⟨⟨false, Or.inl rfl, Or.inl rfl⟩, ?_, ?_⟩
  · rintro ⟨x, y, hxy, -, hx, -, hy⟩
    cases x <;> cases y <;> simp_all [T1]
  · rintro ⟨x, hx, -, h⟩; cases x <;> simp_all [T1]

/-- **Under `PairDetermines` one shared member does not force identity** (while two would,
`OrgAccount.eq_of_overlap2`). -/
theorem one_shared_distinct_under_pattern :
    T1.PairDetermines ∧ T1.Overlap true false ∧ (true : Bool) ≠ false := by
  refine ⟨?_, ⟨false, Or.inl rfl, Or.inl rfl⟩, by decide⟩
  intro x y w w' hxy hx hy hx' hy'
  cases x <;> cases y <;> simp_all [T1]

/-! ### Local versus whole-account connectedness -/

/-- **Account `G`**: members `0 1 2`; whole `()` has members `0, 2`; links `0 → 1 → 2`. The whole is
connected through the outside member `1` but not locally connected. -/
def G : OrgAccount (Fin 3) Unit where
  mem x _ := x ≠ 1
  sub _ _ := False
  lmm x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  lww _ _ := False
  lmw _ _ := False

theorem global_not_local : Conn G.lmm 0 2 ∧ ¬ G.LocallyConnectedIn () := by
  have h01 : Connected G.lmm 0 1 := Or.inl (Or.inl ⟨rfl, rfl⟩)
  have h12 : Connected G.lmm 1 2 := Or.inl (Or.inr ⟨rfl, rfl⟩)
  refine ⟨(Relation.ReflTransGen.single h01).tail h12, fun h => ?_⟩
  have hr := h 0 2 (by simp [G]) (by simp [G]) (by decide)
  -- a local route from 0 must step to a member of the whole or to the end 2; 0's only neighbour is 1
  obtain ⟨c, ⟨hc, hcI⟩, -⟩ := Relation.TransGen.head'_iff.mp hr
  revert hc hcI
  fin_cases c <;> simp [OneStep.Connected, G]

/-! ## §4 Families: the account-indexed verdicts -/

/-- Two accounts with the same members and wholes `W1 W2`: in `true` both `a` (`false`) and `b` (`true`)
are in `W1`; in `false` both are in `W2`. -/
def Fd : Bool → OrgAccount Bool Wh := fun s =>
  ⟨fun _ y => if s then y = .W1 else y = .W2, fun _ _ => False, fun _ _ => False, fun _ _ => False,
    fun _ _ => False⟩

/-- **Every account, but no one witness.** Co-membership of `a` and `b` is entailed; no single whole is
their common whole in every account; every account has an incidence route between them; no single route
(list of intermediates) lies in every account. -/
theorem every_not_particular :
    Entailed (fun _ : Bool => True) (fun s => (Fd s).CoMem false true) ∧
      (∀ w : Wh, ¬ Entailed (fun _ : Bool => True) (fun s => (Fd s).mem false w ∧ (Fd s).mem true w)) ∧
      EveryRoute (fun _ : Bool => True) (fun s => (Fd s).inc) (.inl false) (.inl true) ∧
      ¬ ParticularRoute (fun _ : Bool => True) (fun s => (Fd s).inc) (.inl false) (.inl true) := by
  have hco : ∀ s, (Fd s).CoMem false true := fun s => by
    cases s
    · exact ⟨.W2, rfl, rfl⟩
    · exact ⟨.W1, rfl, rfl⟩
  refine ⟨⟨⟨true, trivial⟩, fun s _ => hco s⟩, fun w hE => ?_,
    ⟨⟨true, trivial⟩, fun s _ => (Fd s).route_of_coMem (hco s)⟩, fun hp => ?_⟩
  · have h1 := (hE.2 true trivial).1; have h2 := (hE.2 false trivial).1
    simp [Fd] at h1 h2; rw [h1] at h2; cases h2
  · rw [particularRoute_iff_common_path] at hp
    obtain ⟨-, ms, hms⟩ := hp
    have hfirst : ∀ (ms : List (Bool ⊕ Wh)) (x : Bool ⊕ Wh),
        PathIn (Common (fun _ : Bool => True) (fun s => (Fd s).inc)) x ms (.inl true) →
        ∃ p q, Common (fun _ : Bool => True) (fun s => (Fd s).inc) p q := by
      intro ms x h
      cases ms with
      | nil => exact ⟨_, _, h⟩
      | cons m ms => exact ⟨_, _, h.1⟩
    obtain ⟨p, q, hpq⟩ := hfirst ms _ hms
    have h1 := hpq true trivial; have h2 := hpq false trivial
    rcases p with x | y <;> rcases q with x' | y' <;>
      simp [Fd, OrgAccount.inc, Reach.incStep] at h1 h2 <;> simp_all

/-- One account each: in `true` only `a` (`false`) is in `W1`; in `false` only `b` (`true`) is. -/
def Fp : Bool → OrgAccount Bool Wh := fun s =>
  ⟨fun x y => x = !s ∧ y = .W1, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False⟩

/-- **Pooled memberships manufacture a co-membership and a route present in no account.** -/
theorem pooled_comembership :
    Route (Pooled (fun _ : Bool => True) (fun s => (Fp s).inc)) (.inl false) (.inl true) ∧
      ¬ PossibleRoute (fun _ : Bool => True) (fun s => (Fp s).inc) (.inl false) (.inl true) ∧
      Excluded (fun _ : Bool => True) (fun s => (Fp s).CoMem false true) := by
  have p1 : Pooled (fun _ : Bool => True) (fun s => (Fp s).inc) (.inl false) (.inr .W1) :=
    ⟨true, trivial, show (Fp true).mem false .W1 from ⟨rfl, rfl⟩⟩
  have p2 : Pooled (fun _ : Bool => True) (fun s => (Fp s).inc) (.inr .W1) (.inl true) :=
    ⟨false, trivial, show (Fp false).mem true .W1 from ⟨rfl, rfl⟩⟩
  refine ⟨(Relation.TransGen.single p1).tail p2, ?_,
    ⟨⟨true, trivial⟩, fun s _ ⟨w, h1, h2⟩ => by cases s <;> simp [Fp] at h1 h2⟩⟩
  rintro ⟨s, -, hr⟩
  have hc := ((Fp s).members_route_iff).mp hr
  obtain ⟨c, ⟨w, h1, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hc
  obtain ⟨d, -, ⟨w', -, h2⟩⟩ := Relation.TransGen.tail'_iff.mp hc
  cases s <;> simp [Fp] at h1 h2

end Examples

end CascadeGen9.BookII.Incidence
