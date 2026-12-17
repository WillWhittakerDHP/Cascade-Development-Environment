import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Lifting
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Book I · Reach: local routes, length zero, direction, cuts, known links and two-sorted chains (2March04)

STATUS: 2March04 Steward construction, proposed, **not seated**. A new additive Book I chapter: no r6,
1March06, 2March02 or 2March03 declaration is changed. It contains the general relation results that the
2March04 Book II organizational-relation exploration (`CascadeGen9.Books.II.Incidence` and its cases)
uses, plus general companions stated beside them. All are statable with Book I concepts alone (a
relation, a set of permitted intermediates, a family of accounts, the four verdicts). Their
organizational reading (membership, wholes, links) is Book II.

**Consumers (2March05 correction; replaces the 2March04 blanket promise that every unconsumed companion
is marked).** Code references only (comments and docstrings excluded), searched over every `CascadeGen9`
module of candidate `2March05-I1`. Used in code outside this chapter: `LocallyConnected`,
`routeVia_of_shared`, `Linked`, `route_of_linked_ne`, `Closed`, `not_route_of_closed`,
`not_linked_iff_cut`, `excluded_linked_iff_cuts`, `incStep`, `CoIn`, `ShareIn`, `incStep_symm`,
`not_incStep_inl_inl`, `not_incStep_inr_inr`, `route_inl_inl_iff`, `route_inr_inr_iff`. Used only inside
this chapter (supporting lemmas): `routeVia_trans` (through `routeVia_of_shared`, which Book II
`Incidence` calls), `connected_symm`, `linked_symm`, `linked_equivalence`, `component`,
`mem_of_route_closed`, `Sound`, `Complete`, `route_of_known`, `no_route_of_complete`. **No consumer yet**
(companions): `route_of_local`, `linked_of_route`, `component_eq_iff`, `route_reverse_of_symm`,
`everyRoute_of_known`, `excluded_of_complete`, `path_within`, `route_inl_inr_iff`, `coIn_iff_two_step`.
The `Examples` are separating controls, cited by the prose, not consumers. The Book II consumer named below
for the two-sorted chains is `Incidence`, which uses `route_inl_inl_iff` and `route_inr_inr_iff`, not
`route_inl_inr_iff`. Where the record below says "Consumer: Book II ...", the use may be indirect through
a listed lemma.

## Source and dependency record (Formulation routine v0.1.3, step 3)

* **Local composition** `routeVia_trans`: the lemma recorded as missing by 2March01
  (`Organization` module note, "the members-only form of `route_of_overlap` ... needs the missing Book I
  lemma `OneStep.routeVia_trans`"). Natural home r6 `OneStep`; placed here additively so that the
  evaluated r6/1March06 chapter bytes are not touched beyond the documentation corrections. It is the
  first Book I consumer of `OneStep.RouteVia` beyond r6. Pinned Mathlib has no `RouteVia`; the proof uses
  `OneStep.transGen_of_imp` and `Relation.TransGen.trans`. Consumer: Book II
  `Incidence.routeVia_through_shared_member`.
* **Length zero and components** (`Linked`, `linked_equivalence`, `component_eq_iff`): Mathlib
  `Relation.ReflTransGen` and `Relation.ReflTransGen.symmetric`; Book I `OneStep.Connected`. A route of
  positive length (`OneStep.Route`, `Relation.TransGen`) is not reflexive (`Examples.isolated_no_self_route`),
  so components need the length-zero closure.
* **Cuts** (`not_route_of_closed`, `not_linked_iff_cut`): actual disconnection is a universal statement over
  one complete account: a set containing one end, closed under the steps, and missing the other end. No
  Mathlib theorem of this form for an arbitrary relation was found; proved here by induction.
* **Known links** (`Sound`, `Complete`, `route_of_known`, `no_route_of_complete`, family forms): a record
  that lists links of an account is *sound* when every listed link holds and *complete* when every link
  of the account is listed. Soundness suffices for a known route to be a route. For "no route",
  soundness alone does not suffice (`Examples.unknown_not_disconnected`, `Examples.no_known_route_mixed`);
  completeness suffices (`no_route_of_complete`, `excluded_of_complete`) but is **not necessary**
  (`Examples.incomplete_record_no_route`); the **exact** condition in one account is a cut
  (`not_linked_iff_cut`), and on a family it is a cut in every account (`excluded_linked_iff_cuts`). This is
  the route counterpart of the corrected r6/1March06 `Register` coverage direction (positive coverage
  from a register needs no premise; inferring absence from register silence needs a further premise, of
  which exhaustiveness is one sufficient form).
* **Loop erasure — a Mathlib-level remark, not yet connected to `Route`** (`path_within`, companion):
  Mathlib `SimpleGraph.Walk.bypass`, `bypass_isPath` and `support_bypass_subset_support`, called. For a
  walk in a simple graph, erasing repeated vertices keeps the endpoints and any restriction of the vertices
  to a set; it can lose a "passes through `m`" constraint (`Examples.erasure_loses_visit`, with
  `SimpleGraph.Walk.isPath_iff_nil`). No bridge from `OneStep.Route`/`RouteVia` (`Relation.TransGen`) to
  `SimpleGraph.Walk` is proved here, and a simple graph cannot represent a directed grammar; so this is
  not yet a theorem about the project's routes.
* **Two-sorted chains** (`incStep`, `CoIn`, `ShareIn`, `route_inl_inl_iff`, `route_inr_inr_iff`,
  `route_inl_inr_iff`): a heterogeneous relation `I : M → W → Prop` read without direction on the sum
  `M ⊕ W`. Routes between two left elements are exactly routes of the left projection `CoIn I` (share a
  right element); routes between two right elements are exactly routes of the right projection `ShareIn I`
  (share a left element). No pinned Mathlib or Cascade theorem states this for relations (Mathlib has
  bipartite *graphs* and `SimpleGraph.Walk`, not this projection); r6 `Grain`/`Coarse` project along a
  function, not along a relation. Consumer: Book II `Incidence` (membership as `I`).

No physical notion enters. No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookI.Reach

open Cascade.QuestionStatus CascadeGen9.BookI.OneStep CascadeGen9.BookI.Summaries

universe u v w

/-! ## §1 Local routes -/

section Local

variable {B : Type u}

/-- **Local routes compose through a permitted intermediate** (2March01 recorded gap). -/
theorem routeVia_trans {r : B → B → Prop} {I : Set B} {a m b : B} (h₁ : RouteVia r I a m)
    (h₂ : RouteVia r I m b) (hm : m ∈ I) : RouteVia r I a b := by
  have h₁' : RouteVia r I a m → Relation.TransGen (fun x y => r x y ∧ (y = b ∨ y ∈ I)) a m :=
    transGen_of_imp (fun x y hxy => ⟨hxy.1, Or.inr (hxy.2.elim (fun h => h ▸ hm) id)⟩)
  exact (h₁' h₁).trans h₂

/-- **A set is locally connected by `r`** when any two distinct elements are joined by a route whose
intermediates stay in the set. -/
def LocallyConnected (r : B → B → Prop) (S : Set B) : Prop :=
  ∀ x y, x ∈ S → y ∈ S → x ≠ y → RouteVia r S x y

/-- **Local connection through a shared element.** Two locally connected sets sharing `m`: every element
of the first reaches every element of the second (or is it) by a route staying in their union. -/
theorem routeVia_of_shared {r : B → B → Prop} {S T : Set B} (hS : LocallyConnected r S)
    (hT : LocallyConnected r T) {m : B} (hmS : m ∈ S) (hmT : m ∈ T) {a b : B} (ha : a ∈ S)
    (hb : b ∈ T) : a = b ∨ RouteVia r (S ∪ T) a b := by
  have mS : ∀ {x y}, RouteVia r S x y → RouteVia r (S ∪ T) x y :=
    fun h => routeVia_mono Set.subset_union_left h
  have mT : ∀ {x y}, RouteVia r T x y → RouteVia r (S ∪ T) x y :=
    fun h => routeVia_mono Set.subset_union_right h
  by_cases hab : a = b
  · exact Or.inl hab
  right
  by_cases ham : a = m
  · subst ham; exact mT (hT a b hmT hb hab)
  by_cases hmb : m = b
  · subst hmb; exact mS (hS a m ha hmS ham)
  exact routeVia_trans (mS (hS a m ha hmS ham)) (mT (hT m b hmT hb hmb)) (Or.inl hmS)

/-- A local route is a route (r6, restated for the reader; companion). -/
theorem route_of_local {r : B → B → Prop} {S : Set B} {a b : B} (h : RouteVia r S a b) : Route r a b :=
  routeVia_route h

end Local

/-! ## §2 Length zero, components and direction -/

section Linked

variable {B : Type u}

/-- **Linked**: joined by a route of the undirected relation of length zero or more. -/
def Linked (r : B → B → Prop) (a b : B) : Prop := Relation.ReflTransGen (Connected r) a b

theorem connected_symm {r : B → B → Prop} {a b : B} (h : Connected r a b) : Connected r b a :=
  h.symm

/-- Linked is symmetric. -/
theorem linked_symm {r : B → B → Prop} {a b : B} (h : Linked r a b) : Linked r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (connected_symm hbc) ih

/-- **Linked is an equivalence relation** (needs length zero for reflexivity). -/
theorem linked_equivalence (r : B → B → Prop) : Equivalence (Linked r) :=
  ⟨fun _ => Relation.ReflTransGen.refl, linked_symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- A route of positive length of the undirected relation gives linked. -/
theorem linked_of_route {r : B → B → Prop} {a b : B} (h : Route (Connected r) a b) : Linked r a b :=
  h.to_reflTransGen

/-- Linked between distinct elements is a positive-length undirected route. -/
theorem route_of_linked_ne {r : B → B → Prop} {a b : B} (h : Linked r a b) (hne : a ≠ b) :
    Route (Connected r) a b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
  · exact absurd h.symm hne
  · exact h

/-- **The component** of `a`. -/
def component (r : B → B → Prop) (a : B) : Set B := {b | Linked r a b}

/-- Two elements have the same component exactly when they are linked (companion). -/
theorem component_eq_iff {r : B → B → Prop} {a b : B} : component r a = component r b ↔ Linked r a b := by
  have E := linked_equivalence r
  constructor
  · intro h
    have : b ∈ component r b := E.refl b
    rw [← h] at this; exact this
  · intro h; ext c
    exact ⟨fun hc => E.trans (E.symm h) hc, fun hc => E.trans h hc⟩

/-- A directed route reverses under a symmetric relation (companion). -/
theorem route_reverse_of_symm {r : B → B → Prop} (hs : ∀ x y, r x y → r y x) {a b : B}
    (h : Route r a b) : Route r b a := by
  induction h with
  | single h => exact .single (hs _ _ h)
  | tail _ hbc ih => exact Relation.TransGen.head (hs _ _ hbc) ih

end Linked

/-! ## §3 Cuts: actual disconnection in one complete account -/

section Cut

variable {B : Type u}

/-- A set closed under the steps of `r`. -/
def Closed (r : B → B → Prop) (S : Set B) : Prop := ∀ x y, x ∈ S → r x y → y ∈ S

/-- **A closed set containing the start contains every end of a route.** -/
theorem mem_of_route_closed {r : B → B → Prop} {S : Set B} (hS : Closed r S) {a b : B} (ha : a ∈ S)
    (h : Route r a b) : b ∈ S := by
  induction h with
  | single h => exact hS _ _ ha h
  | tail _ h ih => exact hS _ _ ih h

/-- **No route across a cut.** -/
theorem not_route_of_closed {r : B → B → Prop} {S : Set B} (hS : Closed r S) {a b : B} (ha : a ∈ S)
    (hb : b ∉ S) : ¬ Route r a b :=
  fun h => hb (mem_of_route_closed hS ha h)

/-- **Disconnection is exactly a cut.** Two elements are not linked exactly when some set closed under the
undirected steps contains the first and not the second (the component of the first is one). -/
theorem not_linked_iff_cut {r : B → B → Prop} {a b : B} :
    ¬ Linked r a b ↔ ∃ S : Set B, Closed (Connected r) S ∧ a ∈ S ∧ b ∉ S := by
  constructor
  · intro h
    exact ⟨component r a, fun x y hx hxy => Relation.ReflTransGen.tail hx hxy,
      Relation.ReflTransGen.refl, h⟩
  · rintro ⟨S, hS, ha, hb⟩ h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
    · exact hb (h ▸ ha)
    · exact hb (mem_of_route_closed hS ha h)

end Cut

/-! ## §4 Known links: soundness versus completeness -/

section Known

variable {W : Type u} {B : Type v}

/-- A record of links `k` is **sound** for the account relation `r`: every listed link holds. -/
def Sound (k r : B → B → Prop) : Prop := ∀ x y, k x y → r x y

/-- A record of links `k` is **complete** for `r`: every link of the account is listed. -/
def Complete (k r : B → B → Prop) : Prop := ∀ x y, r x y → k x y

/-- **A known route is a route** (soundness suffices). -/
theorem route_of_known {k r : B → B → Prop} (hs : Sound k r) {a b : B} (h : Route k a b) : Route r a b :=
  transGen_of_imp hs h

/-- **Completeness of a record suffices for "no route"** (not necessary: `Examples.incomplete_record_no_route`;
the exact condition is a cut, `not_linked_iff_cut`). -/
theorem no_route_of_complete {k r : B → B → Prop} (hc : Complete k r) {a b : B} (h : ¬ Route k a b) :
    ¬ Route r a b :=
  fun hr => h (transGen_of_imp hc hr)

/-- **Family form, positive** (companion). A record sound in every account of an inhabited family turns a
known route into a route in every account (and the listed path is the same in every account). -/
theorem everyRoute_of_known {F : W → Prop} {acc : W → B → B → Prop} {k : B → B → Prop}
    (hne : ∃ w, F w) (hs : ∀ w, F w → Sound k (acc w)) {a b : B} (h : Route k a b) :
    EveryRoute F acc a b ∧ ∃ ms, ∀ w, F w → PathIn (acc w) a ms b := by
  obtain ⟨ms, hms⟩ := Lifting.exists_pathIn_of_route h
  exact ⟨⟨hne, fun w hw => route_of_known (hs w hw) h⟩,
    ⟨ms, fun w hw => pathIn_mono (hs w hw) hms⟩⟩

/-- **Family form, negative (sufficient condition; companion).** A record complete in every account of an inhabited
family, with no listed route, excludes a route. -/
theorem excluded_of_complete {F : W → Prop} {acc : W → B → B → Prop} {k : B → B → Prop}
    (hne : ∃ w, F w) (hc : ∀ w, F w → Complete k (acc w)) {a b : B} (h : ¬ Route k a b) :
    Excluded F (fun w => Route (acc w) a b) :=
  ⟨hne, fun w hw => no_route_of_complete (hc w hw) h⟩

/-- **Family form, exact.** Being linked is excluded on a family exactly when the family is inhabited and
every compatible account has its own cut (the cut may differ between accounts). -/
theorem excluded_linked_iff_cuts {F : W → Prop} {acc : W → B → B → Prop} {a b : B} :
    Excluded F (fun w => Linked (acc w) a b) ↔
      (∃ w, F w) ∧ ∀ w, F w → ∃ S : Set B, Closed (Connected (acc w)) S ∧ a ∈ S ∧ b ∉ S :=
  ⟨fun ⟨hne, h⟩ => ⟨hne, fun w hw => not_linked_iff_cut.mp (h w hw)⟩,
    fun ⟨hne, h⟩ => ⟨hne, fun w hw => not_linked_iff_cut.mpr (h w hw)⟩⟩

end Known

/-! ## §5 Loop erasure (Mathlib `SimpleGraph.Walk.bypass`, called) -/

section Erasure

variable {V : Type u} [DecidableEq V]

/-- **Repeated vertices can be removed without leaving a permitted set.** -/
theorem path_within {G : SimpleGraph V} {x y : V} (p : G.Walk x y) {I : Set V}
    (h : ∀ z ∈ p.support, z ∈ I) : ∃ q : G.Walk x y, q.IsPath ∧ ∀ z ∈ q.support, z ∈ I :=
  ⟨p.bypass, p.bypass_isPath, fun z hz => h z (p.support_bypass_subset_support hz)⟩

end Erasure

/-! ## §6 Two-sorted chains -/

section TwoSorted

variable {M : Type u} {N : Type v} (I : M → N → Prop)

/-- **The undirected two-sorted step** on `M ⊕ N`: a left element and a right element are joined when
`I` relates them. Two elements of the same sort are never joined by one step. -/
def incStep : M ⊕ N → M ⊕ N → Prop
  | .inl a, .inr x => I a x
  | .inr x, .inl a => I a x
  | _, _ => False

/-- The left projection: two left elements share a right element. -/
def CoIn (a b : M) : Prop := ∃ x, I a x ∧ I b x

/-- The right projection: two right elements share a left element. -/
def ShareIn (x y : N) : Prop := ∃ a, I a x ∧ I a y

theorem incStep_symm {p q : M ⊕ N} (h : incStep I p q) : incStep I q p := by
  rcases p with a | x <;> rcases q with b | y <;> simp only [incStep] at h ⊢ <;> exact h

theorem not_incStep_inl_inl (a b : M) : ¬ incStep I (.inl a) (.inl b) := fun h => h

theorem not_incStep_inr_inr (x y : N) : ¬ incStep I (.inr x) (.inr y) := fun h => h

/-- Invariant for the projection theorem. -/
private def Proj : M ⊕ N → M ⊕ N → Prop
  | .inl a, .inl b => Route (CoIn I) a b
  | .inl a, .inr y => ∃ b, Relation.ReflTransGen (CoIn I) a b ∧ I b y
  | .inr x, .inl b => ∃ a, I a x ∧ Relation.ReflTransGen (CoIn I) a b
  | .inr x, .inr y => ∃ a b, I a x ∧ Relation.ReflTransGen (CoIn I) a b ∧ I b y

private theorem proj_of_route {p q : M ⊕ N} (h : Route (incStep I) p q) : Proj I p q := by
  induction h with
  | @single q hq =>
    rcases p with a | x <;> rcases q with b | y <;> simp only [incStep] at hq
    · exact ⟨a, .refl, hq⟩
    · exact ⟨b, hq, .refl⟩
  | @tail q z _ hz ih =>
    rcases p with a | x <;> rcases q with b | y <;> rcases z with c | t <;>
      simp only [incStep] at hz <;> simp only [Proj] at ih ⊢
    · exact ⟨b, ih.to_reflTransGen, hz⟩
    · obtain ⟨b, hab, hb⟩ := ih
      exact Relation.TransGen.tail' hab ⟨y, hb, hz⟩
    · obtain ⟨a, ha, hab⟩ := ih
      exact ⟨a, b, ha, hab, hz⟩
    · obtain ⟨a, b, ha, hab, hb⟩ := ih
      exact ⟨a, ha, hab.tail ⟨y, hb, hz⟩⟩

private theorem route_of_coIn {a b : M} (h : Route (CoIn I) a b) :
    Route (incStep I) (.inl a) (.inl b) := by
  induction h with
  | single h =>
    obtain ⟨x, ha, hb⟩ := h
    exact Relation.TransGen.tail (.single (show incStep I (.inl a) (.inr x) from ha))
      (show incStep I (.inr x) (.inl _) from hb)
  | tail _ h ih =>
    obtain ⟨x, hb, hc⟩ := h
    exact (ih.tail (show incStep I (.inl _) (.inr x) from hb)).tail
      (show incStep I (.inr x) (.inl _) from hc)

/-- **Left-to-left chains are routes of the left projection.** -/
theorem route_inl_inl_iff {a b : M} :
    Route (incStep I) (.inl a) (.inl b) ↔ Route (CoIn I) a b :=
  ⟨fun h => proj_of_route I h, route_of_coIn I⟩

/-- **Left-to-right chains** reach a right element through a left element linked to the start. -/
theorem route_inl_inr_iff {a : M} {y : N} :
    Route (incStep I) (.inl a) (.inr y) ↔ ∃ b, Relation.ReflTransGen (CoIn I) a b ∧ I b y := by
  refine ⟨fun h => proj_of_route I h, fun ⟨b, hab, hb⟩ => ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with rfl | hab
  · exact .single (show incStep I (.inl _) (.inr y) from hb)
  · exact (route_of_coIn I hab).tail (show incStep I (.inl b) (.inr y) from hb)

private theorem shareIn_of_chain {a b : M} (h : Relation.ReflTransGen (CoIn I) a b) :
    ∀ {x y : N}, I a x → I b y → Route (ShareIn I) x y := by
  induction h with
  | refl => intro x y hx hy; exact .single ⟨_, hx, hy⟩
  | tail _ hbc ih =>
    intro x y hx hy
    obtain ⟨t, hb, hc⟩ := hbc
    exact (ih hx hb).tail ⟨_, hc, hy⟩

private theorem route_of_shareIn {x y : N} (h : Route (ShareIn I) x y) :
    Route (incStep I) (.inr x) (.inr y) := by
  induction h with
  | single h =>
    obtain ⟨a, hx, hy⟩ := h
    exact Relation.TransGen.tail (.single (show incStep I (.inr x) (.inl a) from hx))
      (show incStep I (.inl a) (.inr _) from hy)
  | tail _ h ih =>
    obtain ⟨a, hb, hc⟩ := h
    exact (ih.tail (show incStep I (.inr _) (.inl a) from hb)).tail
      (show incStep I (.inl a) (.inr _) from hc)

/-- **Right-to-right chains are routes of the right projection.** -/
theorem route_inr_inr_iff {x y : N} :
    Route (incStep I) (.inr x) (.inr y) ↔ Route (ShareIn I) x y := by
  refine ⟨fun h => ?_, route_of_shareIn I⟩
  obtain ⟨a, b, ha, hab, hb⟩ := proj_of_route I h
  exact shareIn_of_chain I hab ha hb

/-- **Two left elements sharing a right element are joined by a two-step chain** (and never by one). -/
theorem coIn_iff_two_step {a b : M} :
    CoIn I a b ↔ ∃ x, incStep I (.inl a) (.inr x) ∧ incStep I (.inr x) (.inl b) := Iff.rfl

end TwoSorted

/-! ## §7 Controls -/

namespace Examples

/-- **A route of positive length is not reflexive**: an isolated element has no route to itself, while it
is linked to itself (length zero). -/
theorem isolated_no_self_route :
    ¬ Route (Connected (fun _ _ : Unit => False)) () () ∧ Linked (fun _ _ : Unit => False) () () := by
  refine ⟨fun h => ?_, .refl⟩
  cases h with
  | single h => exact h.elim id id
  | tail _ h => exact h.elim id id

/-- **Directed routes do not reverse.** -/
theorem route_not_reverse :
    Route (fun x y : Bool => x = false ∧ y = true) false true ∧
      ¬ Route (fun x y : Bool => x = false ∧ y = true) true false := by
  refine ⟨.single ⟨rfl, rfl⟩, not_route_of_closed (S := {true}) ?_ rfl (by simp)⟩
  rintro x y hx ⟨rfl, -⟩; simp at hx

/-- **No known route is not disconnection.** The listed links (none) are sound, no listed route joins
`false` to `true`, and the account has the link. -/
theorem unknown_not_disconnected :
    Sound (fun _ _ : Bool => False) (fun x y => x = false ∧ y = true) ∧
      ¬ Route (fun _ _ : Bool => False) false true ∧
      Route (fun x y : Bool => x = false ∧ y = true) false true :=
  ⟨fun _ _ h => h.elim, fun h => by cases h with | single h => exact h | tail _ h => exact h,
    .single ⟨rfl, rfl⟩⟩

/-- **Completeness is not necessary for "no route".** The record lists only `0 → 1` (it omits the account's
link `2 → 0`, so it is not complete); no route `0 → 2` is listed, and the account has none either. -/
theorem incomplete_record_no_route :
    let r : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 0)
    let k : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1
    Sound k r ∧ ¬ Complete k r ∧ ¬ Route k 0 2 ∧ ¬ Route r 0 2 := by
  intro r k
  refine ⟨fun x y h => Or.inl h, fun h => ?_, not_route_of_closed (S := {0, 1}) ?_ (by simp) (by decide),
    not_route_of_closed (S := {0, 1}) ?_ (by simp) (by decide)⟩
  · have := h 2 0 (Or.inr ⟨rfl, rfl⟩); exact absurd this.1 (by decide)
  · rintro x y hx ⟨-, rfl⟩; simp
  · rintro x y hx (⟨-, rfl⟩ | ⟨rfl, -⟩)
    · simp
    · simp at hx

/-- **A sound record without a listed route leaves the route mixed.** Two accounts (`true`: the link
holds; `false`: no link); the empty record is sound in both. -/
theorem no_known_route_mixed :
    let acc : Bool → Bool → Bool → Prop := fun w x y => w = true ∧ x = false ∧ y = true
    (∀ w, Sound (fun _ _ : Bool => False) (acc w)) ∧
      MixedAnswers (fun _ : Bool => True) (fun w => Route (acc w) false true) := by
  intro acc
  refine ⟨fun _ _ _ h => h.elim, ⟨true, trivial, .single ⟨rfl, rfl, rfl⟩⟩, ⟨false, trivial, fun h => ?_⟩⟩
  cases h with
  | single h => exact absurd h.1 (by decide)
  | tail _ h => exact absurd h.1 (by decide)

/-- **Loop erasure can lose a "passes through" constraint.** In the graph with one edge `u — m`, the walk
`u → m → u` passes through `m`; every path from `u` to `u` is the empty walk and does not. -/
theorem erasure_loses_visit :
    let G : SimpleGraph Bool := SimpleGraph.fromRel (fun x y => x = false ∧ y = true)
    (∃ p : G.Walk false false, true ∈ p.support) ∧
      ∀ q : G.Walk false false, q.IsPath → true ∉ q.support := by
  intro G
  have hadj : G.Adj false true := by simp [G, SimpleGraph.fromRel_adj]
  refine ⟨⟨.cons hadj (.cons hadj.symm .nil), by simp⟩, fun q hq => ?_⟩
  rw [SimpleGraph.Walk.isPath_iff_nil, SimpleGraph.Walk.nil_iff_support_eq] at hq
  rw [hq]; simp

end Examples

end CascadeGen9.BookI.Reach
