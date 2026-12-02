import Cascade.Relational
import Organization.Grain
import Organization.Incidence

/-!
# Organization.Correspondence — redescription along correspondences: transport, seams, back conditions

Redescription along **maps** — `push`, `pull`, the push/pull adjunction, the back condition,
exactness of composition and closure, the zoom theorem — is the general relational mathematics of
`Cascade.Relational` and is used here, not restated.  This module adds the facts about `pull` that
the correspondence results need (`pull_comp_le`, `pull_comp_eq_of_surj`, and its converse
`surj_of_pull_comp`) and redescription along correspondences.

A redescription of a carrier `A` by a carrier `B` along a **correspondence** `C : A → B → Prop`
lets a fine element participate in several coarse elements (seams, overlap) or in none.

## Transport along a correspondence
* `coarsen_allT_gc`: existential transport `Organization.Grain.coarsen C` and universal transport
  `allT C` are adjoint.
* `transR_comp_le`: over a covering correspondence, transporting a composite is below composing
  the transports.
* `transR_eq_iff_shareM`: **transport of identity is overlap** (`Organization.Incidence.ShareM C`).
* `transR_graph`: along the graph of a map, relation transport is `Cascade.Relational.push`.
* A quotient that joins two different intermediate witnesses (`QuotientJoin.push_comp_fails`,
  `QuotientJoin.not_back`); a seam (`Seam.seam_relates`, `Seam.empty_relates_nothing`,
  `Seam.seam_no_homog`).

## Exactness of composite transport
* **The middle exchange for correspondences.**  The composite of transports meets at a common
  *coarse* element; the transport of a composite at a common *fine* witness.  Composing transports
  is exact iff every pair of fine middles sharing a coarse element can be exchanged for one fine
  middle (`transR_comp_exact_iff`); a sufficient local condition is the **correspondence back
  condition** `CBack` (`transR_comp_eq_of_cback`).  For the graph of a map, co-participation is the
  kernel and `CBack` is exactly Book I's `Back` (`cback_graph_iff`), so `transR_comp_eq_of_cback`
  specializes to `Cascade.Relational.push_comp_eq_of_back`
  (`push_comp_eq_of_back_via_graph`, derived through the graph).  A **seam defeats the back
  condition** even for the identity relation (`Seam.seam_not_cback`).
* `transR_tc_le`: over a covering correspondence, transporting a closure is below the closure of
  the transport; the converse holds under `CBack` (`transR_tc_eq_of_cback`).
-/

namespace Organization.Correspondence
open Cascade.Relational Organization.Incidence

section General
variable {A B : Type}

/-! ## Pull along maps -/

section Pull
variable {f : A → B}

theorem pull_comp_le {S S' : B → B → Prop} {a c : A} :
    comp (pull f S) (pull f S') a c → pull f (fun x z => comp S S' x z) a c :=
  fun ⟨b, h, h'⟩ => ⟨f b, h, h'⟩

theorem pull_comp_eq_of_surj (hs : Function.Surjective f) {S S' : B → B → Prop} (a c : A) :
    pull f (fun x z => comp S S' x z) a c ↔ comp (pull f S) (pull f S') a c := by
  refine ⟨fun ⟨y, h, h'⟩ => ?_, pull_comp_le⟩
  obtain ⟨b, rfl⟩ := hs y; exact ⟨b, h, h'⟩

/-- **The converse, on an inhabited fine carrier.** -/
theorem surj_of_pull_comp [Nonempty A]
    (h : ∀ (S S' : B → B → Prop) (a c : A),
      pull f (fun x z => comp S S' x z) a c → comp (pull f S) (pull f S') a c) :
    Function.Surjective f := by
  intro b
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨a', h1, -⟩ := h (fun _ y => y = b) (fun x _ => x = b) a a ⟨b, rfl, rfl⟩
  exact ⟨a', h1⟩

end Pull

/-! ## Correspondences -/

section Corr
variable (C : A → B → Prop)

/-- Universal transport: a fine element is in `allT C Q` if every coarse element it participates
in satisfies `Q`. -/
def allT (Q : B → Prop) (a : A) : Prop := ∀ b, C a b → Q b

/-- **Existential and universal transport are adjoint.** -/
theorem coarsen_allT_gc (P : A → Prop) (Q : B → Prop) :
    (∀ b, Organization.Grain.coarsen C P b → Q b) ↔ ∀ a, P a → allT C Q a := by
  constructor
  · intro h a ha b hc; exact h b ⟨a, hc, ha⟩
  · rintro h b ⟨a, hc, ha⟩; exact h a ha b hc

/-- Relation transport along a correspondence (`Cᵒᵖ ; R ; C`). -/
def transR (R : A → A → Prop) (x y : B) : Prop := ∃ a a', C a x ∧ C a' y ∧ R a a'

variable {C}

/-- Over a covering correspondence, transporting a composite is below composing transports. -/
theorem transR_comp_le (hc : Organization.Grain.Covers C) {R R' : A → A → Prop} {x z : B} :
    transR C (fun a c => comp R R' a c) x z → comp (transR C R) (transR C R') x z := by
  rintro ⟨a, c, hx, hz, b, hr, hr'⟩
  obtain ⟨y, hy⟩ := hc b
  exact ⟨y, ⟨a, b, hx, hy, hr⟩, ⟨b, c, hy, hz, hr'⟩⟩

/-- **Transport of identity is overlap.** -/
theorem transR_eq_iff_shareM (x y : B) : transR C Eq x y ↔ ShareM C x y := by
  constructor
  · rintro ⟨a, a', hx, hy, rfl⟩; exact ⟨a, hx, hy⟩
  · rintro ⟨a, hx, hy⟩; exact ⟨a, a, hx, hy, rfl⟩

/-- Along the graph of a map, relation transport is Book I's `push`. -/
theorem transR_graph (f : A → B) (R : A → A → Prop) (x y : B) :
    transR (fun a b => f a = b) R x y ↔ push f R x y :=
  ⟨fun ⟨a, a', hx, hy, h⟩ => ⟨a, a', hx, hy, h⟩, fun ⟨a, a', hx, hy, h⟩ => ⟨a, a', hx, hy, h⟩⟩

/-! ### The middle exchange for correspondences -/

/-- **Composing transports is exact iff fine middles sharing a coarse element can be exchanged.**
The composite of transports passes through a common coarse element `y`, i.e. through two fine
middles `b`, `b'` that co-participate in `y` (`ShareW C b b'`); the transport of the composite
needs one fine middle. -/
theorem transR_comp_exact_iff {R R' : A → A → Prop} :
    (∀ x z, comp (transR C R) (transR C R') x z → transR C (fun a c => comp R R' a c) x z) ↔
      ∀ x z a b b' c, C a x → C c z → R a b → ShareW C b b' → R' b' c →
        transR C (fun a c => comp R R' a c) x z := by
  constructor
  · rintro h x z a b b' c hx hz hr ⟨y, hy, hy'⟩ hr'
    exact h x z ⟨y, ⟨a, b, hx, hy, hr⟩, ⟨b', c, hy', hz, hr'⟩⟩
  · rintro h x z ⟨y, ⟨a, b, hx, hy, hr⟩, ⟨b', c, hy', hz, hr'⟩⟩
    exact h x z a b b' c hx hz hr ⟨y, hy, hy'⟩ hr'

/-- **The correspondence back condition**: whatever `R'` does from one fine middle, it does —
up to every coarse element the target participates in — from every co-participating middle. -/
def CBack (C : A → B → Prop) (R' : A → A → Prop) : Prop :=
  ∀ b b' c z, ShareW C b b' → R' b' c → C c z → ∃ c', R' b c' ∧ C c' z

/-- **Under the correspondence back condition, transport commutes with composition.** -/
theorem transR_comp_eq_of_cback (hc : Organization.Grain.Covers C) {R R' : A → A → Prop}
    (hb : CBack C R') (x z : B) :
    transR C (fun a c => comp R R' a c) x z ↔ comp (transR C R) (transR C R') x z := by
  refine ⟨transR_comp_le hc, fun h => (transR_comp_exact_iff.2 ?_) x z h⟩
  intro x z a b b' c hx hz hr hs hr'
  obtain ⟨c', hr'', hz'⟩ := hb b b' c z hs hr' hz
  exact ⟨a, c', hx, hz', b, hr, hr''⟩

/-- **For the graph of a map, `CBack` is Book I's back condition**: co-participation in the graph
of `f` is the kernel of `f`. -/
theorem cback_graph_iff (f : A → B) (R' : A → A → Prop) :
    CBack (fun a b => f a = b) R' ↔ Back f R' := by
  constructor
  · intro h b b' c hbb hr
    obtain ⟨c', hr', hc'⟩ := h b b' c (f c) ⟨f b, rfl, hbb.symm⟩ hr rfl
    exact ⟨c', hc', hr'⟩
  · rintro h b b' c z ⟨y, hb, hb'⟩ hr rfl
    obtain ⟨c', hc', hr'⟩ := h b b' c (hb.trans hb'.symm) hr
    exact ⟨c', hr', hc'⟩

/-- **Book I's `push_comp_eq_of_back` is the graph instance** of `transR_comp_eq_of_cback`. -/
theorem push_comp_eq_of_back_via_graph {f : A → B} {R R' : A → A → Prop} (hb : Back f R')
    (x z : B) : push f (fun a c => comp R R' a c) x z ↔ comp (push f R) (push f R') x z := by
  have hc : Organization.Grain.Covers (fun a b => f a = b) := fun a => ⟨f a, rfl⟩
  rw [← transR_graph f, transR_comp_eq_of_cback hc ((cback_graph_iff f R').2 hb)]
  exact exists_congr (fun y => and_congr (transR_graph f R x y) (transR_graph f R' y z))

/-- Over a covering correspondence, transporting a closure is below the closure of the transport. -/
theorem transR_tc_le (hc : Organization.Grain.Covers C) {R : A → A → Prop} {x y : B} :
    transR C (Relation.TransGen R) x y → Relation.TransGen (transR C R) x y := by
  rintro ⟨a, a', hx, hy, h⟩
  induction h generalizing y with
  | single hr => exact .single ⟨_, _, hx, hy, hr⟩
  | @tail b c _ hr ih =>
    obtain ⟨w, hw⟩ := hc b
    exact (ih hw).tail ⟨b, c, hw, hy, hr⟩

/-- **Under the correspondence back condition, transport commutes with transitive closure**
(over a covering correspondence). -/
theorem transR_tc_eq_of_cback (hc : Organization.Grain.Covers C) {R : A → A → Prop}
    (hb : CBack C R) (x y : B) :
    transR C (Relation.TransGen R) x y ↔ Relation.TransGen (transR C R) x y := by
  refine ⟨transR_tc_le hc, fun h => ?_⟩
  induction h with
  | single h => obtain ⟨a, c, hx, hy, hr⟩ := h; exact ⟨a, c, hx, hy, .single hr⟩
  | @tail y z _ h ih =>
    obtain ⟨a, b, hx, hby, hab⟩ := ih
    obtain ⟨b', c, hb', hz, hr⟩ := h
    obtain ⟨c', hr', hz'⟩ := hb b b' c z ⟨y, hby, hb'⟩ hr hz
    exact ⟨a, c', hx, hz', hab.tail hr'⟩

/-- **The correspondence law in the general shape**: exactness of relation transport for
composites is `Cascade.Relational.ExchangeVia` with *co-participation* (`ShareW C`) as the middle
identification and the transported composite as the target.  Co-participation is in general the
kernel of no map (a seam relates two coarse elements that no single map identifies), so this is the
general shape, not `MiddleExchange`. -/
theorem transR_exact_iff_via {R R' : A → A → Prop} :
    (∀ x z, comp (transR C R) (transR C R') x z → transR C (fun a c => comp R R' a c) x z) ↔
      ExchangeVia (fun x b => ∃ a, C a x ∧ R a b) (ShareW C) (fun b' z => ∃ c, R' b' c ∧ C c z)
        (transR C (fun a c => comp R R' a c)) := by
  rw [transR_comp_exact_iff]
  constructor
  · rintro h x z ⟨b', ⟨b, ⟨a, hx, hr⟩, hs⟩, ⟨c, hr', hz⟩⟩; exact h x z a b b' c hx hz hr hs hr'
  · intro h x z a b b' c hx hz hr hs hr'; exact h x z ⟨b', ⟨b, ⟨a, hx, hr⟩, hs⟩, ⟨c, hr', hz⟩⟩

end Corr

end General

/-! ## Separating examples -/

/-! **A quotient joining two intermediate witnesses** (on `Cascade.Relational.push` and `Back`).
The spurious path itself is `Cascade.Abstraction.zoom_spurious_path`; its reading as a failure of
middle exchange is `Cascade.Relational.spurious_not_exchange`. -/
namespace QuotientJoin

/-- Composition is not preserved: the coarse composite holds, the pushed fine composite does not. -/
theorem push_comp_fails :
    comp (push Cascade.Abstraction.fRoom Cascade.Abstraction.Eroom)
        (push Cascade.Abstraction.fRoom Cascade.Abstraction.Eroom) 0 3 ∧
      ¬ push Cascade.Abstraction.fRoom
          (fun a c => comp Cascade.Abstraction.Eroom Cascade.Abstraction.Eroom a c) 0 3 := by
  refine ⟨⟨1, ⟨0, 1, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩,
    ⟨2, 3, by decide, by decide, Or.inr ⟨rfl, rfl⟩⟩⟩, ?_⟩
  rintro ⟨a, c, -, -, b, h1, h2⟩
  simp only [Cascade.Abstraction.Eroom] at h1 h2
  rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- The back condition fails for this map, as it must. -/
theorem not_back : ¬ Back Cascade.Abstraction.fRoom Cascade.Abstraction.Eroom := by
  intro h
  obtain ⟨c', -, hr⟩ := h 1 2 3 (by decide) (Or.inr ⟨rfl, rfl⟩)
  simp only [Cascade.Abstraction.Eroom] at hr
  rcases hr with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

end QuotientJoin

/-! **A seam**: a fine portion participating in two coarse regions. -/
namespace Seam
/-- Fine portions `0` (in region `false`), `1` (the seam, in both), `2` (in region `true`). -/
def C : Fin 3 → Bool → Prop := fun f c => (f = 0 ∧ c = false) ∨ f = 1 ∨ (f = 2 ∧ c = true)

/-- With no fine relation beyond identity, the two coarse regions are related through the seam. -/
theorem seam_relates : transR C Eq false true ∧ ShareM C false true :=
  ⟨⟨1, 1, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), rfl⟩, ⟨1, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩⟩

/-- The transported empty relation relates nothing: the relatedness above is the seam's. -/
theorem empty_relates_nothing (x y : Bool) : ¬ transR C (fun _ _ => False) x y :=
  fun ⟨_, _, _, _, h⟩ => h

/-- Exclusive coarse classifications at the seam admit no homogeneous fine classification. -/
theorem seam_no_homog : ¬ ∃ Kf, Organization.Grain.Homog C Kf (fun c => c = true) :=
  Organization.Grain.seam_no_homog (f := (1 : Fin 3)) (c₁ := true) (c₂ := false)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) rfl (by decide)

/-- **A seam defeats the correspondence back condition, even for identity**: portion `0` shares
region `false` with the seam `1`, and the seam reaches region `true` by identity, but `0` reaches
no element of region `true` by identity. -/
theorem seam_not_cback : ¬ CBack C Eq := by
  intro h
  obtain ⟨c', rfl, hc⟩ := h 0 1 1 true ⟨false, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl rfl)⟩ rfl
    (Or.inr (Or.inl rfl))
  rcases hc with ⟨-, h⟩ | h | ⟨h, -⟩ <;> exact absurd h (by decide)

end Seam

end Organization.Correspondence
