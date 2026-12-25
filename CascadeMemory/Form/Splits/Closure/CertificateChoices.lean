import CascadeMemory.Form.Splits.Closure.MinimalCertificates
import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# Relative splittings and trees from failure certificates

For finitely many coordinates and `C ∩ Γ` nonempty, the partitions along which `C` splits relative to `Γ` are
obtained by choosing one minimal failure certificate for each admitted failure, joining the coordinates of
each chosen set, and coarsening (`relSplits_iff_choice`).

Such a choice passes to the children of a tree as an assignment of cases: a child of a conjunction must accept
every success and reject the failures assigned to it, and dually for a disjunction.  Whether a tree of a given shape
decides `C` on `Γ` is therefore a condition on the sets of coordinates in which a success and a failure differ
(`GateShape.decides_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure

open Cascade.Causation.DifferenceHypergraph (Certifies Δ)

variable {ι : Type} {X : ι → Type}

theorem relSplits_iff_choice [Finite ι] {Γ C : Set (∀ i, X i)} (hD : (C ∩ Γ).Nonempty) (b : Setoid ι) :
    RelSplits (Quotient.mk b) Γ C ↔ ∃ S : (∀ i, X i) → Set ι,
      (∀ x ∈ Γ \ C, Minimal (Certifies Γ Cᶜ · x) (S x)) ∧
        Relation.EqvGen.setoid (fun i j => ∃ x ∈ Γ \ C, i ∈ S x ∧ j ∈ S x) ≤ b := by
  rw [ProductHull.relSplits_iff_hull]
  constructor
  · intro h
    have (x) (hx : x ∈ Γ \ C) : ∃ S, Minimal (Certifies Γ Cᶜ · x) S ∧ ∀ i ∈ S, ∀ j ∈ S, b i j := by
      have := mt (h x hx.1) hx.2
      simp only [ProductHull.hull, LocalHull.H, Set.mem_setOf_eq, not_forall, not_exists, not_and] at this
      obtain ⟨k, hk⟩ := this
      obtain ⟨S, hS, hm⟩ := exists_minimal_le_of_wellFoundedLT (Certifies Γ Cᶜ · x) {i | Quotient.mk b i = k}
        fun y hy e hC => hk y ⟨hC, hy⟩ fun i hi => (e i hi).symm
      exact ⟨S, hm, fun i hi j hj => Quotient.exact ((hS hi).trans (hS hj).symm)⟩
    choose! S hS using this
    refine ⟨S, fun x hx => (hS x hx).1, Setoid.eqvGen_le ?_⟩
    rintro i j ⟨x, hx, hi, hj⟩
    exact (hS x hx).2 i hi j hj
  · rintro ⟨S, hS, hb⟩ x hx hh
    by_contra hC
    obtain ⟨d, hd⟩ := hD
    obtain ⟨i, hi⟩ : (S x).Nonempty := Set.nonempty_iff_ne_empty.2 fun e =>
      (hS x ⟨hx, hC⟩).prop d hd.2 (by simp [e]) hd.1
    obtain ⟨z, hz, e⟩ := hh (Quotient.mk b i)
    exact (hS x ⟨hx, hC⟩).prop z hz.2 (fun j hj => (e j (Quotient.sound
      (hb (.rel _ _ ⟨x, ⟨hx, hC⟩, hj, hi⟩)))).symm) hz.1

/-- The shape of a tree of conjunctions (`true`) and disjunctions (`false`); each leaf names the coordinates its
condition may read. -/
inductive GateShape (ι : Type) : Type 1
  | leaf (S : Set ι) : GateShape ι
  | node (g : Bool) {κ : Type} (child : κ → GateShape ι) : GateShape ι

namespace GateShape

/-- `E` is the condition of a tree of this shape. -/
def Presents : GateShape ι → Set (∀ i, X i) → Prop
  | leaf S, E => Form.Splits.LocalHull.ReadsOnly S (· ∈ E)
  | node (κ := κ) true t, E => ∃ F : κ → Set (∀ i, X i), (∀ k, (t k).Presents (F k)) ∧ E = ⋂ k, F k
  | node (κ := κ) false t, E => ∃ F : κ → Set (∀ i, X i), (∀ k, (t k).Presents (F k)) ∧ E = ⋃ k, F k

/-- Successes `Y` and failures `N` can be passed down the shape so that at each leaf every remaining success and
failure differ, by `δ`, in a coordinate of the leaf.  A conjunction assigns each failure to a child, a
disjunction each success. -/
def Separates {A B : Type} (δ : A → B → Set ι) : GateShape ι → Set A → Set B → Prop
  | leaf S, Y, N => ∀ y ∈ Y, ∀ n ∈ N, (δ y n ∩ S).Nonempty
  | node (κ := κ) true t, Y, N => ∃ M : κ → Set B, N ⊆ ⋃ k, M k ∧ ∀ k, (t k).Separates δ Y (M k)
  | node (κ := κ) false t, Y, N => ∃ M : κ → Set A, Y ⊆ ⋃ k, M k ∧ ∀ k, (t k).Separates δ (M k) N

theorem presents_iff (t : GateShape ι) (Y N : Set (∀ i, X i)) :
    (∃ E, t.Presents E ∧ Y ⊆ E ∧ N ⊆ Eᶜ) ↔ t.Separates Δ Y N := by
  induction t generalizing Y N with
  | leaf S =>
    constructor
    · rintro ⟨E, hE, hY, hN⟩ y hy n hn
      by_contra h
      exact hN hn ((hE y n fun i hi => by_contra fun hne => h ⟨i, hne, hi⟩).1 (hY hy))
    · refine fun h => ⟨{x | ∃ y ∈ Y, Form.Splits.LocalHull.AgreeOn S x y}, fun x z e => exists_congr fun y =>
        and_congr_right fun _ => forall₂_congr fun i hi => by rw [e i hi], fun y hy => ⟨y, hy, fun _ _ => rfl⟩, ?_⟩
      rintro n hn ⟨y, hy, e⟩
      obtain ⟨i, hi, hS⟩ := h y hy n hn
      exact hi (e i hS).symm
  | node g t ih =>
    cases g <;> simp only [Separates, ← ih] <;> constructor
    · rintro ⟨_, ⟨F, hF, rfl⟩, hY, hN⟩
      exact ⟨F, hY, fun k => ⟨F k, hF k, subset_rfl, hN.trans (Set.compl_subset_compl.2 (Set.subset_iUnion F k))⟩⟩
    · rintro ⟨M, hM, h⟩
      choose F hF hY hN using h
      exact ⟨_, ⟨F, hF, rfl⟩, hM.trans (Set.iUnion_mono hY), by simpa [Set.compl_iUnion] using hN⟩
    · rintro ⟨_, ⟨F, hF, rfl⟩, hY, hN⟩
      exact ⟨fun k => (F k)ᶜ, by rwa [Set.compl_iInter] at hN, fun k =>
        ⟨F k, hF k, hY.trans (Set.iInter_subset F k), subset_rfl⟩⟩
    · rintro ⟨M, hM, h⟩
      choose F hF hY hN using h
      exact ⟨_, ⟨F, hF, rfl⟩, Set.subset_iInter hY, by
        rw [Set.compl_iInter]; exact hM.trans (Set.iUnion_mono hN)⟩

theorem decides_iff (t : GateShape ι) (Γ C : Set (∀ i, X i)) :
    (∃ E, t.Presents E ∧ ∀ x ∈ Γ, x ∈ C ↔ x ∈ E) ↔ t.Separates Δ (C ∩ Γ) (Γ \ C) := by
  rw [← presents_iff]
  refine exists_congr fun E => and_congr_right fun _ => ⟨fun h => ⟨fun x hx => (h x hx.2).1 hx.1,
    fun x hx => mt (h x hx.1).2 hx.2⟩, fun h x hx => ⟨fun hC => h.1 ⟨hC, hx⟩, fun hE => ?_⟩⟩
  exact by_contra fun hC => h.2 ⟨hx, hC⟩ hE

end GateShape

end Cascade.Form.Splits.Closure
