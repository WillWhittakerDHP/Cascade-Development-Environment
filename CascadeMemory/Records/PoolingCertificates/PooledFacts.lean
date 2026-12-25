import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# Verdicts read from pooled facts

A reading is a nonempty set of facts, and the pool of several readings is their union.  A verdict on sets of facts says
of every pool of admissible readings whether it holds of each of them exactly when, on such pools, it is inclusion in
one fixed set of facts (`sUnion_pooling_on_iff`).  This holds whichever nonempty readings are admissible.  A test of the
facts one at a time needs more: `sUnion_pooling_iff` splits a reading into its single facts, which must then be
admissible readings themselves (`pooling_without_singletons`).

If the readings are the graphs of the cases in a background `B`, a claim about a case can be read from the pool exactly
when it is locally refutable at order 1 (`locallyRefutable_one_iff_pooling`).  Over a nonempty set of bays this again
means inclusion in one fixed set of facts (`locallyRefutable_one_iff`); with no bays the only graph is empty and lies in
every set, so a claim that fails has no such form.
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates

variable {α I V : Type*}

theorem sUnion_pooling_on_iff {A : Set (Set α)} (hA : ∀ J ∈ A, J.Nonempty) (Φ : Set α → Prop) :
    (∀ S ⊆ A, S.Nonempty → (Φ (⋃₀ S) ↔ ∀ J ∈ S, Φ J)) ↔
      ∃ P : Set α, ∀ S ⊆ A, S.Nonempty → (Φ (⋃₀ S) ↔ ⋃₀ S ⊆ P) := by
  constructor
  · intro h
    refine ⟨⋃₀ {J ∈ A | Φ J}, fun S hS hne => ⟨fun hΦ => Set.sUnion_subset fun J hJ =>
      Set.subset_sUnion_of_mem ⟨hS hJ, (h S hS hne).1 hΦ J hJ⟩, fun hsub => ?_⟩⟩
    obtain ⟨J, hJ⟩ := hne
    obtain ⟨e, he⟩ := hA J (hS hJ)
    obtain ⟨K, hK, _⟩ := hsub ⟨J, hJ, he⟩
    have hT : {J ∈ A | Φ J} ⊆ A := Set.sep_subset _ _
    have pool := (h _ hT ⟨K, hK⟩).2 fun J hJ => hJ.2
    rw [← Set.union_eq_right.2 hsub, ← Set.sUnion_union,
      h _ (Set.union_subset hS hT) ⟨J, Or.inl hJ⟩] at pool
    exact (h S hS ⟨J, hJ⟩).2 fun J hJ => pool J (Or.inl hJ)
  · rintro ⟨P, hP⟩ S hS hne
    rw [hP S hS hne, Set.sUnion_subset_iff]
    refine forall₂_congr fun J hJ => ?_
    simpa using (hP {J} (Set.singleton_subset_iff.2 (hS hJ)) (Set.singleton_nonempty J)).symm

theorem pooling_without_singletons : ∃ Φ : Set Bool → Prop,
    (∀ S ⊆ {Set.univ}, S.Nonempty → (Φ (⋃₀ S) ↔ ∀ J ∈ S, Φ J)) ∧ ¬ (Φ Set.univ ↔ ∀ e, Φ {e}) := by
  refine ⟨(· = Set.univ), fun S hS hne => ?_, fun h => ?_⟩
  · obtain rfl := hne.subset_singleton_iff.1 hS
    simp
  · have := Set.ext_iff.1 (h.1 rfl true) false
    simp at this

/-- The facts of a case: which value each bay has. -/
def graph (x : Case I V) : Set (I × V) := {p | x p.1 = p.2}

theorem graph_subset_iff {x : Case I V} {P : Set (I × V)} : graph x ⊆ P ↔ ∀ i, (i, x i) ∈ P :=
  ⟨fun h _ => h rfl, fun h ⟨i, v⟩ e => by obtain rfl : x i = v := e; exact h i⟩

theorem locallyRefutable_one_iff [Nonempty I] {B : Family I V} {C : Case I V → Prop} :
    LocallyRefutable 1 B C ↔ ∃ P : Set (I × V), ∀ x, B x → (C x ↔ graph x ⊆ P) := by
  constructor
  · refine fun h => ⟨{p | ∃ y, B y ∧ C y ∧ y p.1 = p.2}, fun x hx => ?_⟩
    rw [graph_subset_iff]
    refine ⟨fun hC i => ⟨x, hx, hC, rfl⟩, fun hP => by_contra fun hC => ?_⟩
    obtain ⟨s, hs, ref⟩ := h x hx hC
    obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.1 hs
    obtain ⟨y, hy, hCy, e⟩ := hP i
    exact ref y hy hCy fun j hj => by rw [Finset.mem_singleton.1 (hi hj)]; exact e.symm
  · rintro ⟨P, hP⟩ x hx hC
    rw [hP x hx, graph_subset_iff, not_forall] at hC
    obtain ⟨i, hi⟩ := hC
    refine ⟨{i}, by simp, fun y hy hCy e => hi ?_⟩
    rw [e i (by simp)]
    exact graph_subset_iff.1 ((hP y hy).1 hCy) i

theorem locallyRefutable_one_iff_pooling {B : Family I V} {C : Case I V → Prop} :
    LocallyRefutable 1 B C ↔ ∃ Φ : Set (I × V) → Prop, (∀ x, B x → (Φ (graph x) ↔ C x)) ∧
      ∀ S ⊆ graph '' {x | B x}, S.Nonempty → (Φ (⋃₀ S) ↔ ∀ J ∈ S, Φ J) := by
  cases isEmpty_or_nonempty I
  · refine ⟨fun _ => ⟨fun _ => ∃ x, C x, fun x _ => ⟨fun ⟨y, hy⟩ => Subsingleton.elim y x ▸ hy, fun h => ⟨x, h⟩⟩,
      fun S _ hS => ⟨fun h _ _ => h, fun h => h _ hS.some_mem⟩⟩, fun _ x _ hC => ⟨∅, by simp, fun y _ hy _ =>
        hC (Subsingleton.elim y x ▸ hy)⟩⟩
  rw [locallyRefutable_one_iff]
  constructor
  · exact fun ⟨P, hP⟩ => ⟨(· ⊆ P), fun x hx => (hP x hx).symm, fun S _ _ => Set.sUnion_subset_iff⟩
  · rintro ⟨Φ, hC, h⟩
    obtain ⟨P, hP⟩ := (sUnion_pooling_on_iff (by
      rintro _ ⟨x, _, rfl⟩
      exact ‹Nonempty I›.elim fun i => ⟨(i, x i), rfl⟩) Φ).1 h
    refine ⟨P, fun x hx => (hC x hx).symm.trans ?_⟩
    simpa using hP {graph x} (Set.singleton_subset_iff.2 ⟨x, hx, rfl⟩) (Set.singleton_nonempty _)

end Cascade.Records.PoolingCertificates
