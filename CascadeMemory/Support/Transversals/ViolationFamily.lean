import Cascade.Support

/-!
# Supports are the minimal transversals of the violation family

A situation violates the premises of `C` that fail there (`viol`).  A premise set excludes `X` exactly when it meets the
violation set of every situation whose answer lies in `X`, with no finiteness (`excludes_iff_meets_viol`), and the
supports are the inclusion-minimal sets that do (`isSupport_iff_minimal_transversal`).  Dually, removing `D` from the
catalogue loses the exclusion exactly when `D` contains the violation set of some such situation
(`not_excludes_diff_iff`).  When no situation of the background has an unwanted answer, `∅` is the only support
(`empty_unique_support`).
-/

namespace Cascade.Support.Transversals
open Cascade.Support

variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A)

/-- The premises of `C` that the situation `m` violates. -/
def viol (C : Set P) (m : M) : Set P := {p | p ∈ C ∧ ¬ prem p m}

theorem excludes_inter_iff_meets_viol {C S : Set P} :
    Excludes base prem q X (S ∩ C) ↔ ∀ m ∈ base, q m ∈ X → (S ∩ viol prem C m).Nonempty := by
  constructor
  · intro hex m hm hX
    by_contra hne
    apply hex m ⟨hm, fun p hp => ?_⟩ hX
    by_contra hpm
    exact hne ⟨p, hp.1, hp.2, hpm⟩
  · rintro hhit m ⟨hm, hall⟩ hX
    obtain ⟨p, hpS, hpC, hpm⟩ := hhit m hm hX
    exact hpm (hall p ⟨hpS, hpC⟩)

theorem excludes_iff_meets_viol {C S : Set P} (hS : S ⊆ C) :
    Excludes base prem q X S ↔ ∀ m ∈ base, q m ∈ X → (S ∩ viol prem C m).Nonempty := by
  rw [← excludes_inter_iff_meets_viol, Set.inter_eq_left.2 hS]

theorem isSupport_iff_minimal_transversal {C S : Set P} :
    IsSupport base prem q X C S ↔
      S ⊆ C ∧ (∀ m ∈ base, q m ∈ X → (S ∩ viol prem C m).Nonempty) ∧
        ∀ T, T ⊂ S → ¬ ∀ m ∈ base, q m ∈ X → (T ∩ viol prem C m).Nonempty := by
  constructor
  · rintro ⟨hSC, hex, hmin⟩
    refine ⟨hSC, (excludes_iff_meets_viol base prem q X hSC).1 hex, fun T hT hh => ?_⟩
    exact hmin T hT ((excludes_iff_meets_viol base prem q X (hT.1.trans hSC)).2 hh)
  · rintro ⟨hSC, hh, hmin⟩
    refine ⟨hSC, (excludes_iff_meets_viol base prem q X hSC).2 hh, fun T hT hex => ?_⟩
    exact hmin T hT ((excludes_iff_meets_viol base prem q X (hT.1.trans hSC)).1 hex)

theorem not_excludes_diff_iff {C D : Set P} :
    ¬ Excludes base prem q X (C \ D) ↔ ∃ m ∈ base, q m ∈ X ∧ viol prem C m ⊆ D := by
  rw [excludes_iff_meets_viol base prem q X Set.sdiff_subset]
  simp only [not_forall, exists_prop]
  constructor
  · rintro ⟨m, hm, hX, hne⟩
    refine ⟨m, hm, hX, fun p ⟨hpC, hpm⟩ => ?_⟩
    by_contra hpD
    exact hne ⟨p, ⟨hpC, hpD⟩, hpC, hpm⟩
  · rintro ⟨m, hm, hX, hsub⟩
    refine ⟨m, hm, hX, ?_⟩
    rintro ⟨p, ⟨-, hpD⟩, hv⟩
    exact hpD (hsub hv)

theorem empty_unique_support (C : Set P) (hno : ∀ m ∈ base, q m ∉ X) (S : Set P) :
    IsSupport base prem q X C S ↔ S = ∅ := by
  have hall : ∀ T : Set P, ∀ m ∈ base, q m ∈ X → (T ∩ viol prem C m).Nonempty :=
    fun T m hm hX => absurd hX (hno m hm)
  rw [isSupport_iff_minimal_transversal]
  constructor
  · rintro ⟨-, -, hmin⟩
    by_contra hne
    exact hmin ∅ (Set.empty_ssubset.2 (Set.nonempty_iff_ne_empty.2 hne)) (hall ∅)
  · rintro rfl
    exact ⟨Set.empty_subset _, hall ∅, fun T hT => absurd (Set.empty_subset T) hT.2⟩

end Cascade.Support.Transversals
