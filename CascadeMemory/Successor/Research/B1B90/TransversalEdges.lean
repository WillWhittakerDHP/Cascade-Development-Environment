import Research.B1B90.Transversal

/-! Will's two edge sentences, as corollaries of `excludes_iff_meets_viol`. -/

namespace B1B90
open Cascade.Support

variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A)

/-- An unwanted situation violating nothing in `C` means `C` does not exclude. -/
theorem not_excludes_of_empty_viol {C : Set P} {m : M} (hm : m ∈ base) (hX : q m ∈ X)
    (hv : viol prem C m = ∅) : ¬ Excludes base prem q X C := by
  intro hex
  obtain ⟨p, -, hp⟩ := (excludes_iff_meets_viol base prem q X subset_rfl).1 hex m hm hX
  rw [hv] at hp; exact hp

/-- With no unwanted situation, `∅` is the unique support within any `C`. -/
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

end B1B90
