import Cascade.Support

/-!
# B1-B90: supports are the minimal transversals of the violation family

Will's hypergraph reading (2026-12-07-supports-are-minimal-hitting-sets-of-the-violation-family),
proved against adopted `Cascade.Support` 1.0.1. Research Lean, not adopted.
-/

namespace B1B90
open Cascade.Support

variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A)

/-- The premises of `C` that the situation `m` violates. -/
def viol (C : Set P) (m : M) : Set P := {p | p ∈ C ∧ ¬ prem p m}

/-- **Exclusion is transversality.** `S ∩ C` excludes `X` iff `S` meets the violation set (within
`C`) of every unwanted situation. No finiteness and no hypothesis on `S`. "`S` hits" is therefore
not a second predicate: it is the adopted `Excludes` at `S ∩ C`, and this is its transversal
form. -/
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

/-- For `S ⊆ C`: `S` excludes `X` iff it meets every violation set. No finiteness. -/
theorem excludes_iff_meets_viol {C S : Set P} (hS : S ⊆ C) :
    Excludes base prem q X S ↔ ∀ m ∈ base, q m ∈ X → (S ∩ viol prem C m).Nonempty := by
  rw [← excludes_inter_iff_meets_viol, Set.inter_eq_left.2 hS]

/-- **Supports are exactly the inclusion-minimal transversals of the violation family.** -/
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

/-- Edge case: an unwanted situation violating nothing in `C` blocks every support within `C`. -/
theorem no_support_of_empty_viol {C : Set P} {m : M} (hm : m ∈ base) (hX : q m ∈ X)
    (hv : viol prem C m = ∅) (S : Set P) : ¬ IsSupport base prem q X C S := by
  rintro ⟨hSC, hex, -⟩
  obtain ⟨p, -, hp⟩ := (excludes_iff_meets_viol base prem q X hSC).1 hex m hm hX
  rw [hv] at hp; exact hp

/-- Dual side: `C \ D` fails to exclude iff `D` contains the violation set of some unwanted
situation. -/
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

end B1B90
