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

/-- `S` meets the violation set of every unwanted situation. -/
def Hits (C S : Set P) : Prop :=
  ∀ m ∈ base, q m ∈ X → (S ∩ viol prem C m).Nonempty

/-- For `S ⊆ C`: `S` excludes `X` iff it meets every violation set. No finiteness. -/
theorem excludes_iff_hits {C S : Set P} (hS : S ⊆ C) :
    Excludes base prem q X S ↔ Hits base prem q X C S := by
  constructor
  · intro hex m hm hX
    by_contra hne
    apply hex m ⟨hm, fun p hp => ?_⟩ hX
    by_contra hpm
    exact hne ⟨p, hp, hS hp, hpm⟩
  · rintro hhit m ⟨hm, hall⟩ hX
    obtain ⟨p, hpS, -, hpm⟩ := hhit m hm hX
    exact hpm (hall p hpS)

/-- **Supports are exactly the inclusion-minimal transversals of the violation family.** -/
theorem isSupport_iff_minimal_hits {C S : Set P} :
    IsSupport base prem q X C S ↔
      S ⊆ C ∧ Hits base prem q X C S ∧ ∀ T, T ⊂ S → ¬ Hits base prem q X C T := by
  constructor
  · rintro ⟨hSC, hex, hmin⟩
    refine ⟨hSC, (excludes_iff_hits base prem q X hSC).1 hex, fun T hT hh => ?_⟩
    exact hmin T hT ((excludes_iff_hits base prem q X (hT.1.trans hSC)).2 hh)
  · rintro ⟨hSC, hh, hmin⟩
    refine ⟨hSC, (excludes_iff_hits base prem q X hSC).2 hh, fun T hT hex => ?_⟩
    exact hmin T hT ((excludes_iff_hits base prem q X (hT.1.trans hSC)).1 hex)

/-- Edge case: an unwanted situation violating nothing in `C` blocks every support within `C`. -/
theorem no_support_of_empty_viol {C : Set P} {m : M} (hm : m ∈ base) (hX : q m ∈ X)
    (hv : viol prem C m = ∅) (S : Set P) : ¬ IsSupport base prem q X C S := by
  rintro ⟨hSC, hex, -⟩
  obtain ⟨p, -, hp⟩ := (excludes_iff_hits base prem q X hSC).1 hex m hm hX
  rw [hv] at hp; exact hp

/-- Dual side: `C \ D` fails to exclude iff `D` contains the violation set of some unwanted
situation. -/
theorem not_excludes_diff_iff {C D : Set P} :
    ¬ Excludes base prem q X (C \ D) ↔ ∃ m ∈ base, q m ∈ X ∧ viol prem C m ⊆ D := by
  rw [excludes_iff_hits base prem q X Set.sdiff_subset]
  simp only [Hits, not_forall, exists_prop]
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
