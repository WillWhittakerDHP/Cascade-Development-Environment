import Cascade.Answer.Field
import Cascade.Observation

/-!
# The four statuses of a yes/no question

A family `Γ` and a yes/no question `φ` are *inconsistent*, *entailed*, *excluded* or *mixed* (`exhaustive`).  The four
statuses are read off the answer field `Cascade.Answer.Field Γ φ`, so what holds of fields (`Field.mono`,
`Field.union`, `Field.comp`, `Field.congr`) holds of them:

| status | field |
|---|---|
| `Inconsistent Γ` | `Field Γ φ = ∅`, i.e. `Γ = ∅` (`inconsistent_iff`) |
| `Entailed Γ φ` | `Field.Determined Γ φ True` (`entailed_iff`) |
| `Excluded Γ φ` | `Field.Determined Γ φ False` (`excluded_iff`) |
| `Mixed Γ φ` | `Field.Underdetermined Γ φ` (`mixed_iff`) |

A nonempty part of a family that excludes `φ` excludes it (`Excluded.anti`).  Two family–question pairs with the same
field, possibly over different types of situations, have the same four statuses (`statuses_eq_of_field_eq`).
-/

namespace Cascade.Answer.Polar.Statuses
open Cascade.Answer

section Statuses

variable {M : Type*}

def Inconsistent (Γ : Set M) : Prop := ¬ ∃ m, m ∈ Γ
def Entailed (Γ : Set M) (φ : M → Prop) : Prop := Γ.Nonempty ∧ ∀ m, m ∈ Γ → φ m
def Excluded (Γ : Set M) (φ : M → Prop) : Prop := Γ.Nonempty ∧ ∀ m, m ∈ Γ → ¬ φ m
def Mixed (Γ : Set M) (φ : M → Prop) : Prop := (∃ m, m ∈ Γ ∧ φ m) ∧ (∃ m, m ∈ Γ ∧ ¬ φ m)

theorem Excluded.anti {Γ Δ : Set M} {φ : M → Prop} (h : Excluded Γ φ) (hs : Δ ⊆ Γ) (hne : Δ.Nonempty) :
    Excluded Δ φ :=
  ⟨hne, fun m hm => h.2 m (hs hm)⟩

end Statuses

variable {M : Type} {Γ : Set M} {φ : M → Prop}

theorem inconsistent_iff : Inconsistent Γ ↔ Field Γ φ = ∅ := by
  rw [Field.eq_empty_iff, Set.eq_empty_iff_forall_notMem]
  exact not_exists

theorem entailed_iff : Entailed Γ φ ↔ Field.Determined Γ φ True :=
  and_congr Iff.rfl (forall₂_congr fun _ _ => ⟨fun h => eq_true h, fun h => of_eq_true h⟩)

theorem excluded_iff : Excluded Γ φ ↔ Field.Determined Γ φ False :=
  and_congr Iff.rfl (forall₂_congr fun _ _ => ⟨fun h => eq_false h, fun h => of_eq_false h⟩)

theorem mixed_iff : Mixed Γ φ ↔ Field.Underdetermined Γ φ := by
  constructor
  · rintro ⟨⟨m, hm, h⟩, ⟨m', hm', h'⟩⟩
    exact ⟨m, hm, m', hm', fun he => h' (he ▸ h)⟩
  · rintro ⟨m, hm, m', hm', hne⟩
    by_cases h : φ m
    · refine ⟨⟨m, hm, h⟩, m', hm', fun h' => hne ?_⟩
      exact propext ⟨fun _ => h', fun _ => h⟩
    · by_cases h' : φ m'
      · exact ⟨⟨m', hm', h'⟩, m, hm, h⟩
      · exact absurd (propext ⟨fun x => absurd x h, fun x => absurd x h'⟩) hne

theorem exhaustive (Γ : Set M) (φ : M → Prop) :
    Inconsistent Γ ∨ Entailed Γ φ ∨ Excluded Γ φ ∨ Mixed Γ φ := by
  rcases Field.trichotomy Γ φ with h | ⟨a, h⟩ | h
  · exact Or.inl ((inconsistent_iff (φ := φ)).2 (Field.eq_empty_iff.2 h))
  · by_cases ha : a
    · exact Or.inr (Or.inl (entailed_iff.2 (eq_true ha ▸ h)))
    · exact Or.inr (Or.inr (Or.inl (excluded_iff.2 (eq_false ha ▸ h))))
  · exact Or.inr (Or.inr (Or.inr (mixed_iff.2 h)))

theorem statuses_eq_of_field_eq {M' : Type} {Γ' : Set M'} {ψ : M' → Prop} (h : Field Γ φ = Field Γ' ψ) :
    (Inconsistent Γ ↔ Inconsistent Γ') ∧ (Entailed Γ φ ↔ Entailed Γ' ψ) ∧
      (Excluded Γ φ ↔ Excluded Γ' ψ) ∧ (Mixed Γ φ ↔ Mixed Γ' ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inconsistent_iff (φ := φ), inconsistent_iff (φ := ψ), h]
  · rw [entailed_iff, entailed_iff, Field.determined_iff, Field.determined_iff, h]
  · rw [excluded_iff, excluded_iff, Field.determined_iff, Field.determined_iff, h]
  · rw [mixed_iff, mixed_iff, Field.underdetermined_iff, Field.underdetermined_iff, h]

end Cascade.Answer.Polar.Statuses
