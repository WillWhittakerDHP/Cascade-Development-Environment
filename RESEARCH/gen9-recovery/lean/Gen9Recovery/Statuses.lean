import Cascade.Answer.Field
import Cascade.Observation

/-!
# Gen9Recovery.Statuses — the Gen 9 four statuses are Version N's answer field of a yes/no question

Gen 9 (and the pinned Cascade 3.0.0 it inherited) stated every result about a family `F : σ → Prop` and a
question `φ : σ → Prop` through four statuses: *inconsistent*, *entailed*, *excluded*, *mixed answers*.
Version N states results through the answer field `Cascade.Answer.Field Γ q` of a question with an arbitrary
answer type.  This module is the dictionary, proved, so that a Gen 9 statement can be read as a statement
about fields and inherit N's laws (`Field.mono`, `Field.union`, `Field.comp`, `Field.congr`):

| Gen 9 status of `φ` on `F` | Version N |
|---|---|
| `Inconsistent F` | `Field Γ φ = ∅`, i.e. `Γ = ∅` (`inconsistent_iff`) |
| `Entailed F φ` | `Field.Determined Γ φ True` (`entailed_iff`) |
| `Excluded F φ` | `Field.Determined Γ φ False` (`excluded_iff`) |
| `MixedAnswers F φ` | `Field.Underdetermined Γ φ` (`mixed_iff`) |

`statuses_eq_of_field_eq` — two family–question pairs with the same field have the same four statuses; and
`determinesOn_iff_resolves` — Gen 9's `DeterminesOn` (equal record values force equal answers on the family)
is N's `Cascade.Observation.Resolves`.  The Gen 9 definitions are restated here on sets; they are the
definitions of `Cascade.lean` 3.0.0 lines 3442–3471 with `F s` written `s ∈ Γ`.
-/

namespace Gen9Recovery.Statuses
open Cascade.Answer

variable {M : Type} {Γ : Set M} {φ : M → Prop}

def Inconsistent (Γ : Set M) : Prop := ¬ ∃ m, m ∈ Γ
def Entailed (Γ : Set M) (φ : M → Prop) : Prop := (∃ m, m ∈ Γ) ∧ ∀ m, m ∈ Γ → φ m
def Excluded (Γ : Set M) (φ : M → Prop) : Prop := (∃ m, m ∈ Γ) ∧ ∀ m, m ∈ Γ → ¬ φ m
def Mixed (Γ : Set M) (φ : M → Prop) : Prop := (∃ m, m ∈ Γ ∧ φ m) ∧ (∃ m, m ∈ Γ ∧ ¬ φ m)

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

/-- Exactly the trichotomy of the field, with the determined case split by its answer. -/
theorem exhaustive (Γ : Set M) (φ : M → Prop) :
    Inconsistent Γ ∨ Entailed Γ φ ∨ Excluded Γ φ ∨ Mixed Γ φ := by
  rcases Field.trichotomy Γ φ with h | ⟨a, h⟩ | h
  · exact Or.inl ((inconsistent_iff (φ := φ)).2 (Field.eq_empty_iff.2 h))
  · by_cases ha : a
    · exact Or.inr (Or.inl (entailed_iff.2 (eq_true ha ▸ h)))
    · exact Or.inr (Or.inr (Or.inl (excluded_iff.2 (eq_false ha ▸ h))))
  · exact Or.inr (Or.inr (Or.inr (mixed_iff.2 h)))

/-- **The statuses are functions of the field**: equal fields, equal statuses — across different situation
types. -/
theorem statuses_eq_of_field_eq {M' : Type} {Γ' : Set M'} {ψ : M' → Prop} (h : Field Γ φ = Field Γ' ψ) :
    (Inconsistent Γ ↔ Inconsistent Γ') ∧ (Entailed Γ φ ↔ Entailed Γ' ψ) ∧
      (Excluded Γ φ ↔ Excluded Γ' ψ) ∧ (Mixed Γ φ ↔ Mixed Γ' ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inconsistent_iff (φ := φ), inconsistent_iff (φ := ψ), h]
  · rw [entailed_iff, entailed_iff, Field.determined_iff, Field.determined_iff, h]
  · rw [excluded_iff, excluded_iff, Field.determined_iff, Field.determined_iff, h]
  · rw [mixed_iff, mixed_iff, Field.underdetermined_iff, Field.underdetermined_iff, h]

/-- Gen 9's `DeterminesOn F obs φ` is `Cascade.Observation.Resolves`. -/
theorem determinesOn_iff_resolves {O A : Type} (obs : M → O) (q : M → A) :
    (∀ s t, s ∈ Γ → t ∈ Γ → obs s = obs t → q s = q t) ↔ Cascade.Observation.Resolves Γ obs q :=
  ⟨fun h m hm m' hm' he => h m m' hm hm' he, fun h s t hs ht he => h s hs t ht he⟩

end Gen9Recovery.Statuses
