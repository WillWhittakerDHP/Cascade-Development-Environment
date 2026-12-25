import CascadeMemory.Matching.Assignment
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Set.Card

/-!
# Hall's condition on selections of any size

Hall's condition on finite sets of sources gives an assignment of selections of any size when each selected source has
finitely many allowed selected targets.  Without that hypothesis it need not: one source allowed every target, beside
one source for each target allowed only that target.
-/

set_option autoImplicit false

namespace Cascade.Matching

theorem assignment_iff_hall_of_finite_targets {A B : Type} {R : A → B → Prop} {U : Set A} {V : Set B}
    (hf : ∀ a ∈ U, {b ∈ V | R a b}.Finite) :
    Assignment R U V ↔ ∀ s : Finset U, (s.card : ℕ∞) ≤ {b ∈ V | ∃ a ∈ s, R a.1 b}.encard := by
  classical
  let N : U → Finset B := fun a => (hf a a.2).toFinset
  have e : ∀ s : Finset U, {b ∈ V | ∃ a ∈ s, R a.1 b} = ↑(s.biUnion N) := fun s => by ext; simp [N]
  simp only [e, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  simp only [N, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨f, hi, h⟩ => ⟨fun a => (f a).1, Subtype.val_injective.comp hi, fun a => ⟨(f a).2, h a⟩⟩,
    fun ⟨f, hi, h⟩ => ⟨fun a => ⟨f a, (h a).1⟩, fun _ _ e => hi (congrArg Subtype.val e), fun a => (h a).2⟩⟩

theorem hall_not_assignment :
    let R : Option ℕ → ℕ → Prop := fun a n => ∀ i ∈ a, i = n
    (∀ s : Finset (Option ℕ), (s.card : ℕ∞) ≤ {n | ∃ a ∈ s, R a n}.encard) ∧ ¬ Assignment R Set.univ Set.univ := by
  intro R
  refine ⟨fun s => ?_, fun h => ?_⟩
  · by_cases hs : none ∈ s
    · rw [show {n | ∃ a ∈ s, R a n} = Set.univ from Set.eq_univ_of_forall fun n => ⟨none, hs, by simp [R]⟩]
      simp
    · rw [← Set.encard_coe_eq_coe_finsetCard, ← (Option.some_injective ℕ).encard_image]
      refine Set.encard_le_encard fun a ha => ?_
      cases a with
      | none => exact absurd ha hs
      | some i => exact ⟨i, ⟨_, ha, by simp [R]⟩, rfl⟩
  · obtain ⟨f, hi, h⟩ := assignment_univ_iff.1 h
    exact absurd (hi (h (some (f none)) _ rfl)) (by simp)

end Cascade.Matching
