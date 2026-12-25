import Mathlib.Data.Finset.Card

/-!
# Which sources block a case, seen through deletions of at most `h` sources

A case satisfies the claims that remain after deleting the sources in `D` exactly when `D` contains all its blocking
sources (`blockers`, `survives_iff`).  Deletions of at most `h` sources tell two finite sets of blocking sources apart
unless they are equal or both have more than `h` members (`sameAtDepth_iff`), and all finite deletions tell different
sets apart (`sameAtEveryDepth_iff`).
-/

namespace Cascade.Withdrawal.SurvivalDepth

/-- Deleting any set of at most `h` sources removes all of `A` exactly when it removes all of `B`. -/
def SameAtDepth {α : Type*} (h : Nat) (A B : Finset α) : Prop :=
  ∀ D : Finset α, D.card ≤ h → (A ⊆ D ↔ B ⊆ D)

theorem sameAtDepth_iff {α : Type*} (h : Nat) (A B : Finset α) :
    SameAtDepth h A B ↔ A = B ∨ (h < A.card ∧ h < B.card) := by
  constructor
  · intro e
    by_cases ha : A.card ≤ h
    · have ba : B ⊆ A := (e A ha).mp (fun _ ha' => ha')
      have hb : B.card ≤ h := (Finset.card_le_card ba).trans ha
      have ab : A ⊆ B := (e B hb).mpr (fun _ hb' => hb')
      exact Or.inl (le_antisymm ab ba)
    · by_cases hb : B.card ≤ h
      · have ab : A ⊆ B := (e B hb).mpr (fun _ hb' => hb')
        exact (ha ((Finset.card_le_card ab).trans hb)).elim
      · exact Or.inr ⟨Nat.lt_of_not_ge ha, Nat.lt_of_not_ge hb⟩
  · rintro (rfl | ⟨ha, hb⟩) D hd
    · rfl
    · constructor
      · intro ad
        exact (Nat.not_lt_of_le ((Finset.card_le_card ad).trans hd) ha).elim
      · intro bd
        exact (Nat.not_lt_of_le ((Finset.card_le_card bd).trans hd) hb).elim

theorem sameAtEveryDepth_iff {α : Type*} (A B : Finset α) :
    (∀ h, SameAtDepth h A B) ↔ A = B := by
  constructor
  · intro e
    rcases (sameAtDepth_iff _ _ _).mp (e A.card) with he | ⟨ha, _⟩
    · exact he
    · exact (Nat.lt_irrefl _ ha).elim
  · rintro rfl h
    exact (sameAtDepth_iff _ _ _).mpr (Or.inl rfl)

/-- The sources of the retained claims in `R` that the case `x` violates. -/
noncomputable def blockers {S P X : Type*} (R : Finset (S × P))
    (holds : P → X → Prop) (x : X) : Finset S := by
  classical
  exact (R.filter (fun e => ¬ holds e.2 x)).image Prod.fst

theorem survives_iff {S P X : Type*} (R : Finset (S × P)) (holds : P → X → Prop)
    (x : X) (D : Finset S) :
    (∀ e ∈ R, e.1 ∉ D → holds e.2 x) ↔ blockers R holds x ⊆ D := by
  classical
  constructor
  · intro hs s h
    obtain ⟨⟨t,p⟩, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hp
    by_contra hn
    exact hf (hs (t,p) hm hn)
  · intro h e he hn
    by_contra hf
    apply hn
    apply h
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hf⟩, rfl⟩

end Cascade.Withdrawal.SurvivalDepth
