import Mathlib.Data.Finset.Card

namespace CascadeRecovery.A02

/-- For a fixed base case, the finite set of sources whose claims it violates.
The case survives deleting a set D of sources precisely when D contains this set. -/
def SameAtDepth {α : Type*} (h : Nat) (A B : Finset α) : Prop :=
  ∀ D : Finset α, D.card ≤ h → (A ⊆ D ↔ B ⊆ D)

/-- A bounded deletion experiment identifies each obstruction of size at most h
and identifies all obstructions larger than h with each other. -/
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

/-- Sources of explicitly retained claims violated by the case x. -/
noncomputable def blockers {S P X : Type*} (R : Finset (S × P))
    (holds : P → X → Prop) (x : X) : Finset S := by
  classical
  exact (R.filter (fun e => ¬ holds e.2 x)).image Prod.fst

/-- The case satisfies all surviving claims exactly when each blocking source
has been deleted. A fixed base family can be imposed on both sides. -/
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

end CascadeRecovery.A02
