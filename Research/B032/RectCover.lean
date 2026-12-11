import Research.B032.TestCalculus

/-!
# Exactly which rectangles the separate local reports decide

A nonempty rectangle A ×ˢ B is covered by the local cylinders iff it is a cylinder over
a covered side: B = univ and A covered by S₁, or A = univ and B covered by S₂.
-/

namespace FutureTests

variable {X₁ X₂ : Type*}

theorem cyl_covered_right (S₁ : Set (Set X₁)) (S₂ : Set (Set X₂)) (B : Set X₂)
    (hB : Covered S₂ B) : Covered (Cyl S₁ S₂) (Set.univ ×ˢ B) := by
  rintro ⟨a, b⟩ ⟨-, hb⟩
  obtain ⟨T, hT, hbT, sub⟩ := hB b hb
  exact ⟨Set.univ ×ˢ T, Or.inr ⟨T, hT, rfl⟩, ⟨trivial, hbT⟩,
    fun p hp => ⟨trivial, sub hp.2⟩⟩

theorem rect_covered_iff (S₁ : Set (Set X₁)) (S₂ : Set (Set X₂)) (A : Set X₁) (B : Set X₂)
    (hne : (A ×ˢ B).Nonempty) :
    Covered (Cyl S₁ S₂) (A ×ˢ B) ↔
      (B = Set.univ ∧ Covered S₁ A) ∨ (A = Set.univ ∧ Covered S₂ B) := by
  constructor
  · intro hc
    by_cases hA : A = Set.univ
    · by_cases hB : B = Set.univ
      · subst hA
        subst hB
        by_cases h1 : Covered S₁ (Set.univ : Set X₁)
        · exact Or.inl ⟨rfl, h1⟩
        · right
          refine ⟨rfl, ?_⟩
          have hex : ∃ a : X₁, ∀ T ∈ S₁, a ∉ T := by
            by_contra hn
            push_neg at hn
            apply h1
            intro a _
            obtain ⟨T, hT, haT⟩ := hn a
            exact ⟨T, hT, haT, Set.subset_univ _⟩
          obtain ⟨a, ha⟩ := hex
          intro b _
          obtain ⟨T, hT, hxT, _⟩ := hc (a, b) ⟨trivial, trivial⟩
          rcases hT with ⟨A₀, hA₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩
          · exact absurd hxT.1 (ha A₀ hA₀)
          · exact ⟨B₀, hB₀, hxT.2, Set.subset_univ _⟩
      · right
        refine ⟨hA, ?_⟩
        subst hA
        obtain ⟨b', hb'⟩ := (Set.ne_univ_iff_exists_notMem B).mp hB
        obtain ⟨⟨a, _⟩, -, -⟩ := hne
        intro b hb
        obtain ⟨T, hT, hxT, sub⟩ := hc (a, b) ⟨trivial, hb⟩
        rcases hT with ⟨A₀, hA₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩
        · exact absurd
            (sub (show (a, b') ∈ A₀ ×ˢ (Set.univ : Set X₂) from ⟨hxT.1, trivial⟩)).2 hb'
        · exact ⟨B₀, hB₀, hxT.2, fun y hy =>
            (sub (show (a, y) ∈ (Set.univ : Set X₁) ×ˢ B₀ from ⟨trivial, hy⟩)).2⟩
    · by_cases hB : B = Set.univ
      · left
        refine ⟨hB, ?_⟩
        subst hB
        obtain ⟨a', ha'⟩ := (Set.ne_univ_iff_exists_notMem A).mp hA
        obtain ⟨⟨_, b⟩, -, -⟩ := hne
        intro a ha
        obtain ⟨T, hT, hxT, sub⟩ := hc (a, b) ⟨ha, trivial⟩
        rcases hT with ⟨A₀, hA₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩
        · exact ⟨A₀, hA₀, hxT.1, fun y hy =>
            (sub (show (y, b) ∈ A₀ ×ˢ (Set.univ : Set X₂) from ⟨hy, trivial⟩)).1⟩
        · exact absurd
            (sub (show (a', b) ∈ (Set.univ : Set X₁) ×ˢ B₀ from ⟨trivial, hxT.2⟩)).1 ha'
      · exact absurd hc (rect_not_covered S₁ S₂ A B hne hA hB)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact cyl_covered_left S₁ S₂ A h
    · exact cyl_covered_right S₁ S₂ B h

end FutureTests
