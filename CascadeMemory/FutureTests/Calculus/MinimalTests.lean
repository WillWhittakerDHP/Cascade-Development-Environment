import CascadeMemory.FutureTests.Calculus.Saturation

/-!
# Minimal families of tests with the same record

A test is indispensable when it has a point of which it is the smallest test: no other test of the family contains
that point and lies inside it.  Over all families of cases, every family of tests with the record of `S` contains the
indispensable tests of `S` (`indispensable_subset`).  Such a family is minimal exactly when it consists of them and they
cover `S`, and then it is the least (`minimal_iff`).  The rays `x < q` over the rationals have no
indispensable member, and no family with their record is minimal (`rays_not_minimal`).

On a restricted class of families minimal families of tests need not be unique: for the one-member families of a
two-point set either point alone serves as the only test (`singletons_two_minimal`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

variable {X : Type*}

/-- The tests of `S` with a point that no other test of `S` inside them contains. -/
def indispensable (S : Set (Set X)) : Set (Set X) := {B ∈ S | ∃ x ∈ B, ∀ T ∈ S, x ∈ T → T ⊆ B → T = B}

/-- The two families of tests make the same distinctions among all families of cases. -/
def SameRecord (S S' : Set (Set X)) : Prop := ∀ D E, Same S D E ↔ Same S' D E

theorem sameRecord_iff (S S' : Set (Set X)) :
    SameRecord S S' ↔ (∀ T ∈ S', Covered S T) ∧ ∀ T ∈ S, Covered S' T := by
  simp only [SameRecord, iff_def, forall_and, same_imp_iff]

theorem indispensable_subset {S S' : Set (Set X)} (h : SameRecord S' S) : indispensable S ⊆ S' := by
  rintro B ⟨hB, x, hx, hmin⟩
  obtain ⟨h₁, h₂⟩ := (sameRecord_iff S' S).1 h
  obtain ⟨T, hT, hxT, hTB⟩ := h₁ B hB x hx
  obtain ⟨V, hV, hxV, hVT⟩ := h₂ T hT x hxT
  rwa [← hTB.antisymm (hmin V hV hxV (hVT.trans hTB) ▸ hVT)]

theorem minimal_iff (S S₀ : Set (Set X)) :
    Minimal (SameRecord · S) S₀ ↔ S₀ = indispensable S ∧ ∀ T ∈ S, Covered (indispensable S) T := by
  constructor
  · rintro ⟨h, hmin⟩
    obtain ⟨h₁, h₂⟩ := (sameRecord_iff S₀ S).1 h
    have hs : S₀ ⊆ indispensable S := by
      intro B hB
      have hx : ∃ x ∈ B, ∀ T ∈ S₀, x ∈ T → T ⊆ B → T = B := by
        by_contra hn
        push Not at hn
        -- otherwise the rest of `S₀` already covers `B`
        have hc : ∀ T ∈ S₀, Covered (S₀ \ {B}) T := fun T hT x hxT => by
          by_cases hTB : T = B
          · subst hTB
            obtain ⟨V, hV, hxV, hVT, hne⟩ := hn x hxT
            exact ⟨V, ⟨hV, hne⟩, hxV, hVT⟩
          · exact ⟨T, ⟨hT, hTB⟩, hxT, subset_rfl⟩
        have hr : SameRecord (S₀ \ {B}) S := fun D E =>
          ⟨fun hs => (h D E).1 ((same_imp_iff _ _).2 hc D E hs), fun hs T hT => (h D E).2 hs T hT.1⟩
        exact (hmin hr Set.diff_subset hB).2 rfl
      obtain ⟨x, hx, hm⟩ := hx
      have hm' : ∀ T ∈ S, x ∈ T → T ⊆ B → T = B := fun T hT hxT hTB => by
        obtain ⟨V, hV, hxV, hVT⟩ := h₁ T hT x hxT
        exact hTB.antisymm (hm V hV hxV (hVT.trans hTB) ▸ hVT)
      obtain ⟨T, hT, hxT, hTB⟩ := h₂ B hB x hx
      exact ⟨hm' T hT hxT hTB ▸ hT, x, hx, hm'⟩
    obtain rfl := hs.antisymm (indispensable_subset h)
    exact ⟨rfl, h₁⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(sameRecord_iff _ _).2 ⟨h, fun T hT x hx => ⟨T, hT.1, hx, subset_rfl⟩⟩,
      fun _ h' _ => indispensable_subset h'⟩

theorem rays_not_minimal (S₀ : Set (Set ℚ)) : ¬ Minimal (SameRecord · (Set.range Set.Iio)) S₀ := by
  rw [minimal_iff]
  rintro ⟨-, h⟩
  obtain ⟨_, ⟨⟨q, rfl⟩, x, hx, hm⟩, -⟩ := h _ ⟨1, rfl⟩ 0 (by simp)
  obtain ⟨r, hxr, hrq⟩ := exists_between (Set.mem_Iio.1 hx)
  exact hrq.ne (Set.Iio_injective (hm _ ⟨r, rfl⟩ hxr (Set.Iio_subset_Iio hrq.le)))

theorem singletons_two_minimal :
    (∀ x y : Bool, Same {{false}} {x} {y} ↔ Same {{true}} {x} {y}) ∧
      ¬ ∀ x y : Bool, Same ∅ {x} {y} ↔ Same {{true}} {x} {y} := by
  simp only [same_singleton]
  exact ⟨by simp, by simp⟩

end Cascade.FutureTests.Calculus
