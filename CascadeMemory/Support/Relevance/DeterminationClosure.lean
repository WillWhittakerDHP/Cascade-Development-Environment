import CascadeMemory.Language.ConsequenceSystems.Exchange
import CascadeMemory.Support.Relevance.QuestionRelevance

/-!
# The laws of determination among coordinates

Fix a set `D` of readings.  The coordinates that the coordinates in `J` determine on `D` (`determined D J`) are the
closure of `J` in a consequence system (`determined_isConsequence`), and every consequence system on any set of
coordinates arises in this way from some `D` (`exists_determined_eq`).  So determination by coordinates satisfies the
laws of a closure operator and no others; this is Armstrong's completeness theorem for functional dependence, without
finiteness.
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

open Language.ConsequenceSystems (IsConsequence)

/-- The coordinates whose values the coordinates in `J` determine on `D`. -/
def determined {ι : Type} {β : ι → Type} (D : Set (∀ i, β i)) (J : Set ι) : Set ι :=
  {i | Determines D (fun x => x i) J}

theorem determined_isConsequence {ι : Type} {β : ι → Type} (D : Set (∀ i, β i)) : IsConsequence (determined D) where
  ext _ i hi _ _ _ _ h := h i hi
  mono h _ hi x hx y hy k := hi x hx y hy fun j hj => k j (h hj)
  idem _ := Set.Subset.antisymm (fun _ hi x hx y hy k => hi x hx y hy fun _ hj => hj x hx y hy k)
    (fun i hi _ _ _ _ h => h i hi)

theorem exists_determined_eq {ι : Type} {c : Set ι → Set ι} (hc : IsConsequence c) :
    ∃ D : Set (ι → Option (Set ι)), determined D = c := by
  classical
  -- one base point, and for every closed set `C` a point that agrees with it exactly on `C`
  let x : Set ι → ι → Option (Set ι) := fun C i => if i ∈ C then none else some C
  refine ⟨{y | y = (fun _ => none) ∨ ∃ C, c C = C ∧ y = x C}, ?_⟩
  ext J i
  constructor
  · intro h
    have := h _ (.inl rfl) (x (c J)) (.inr ⟨_, hc.idem J, rfl⟩) fun j hj => by simp [x, hc.ext J hj]
    by_contra hn
    simp [x, hn] at this
  · have key : ∀ C, c C = C → J ⊆ C → i ∈ c J → i ∈ C := fun C e h hi => e ▸ hc.mono h hi
    rintro hi _ (rfl | ⟨C, hC, rfl⟩) _ (rfl | ⟨C', hC', rfl⟩) h
    · rfl
    · have : i ∈ C' := key C' hC' (fun j hj => by by_contra hn; simpa [x, hn] using h j hj) hi
      simp [x, this]
    · have : i ∈ C := key C hC (fun j hj => by by_contra hn; simpa [x, hn] using h j hj) hi
      simp [x, this]
    · by_cases e : C = C'
      · subst e
        rfl
      have m : J ⊆ C ∧ J ⊆ C' := by
        constructor <;> intro j hj <;> by_contra hn <;> have t := h j hj <;> simp only [x] at t <;>
          split_ifs at t <;> simp_all
      simp [x, key C hC m.1 hi, key C' hC' m.2 hi]

end Cascade.Support.Relevance
