import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card

/-!
# What sightings say about the number of individuals

`n ≥ 1` sightings of a population of `N` individuals, `who i` being the individual seen at the `i`-th.  A count of
sightings alone allows any number `1 ≤ k ≤ n` of individuals seen and any total `N ≥ k`; if the sightings are known to
be of distinct individuals (`k = n`), any total `N ≥ n` (`sightings_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Coverage

theorem sightings_iff {n : ℕ} (hn : 0 < n) (N k : ℕ) :
    (∃ who : Fin n → Fin N, (Set.range who).ncard = k) ↔ 1 ≤ k ∧ k ≤ n ∧ k ≤ N := by
  constructor
  · rintro ⟨who, rfl⟩
    refine ⟨(Set.ncard_pos).2 ⟨_, ⟨0, hn⟩, rfl⟩, ?_, ?_⟩
    · simpa [Set.image_univ, Set.ncard_univ] using Set.ncard_image_le (f := who) (Set.toFinite Set.univ)
    · simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (Set.range who))
  · rintro ⟨h1, hkn, hkN⟩
    refine ⟨fun i => ⟨if i.1 < k then i.1 else 0, by split <;> omega⟩, ?_⟩
    have : Set.range (fun i : Fin n => (⟨if i.1 < k then i.1 else 0, by split <;> omega⟩ : Fin N)) =
        Set.range (Fin.castLE hkN) := by
      ext j
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨⟨if i.1 < k then i.1 else 0, by split <;> omega⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i, by omega⟩, by simp [Fin.ext_iff]⟩
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ (Fin.castLE_injective hkN)]
    simp [Set.ncard_univ]

end Cascade.Observation.Coverage
