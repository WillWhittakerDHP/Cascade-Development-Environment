import Research.B030.JoinInterface

/-!
# MVD over a declared interface versus permutability (B030 critic-1)

Let `ω` be any setoid coarser than both kernels (a declared interface that each reading
determines, e.g. the kernel of the coordinate overlap of two windows). The multivalued
dependency "`ω`-related cases can be recombined" holds iff the two kernels permute AND the
declared interface is exactly their join. So MVD over a declared overlap = permutability plus
exactness of the declaration; the two notions agree on a carrier unless the kernels permute
while `ω` is strictly coarser than the join.
-/

namespace Research.B030.CriticMVD

open Research.B030.JoinInterface Setoid

variable {S : Type}

theorem mvd_iff_permute_and_join_eq (θi θj ω : Setoid S) (hi : θi ≤ ω) (hj : θj ≤ ω) :
    (∀ s t, ω s t → ∃ u, θi s u ∧ θj u t) ↔ (Permute θi θj ∧ θi ⊔ θj = ω) := by
  constructor
  · intro H
    have hle : ω ≤ θi ⊔ θj := Setoid.le_def.mpr fun {s t} h => by
      obtain ⟨u, h1, h2⟩ := H s t h
      exact (θi ⊔ θj).trans' (Setoid.le_def.mp le_sup_left h1) (Setoid.le_def.mp le_sup_right h2)
    have heq : θi ⊔ θj = ω := le_antisymm (sup_le hi hj) hle
    refine ⟨?_, heq⟩
    rw [permute_iff]
    intro s u
    constructor
    · rintro ⟨t, h1, h2⟩
      have hsu : ω s u := ω.trans' (Setoid.le_def.mp hi h1) (Setoid.le_def.mp hj h2)
      obtain ⟨w, hw1, hw2⟩ := H u s (ω.symm' hsu)
      exact ⟨w, θj.symm' hw2, θi.symm' hw1⟩
    · rintro ⟨t, h1, h2⟩
      have hsu : ω s u := ω.trans' (Setoid.le_def.mp hj h1) (Setoid.le_def.mp hi h2)
      exact H s u hsu
  · rintro ⟨hp, heq⟩ s t h
    rw [← heq] at h
    exact (sup_rel_iff_of_permute hp).mp h

end Research.B030.CriticMVD
