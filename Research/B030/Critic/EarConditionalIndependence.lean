import Research.B030.JoinInterface

/-!
# The ear conditions are one conditional independence (B030 critic-1)

For `j ∈ R`, conditions (a) and (b) of `Research.B030.JoinInterface.ear_step` together are
equivalent to a single possibilistic conditional-independence statement: whenever `s` and `t`
lie in the same class of the join interface `ker (v i) ⊔ ker (v j)`, some case `u` carries the
`i`-reading of `s` and the joint `R`-reading of `t`. (`u` then lies in the same join class.)
This checks the card's reading of (a)+(b) as a conditional independence of `v i` and `v_R`
given the shared reading.
-/

namespace Research.B030.CriticCI

open Research.B030.JoinInterface Setoid

variable {S : Type} {ι : Type*} {L : ι → Type} {v : ∀ i, S → L i}

theorem ear_conditions_iff_condIndep {R : Set ι} {i j : ι} (hj : j ∈ R) :
    (ker (v i) ⊔ kerOn v R = ker (v i) ⊔ ker (v j) ∧ Permute (ker (v i)) (kerOn v R)) ↔
      ∀ s t, joinSetoid v i j s t → ∃ u, v i u = v i s ∧ ∀ k ∈ R, v k u = v k t := by
  constructor
  · rintro ⟨ha, hb⟩ s t hst
    have h' : (ker (v i) ⊔ kerOn v R) s t := by rw [ha]; exact hst
    obtain ⟨u, h1, h2⟩ := (sup_rel_iff_of_permute hb).mp h'
    exact ⟨u, (ker_def.mp h1).symm, kerOn_rel.mp h2⟩
  · intro H
    have hRj : kerOn v R ≤ ker (v j) := iInf₂_le j hj
    have hcomp : ∀ s t, joinSetoid v i j s t → (ker (v i) ⊔ kerOn v R) s t := by
      intro s t hst
      obtain ⟨u, h1, h2⟩ := H s t hst
      exact (ker (v i) ⊔ kerOn v R).trans'
        (Setoid.le_def.mp le_sup_left (ker_def.mpr h1.symm))
        (Setoid.le_def.mp le_sup_right (kerOn_rel.mpr h2))
    have ha : ker (v i) ⊔ kerOn v R = ker (v i) ⊔ ker (v j) :=
      le_antisymm (sup_le_sup_left hRj _) (Setoid.le_def.mpr fun {s t} h => hcomp s t h)
    refine ⟨ha, ?_⟩
    rw [permute_iff]
    intro s u
    have toJ : ∀ {x y}, (ker (v i) ⊔ kerOn v R) x y → joinSetoid v i j x y := by
      intro x y h
      have : (ker (v i) ⊔ ker (v j)) x y := by rw [← ha]; exact h
      exact this
    constructor
    · rintro ⟨t, h1, h2⟩
      have hsu : joinSetoid v i j s u := toJ ((ker (v i) ⊔ kerOn v R).trans'
        (Setoid.le_def.mp le_sup_left h1) (Setoid.le_def.mp le_sup_right h2))
      obtain ⟨w, hw1, hw2⟩ := H u s ((joinSetoid v i j).symm' hsu)
      exact ⟨w, (kerOn v R).symm' (kerOn_rel.mpr hw2), ker_def.mpr hw1⟩
    · rintro ⟨t, h1, h2⟩
      have hsu : joinSetoid v i j s u := toJ ((ker (v i) ⊔ kerOn v R).trans'
        (Setoid.le_def.mp le_sup_right h1) (Setoid.le_def.mp le_sup_left h2))
      obtain ⟨w, hw1, hw2⟩ := H s u hsu
      exact ⟨w, ker_def.mpr hw1.symm, kerOn_rel.mpr hw2⟩

end Research.B030.CriticCI
