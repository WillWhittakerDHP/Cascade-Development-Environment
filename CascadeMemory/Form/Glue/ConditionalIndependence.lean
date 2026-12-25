import CascadeMemory.Form.Glue.MultivaluedDependency

/-!
# The ear conditions are one conditional independence

For `j ∈ R`, conditions (a) and (b) of `Cascade.Form.Glue.JoinInterface.ear_step` together are
equivalent to a single possibilistic conditional independence, an embedded multivalued dependency
(`ear_conditions_iff_condIndep`): whenever `s` and `t` lie in the same class of the join interface
`ker (v i) ⊔ ker (v j)`, some case `u` carries the `i`-reading of `s` and the joint `R`-reading of `t`.  The equivalence
is `MultivaluedDependency.mvd_iff_permute_and_join_eq` at `ker (v i)`, `kerOn v R` and the join interface.
-/

namespace Cascade.Form.Glue.ConditionalIndependence

open JoinInterface MultivaluedDependency Setoid

variable {S : Type} {ι : Type*} {L : ι → Type} {v : ∀ i, S → L i}

theorem ear_conditions_iff_condIndep {R : Set ι} {i j : ι} (hj : j ∈ R) :
    (ker (v i) ⊔ kerOn v R = ker (v i) ⊔ ker (v j) ∧ Permute (ker (v i)) (kerOn v R)) ↔
      ∀ s t, joinSetoid v i j s t → ∃ u, v i u = v i s ∧ ∀ k ∈ R, v k u = v k t := by
  have hR : kerOn v R ≤ joinSetoid v i j := (iInf₂_le j hj : kerOn v R ≤ ker (v j)).trans le_sup_right
  rw [and_comm]
  refine (mvd_iff_permute_and_join_eq (ker (v i)) (kerOn v R) (joinSetoid v i j) le_sup_left hR).symm.trans ?_
  exact forall₃_congr fun s t _ => exists_congr fun u => and_congr (ker_def.trans eq_comm) kerOn_rel

end Cascade.Form.Glue.ConditionalIndependence
