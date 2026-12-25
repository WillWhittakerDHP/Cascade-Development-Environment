import CascadeMemory.Form.Glue.Windows.ExactRealization

/-!
# Local sets on growing windows that do not restrict onto each other

On a sequence of growing finite windows, nonempty local sets whose restrictions are not onto can have a whole although
some local reading extends to none.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.GrowingWindows

open JoinDependency ExactRealization

theorem whole_without_exact_realization :
    ∃ e : ∀ n : ℕ, Set (∀ _ : Set.Iic n, Bool), (∃ g : ℕ → Bool, ∀ n, res (V := fun _ => Bool) (Set.Iic n) g ∈ e n) ∧
      (∃ z ∈ e 0, ¬ ∃ g : ℕ → Bool, (∀ n, res (V := fun _ => Bool) (Set.Iic n) g ∈ e n) ∧
        res (V := fun _ => Bool) (Set.Iic 0) g = z) ∧
      ¬ PairwiseCompatible (V := fun _ => Bool) Set.Iic e := by
  -- both values are allowed at the first stage and only one at every later one
  let e : ∀ n : ℕ, Set (∀ _ : Set.Iic n, Bool) := fun n => {z | n = 0 ∨ z ⟨0, n.zero_le⟩ = false}
  have h : ¬ ∃ g : ℕ → Bool, (∀ n, res (V := fun _ => Bool) (Set.Iic n) g ∈ e n) ∧
      res (V := fun _ => Bool) (Set.Iic 0) g = fun _ => true := fun ⟨g, hg, hz⟩ =>
    Bool.false_ne_true (((hg 1).resolve_left one_ne_zero).symm.trans (congrFun hz ⟨0, Set.mem_Iic.2 le_rfl⟩))
  refine ⟨e, ⟨fun _ => false, fun _ => Or.inr rfl⟩, ⟨fun _ => true, Or.inl rfl, h⟩, fun hc => h ?_⟩
  exact Cofinality.extend (V := fun _ => Bool) (directed_of_isDirected_le fun _ _ => Set.Iic_subset_Iic.2)
    (fun p => ⟨p, Set.mem_Iic.2 le_rfl⟩) ⟨id, fun n => ⟨n, subset_rfl⟩⟩ hc 0 (Or.inl rfl)

end Cascade.Form.Glue.Windows.GrowingWindows
