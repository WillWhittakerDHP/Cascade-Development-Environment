import CascadeMemory.ChoiceSystem.Predecessor.Limits

/-!
# Commutation with descending sequences

If at every state of `L` the predecessor commutes with the intersection of every antitone sequence of
sets, then `V = L` (`V_eq_L_of_chain`).  On `ℕ`, with every state a self-loop and `0` also stepping
everywhere, `V = L` although this condition and the finite-witness condition both fail at `0`
(`chain_not_necessary`, `not_fw`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

theorem V_eq_L_of_chain {S C : Type} (M : ChoiceSys S C)
    (h : ∀ s ∈ L M, ∀ D : ℕ → Set S, Antitone D → (∀ n, s ∈ P M (D n)) → s ∈ P M (⋂ n, D n)) :
    V M = L M :=
  (V_eq_L_iff M).2 fun s hs =>
    h s hs (iter M) (iter_antitone M) fun n => Set.mem_iInter.1 hs (n + 1)

namespace Examples.SelfLoops

open Viability.FormedPresents (Sys viabChoice subset_P_viabChoice_iff)

/-- Every number steps to itself, and `0` to every number. -/
def T : Sys ℕ Unit := ⟨Set.univ, fun n _ m => m = n ∨ n = 0⟩

theorem V_eq_univ : V (viabChoice T) = Set.univ :=
  Set.univ_subset_iff.1 ((P _).le_gfp ((subset_P_viabChoice_iff T).2
    ⟨subset_rfl, fun s _ => ⟨(), s, .inl rfl, trivial⟩⟩))

theorem not_fw : ¬ FW (viabChoice T) 0 := fun h =>
  Set.infinite_univ (((Viability.fw_viabChoice_iff T 0).1 h).subset
    fun _ _ => ⟨trivial, (), .inr rfl⟩)

theorem chain_not_necessary : V (viabChoice T) = L (viabChoice T) ∧ 0 ∈ L (viabChoice T) ∧
    ¬ ∀ D : ℕ → Set ℕ, Antitone D → (∀ n, 0 ∈ P (viabChoice T) (D n)) →
      0 ∈ P (viabChoice T) (⋂ n, D n) := by
  have hL : L (viabChoice T) = Set.univ := Set.univ_subset_iff.1 (V_eq_univ ▸ V_sub_L _)
  exact ⟨V_eq_univ.trans hL.symm, hL ▸ trivial,
    fun h => not_fw ((fw_iff_chain _ (Set.mem_univ 0)).2 h)⟩

end Examples.SelfLoops

end Cascade.ChoiceSystem.Predecessor
