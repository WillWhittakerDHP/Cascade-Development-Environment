import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness
import CascadeMemory.ChoiceSystem.Simulation.Examples.DescendingChains

/-!
# One response to each input

The descending chains as a relational system in which the input chooses: at the start input `i` leads to
countdown state `i`, and each enabled input has one response.  The start survives every horizon under
controller-input, nature-response viability and lies in no post-fixed set, so with one response to each
input the kernel need not be the limit of the horizons (`deterministic_V_ne_L`).  The finite-witness
condition fails at the start, which has infinitely many inputs with singleton response sets; where finitely
many inputs serve for all, the kernel is the limit (`V_eq_L_of_finiteBasis`).

With one response to each input, the viability reading of the same system, in which the response is chosen too,
has the same predecessor (`P_rviabChoice_T`, `P_viabChoice_T`), so its horizons and kernel are the same.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation.Examples.DescendingChains

open Predecessor Viability

/-- Input `i`, where `M` enables the choice `i`, leads to `some i`. -/
def T : FormedPresents.Sys (Option ℕ) ℕ := ⟨Set.univ, fun s i t => M.en s i ∧ t = some i⟩

theorem P_rviabChoice_T : P (rviabChoice T) = P M := by
  ext D s
  refine and_congr_right fun _ => exists_congr fun i => ⟨fun ⟨⟨_, hi, _⟩, h⟩ => ⟨hi, ?_⟩,
    fun ⟨hi, h⟩ => ⟨⟨_, hi, rfl⟩, fun t ht => h ht.2⟩⟩
  exact Set.singleton_subset_iff.2 (h ⟨hi, rfl⟩)

theorem P_viabChoice_T : P (FormedPresents.viabChoice T) = P M := by
  ext D s
  refine and_congr_right fun _ => ⟨fun ⟨c, ⟨h, _⟩, hr⟩ => ?_, fun ⟨i, h, hr⟩ => ?_⟩
  · exact ⟨c.1, h.1, Set.singleton_subset_iff.2 (h.2 ▸ hr rfl)⟩
  · exact ⟨(i, some i), ⟨⟨h, rfl⟩, trivial⟩, hr⟩

theorem deterministic_V_ne_L : (∀ s i t t', T.step s i t → T.step s i t' → t = t') ∧
    L (rviabChoice T) = {none} ∧ V (rviabChoice T) = ∅ ∧ ¬ FW (rviabChoice T) none := by
  have h := fun A => congrArg (· A) P_rviabChoice_T
  have hL : L (rviabChoice T) = {none} := (L_eq_preimage (M := rviabChoice T) (N := M) id rfl h).trans L_eq
  have hV : V (rviabChoice T) = ∅ := (V_eq_preimage_of_comm (M := rviabChoice T) (N := M) id h).trans V_eq_empty
  refine ⟨fun _ _ _ _ h h' => h.2.trans h'.2.symm, hL, hV, fun h => ?_⟩
  have := V_eq_L_of_fw _ fun s hs => (hL ▸ hs : s ∈ {none}) ▸ h
  exact Set.singleton_ne_empty _ (hL.symm.trans (this.symm.trans hV))

end Cascade.ChoiceSystem.Simulation.Examples.DescendingChains
