import CascadeMemory.ChoiceSystem.Predecessor.Basic
import Mathlib.Order.Directed
import Mathlib.Data.Set.Finite.Lattice

/-!
# Commutation with directed unions

At an admitted state the predecessor commutes with every nonempty directed union exactly when each
enabled choice can be replaced by an enabled one with finitely many responses, all among its own.
With a single choice, this says that its response set is finite.  The dual, for codirected
intersections, is `fw_iff_codirected`.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

variable {S C : Type} (M : ChoiceSys S C)

theorem mem_P_sUnion_iff_finite_response {s : S} (hs : s ∈ M.adm) :
    (∀ 𝒟 : Set (Set S), 𝒟.Nonempty → DirectedOn (· ⊆ ·) 𝒟 →
      (s ∈ P M (⋃₀ 𝒟) ↔ ∃ D ∈ 𝒟, s ∈ P M D)) ↔
    ∀ c, M.en s c → ∃ c', M.en s c' ∧ (M.resp s c').Finite ∧ M.resp s c' ⊆ M.resp s c := by
  classical
  constructor
  · intro h c hc
    obtain ⟨_, ⟨F, hF, rfl⟩, -, c', hc', hr⟩ :=
      (h {D | ∃ F : Finset S, ↑F ⊆ M.resp s c ∧ D = ↑F} ⟨_, ∅, by simp, rfl⟩
        (by
          rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
          exact ⟨_, ⟨F ∪ G, by simp [hF, hG], rfl⟩, by simp, by simp⟩)).1
        ⟨hs, c, hc, fun t ht => ⟨_, ⟨{t}, by simpa, rfl⟩, by simp⟩⟩
    exact ⟨c', hc', F.finite_toSet.subset hr, hr.trans hF⟩
  · intro h 𝒟 hne hd
    refine ⟨fun ⟨_, c, hc, hr⟩ => ?_, fun ⟨D, hD, h⟩ => (P M).mono (Set.subset_sUnion_of_mem hD) h⟩
    obtain ⟨c', hc', hf, hr'⟩ := h c hc
    obtain ⟨D, hD, hsub⟩ := hd.exists_mem_subset_of_finite_of_subset_sUnion hne hf (hr'.trans hr)
    exact ⟨D, hD, hs, c', hc', hsub⟩

end Cascade.ChoiceSystem.Predecessor
