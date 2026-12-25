import CascadeMemory.DutyAssignment.Services.Location
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic

/-!
# Location by elimination needs a complete list of components

Some component, not said which, is reported open, and those in `L` are found closed.  That locates the fault to `K` iff
`K` and `L` together are all the components (`located_by_elimination_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

theorem located_by_elimination_iff {ι : Type} (K L : Set ι) :
    LocatedTo {v : ι → Bool | (∃ i, v i = true) ∧ ∀ i ∈ L, v i = false} (fun i => {v | v i = false}) K ↔
      K ∪ L = Set.univ := by
  classical
  refine ⟨fun h => Set.eq_univ_of_forall fun i => ?_, fun h v ⟨⟨i, hi⟩, hL⟩ => ?_⟩
  · by_cases hL : i ∈ L
    · exact .inr hL
    obtain ⟨j, hj, hn⟩ := h (fun j => decide (j = i))
      ⟨⟨i, by simp⟩, fun j hj => decide_eq_false fun e => hL (e ▸ hj)⟩
    have e : j = i := by simpa using hn
    exact .inl (e ▸ hj)
  · rcases (h ▸ Set.mem_univ i : i ∈ K ∪ L) with hK | hK
    · exact ⟨i, hK, by simp [hi]⟩
    · simp [hL i hK] at hi

end Cascade.DutyAssignment.Services.Division
