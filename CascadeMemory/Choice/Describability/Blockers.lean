import CascadeMemory.Choice.Describability.Basic
import CascadeMemory.Family.UpperSets.Boundary

/-!
# Describability read off the minimal blockers

For finitely many tests, an upper family of menus is described by parts taken from `C` exactly when each of its minimal
blockers is the set of tests that break some part in `C` (`describableIn_iff_blockers`).  With all parts of `Γ` this is
describability over `Γ`, and with the unresolved parts it is describability by obstructions.
-/

set_option autoImplicit false

namespace Cascade.Choice.Describability

open Transversal Family.UpperSets.Boundary

variable {ι X O : Type} {t : ι → X → O} {F : Set (Set ι)}

theorem describableIn_iff_blockers [Finite ι] {C : Set (Set X)}
    (hF : IsUpperSet F) :
    DescribableIn C t F ↔ minimals (blocker F) ⊆ (fun S => {i | Breaks t i S}) '' C := by
  rw [describableIn_iff hF]
  constructor
  · intro h T hT
    have hT' : (Tᶜ)ᶜ ∈ minimals (blocker F) := by rwa [compl_compl]
    obtain ⟨S, hS, e⟩ := h _ ((maximal_compl_iff_minimal_blocker hF _).2 hT')
    exact ⟨S, hS, by ext i; simpa using e i⟩
  · intro h M hM
    obtain ⟨S, hS, e⟩ := h ((maximal_compl_iff_minimal_blocker hF M).1 hM)
    exact ⟨S, hS, fun i => by simpa using Set.ext_iff.1 e i⟩

end Cascade.Choice.Describability
