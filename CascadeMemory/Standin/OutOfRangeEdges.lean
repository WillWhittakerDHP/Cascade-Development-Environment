import CascadeMemory.Standin.RefinementProgress
import Cascade.Standin.HandoffExec

/-!
# Edges with an end outside the slot universe

A stand-in over `n` slots can list an edge with an end numbered `n` or more.  No completion contains such an edge.  If
it is listed as known, there is no completion and `ask` returns `noAdmissible` on every question it supports
(`ask_outOfRange`), which is also what it returns when the declared facts contradict each other
(`ask_noAdmissible_iff`).  If it is only listed as possible, it is left out of the upper graph
(`HandoffExec.hiN_inRange`) and no outcome mentions it.
-/

set_option autoImplicit false

namespace Cascade.Standin

open Prep

variable {n : ℕ} {S T : List (Fin n)} {ℓ : ℕ}

theorem ask_noAdmissible_iff {p : Standin n} : ask p S T ℓ = .noAdmissible ↔
    p.nameable S T = true ∧ p.endpointsPresent S T = true ∧ p.ungated = true ∧ p.loOK = false := by
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃⟩ := Refine.ask_supported_iff.1 fun why => by rw [h]; nofun
    refine ⟨h₁, h₂, h₃, (family_empty_iff p).1 ?_⟩
    simpa [ΓU] using askUngated_noAdmissible h
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    simp [ask, askUngated, firstSome, yesW, noW, h₁, h₂, h₃, h₄]

theorem ask_outOfRange {p : Standin n} {e : GEdge} (he : e ∈ p.known) (h : n ≤ e.src ∨ n ≤ e.dst)
    (h₁ : p.nameable S T = true) (h₂ : p.endpointsPresent S T = true) (h₃ : p.ungated = true) :
    ask p S T ℓ = .noAdmissible :=
  ask_noAdmissible_iff.2 ⟨h₁, h₂, h₃, by
    by_contra hok
    have := HandoffExec.known_inRange p (by simpa using hok) e he
    omega⟩

end Cascade.Standin
