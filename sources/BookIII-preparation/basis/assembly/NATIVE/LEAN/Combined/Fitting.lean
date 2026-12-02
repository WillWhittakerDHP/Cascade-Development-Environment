import Combined.Admission

/-!
# Combined.Fitting — present state does not determine future answers

A world `Cascade.World` records present referents, existence and attribute values; gates read
present attribute values (`Gate.Holds`).  A **future** question needs supplied transition
semantics.  `future_needs_transitions`: two transition maps applied to the **same** present
world `W` give different answers to the same future question, and the gate `gOn` holds after one
transition and fails after the other; a present-state question is a function of `W` alone and
cannot tell the two apart.  So the present-condition fit does not extend to future behaviour
without an explicit transition/horizon contract.  The transition type here is a placeholder for
that contract, not a proposal for it.
-/

namespace Combined
open Cascade Prep

/-- A placeholder for supplied transition semantics: one step of change. -/
abbrev Transition := World → World

def futureQ (t : Transition) (q : World → Bool) (W : World) : Bool := q (t W)

def gOn : Gate := .attr 0 0 true
def wOn : World := ⟨fun _ => some 0, fun _ => true, fun _ _ => true⟩
def wOff : World := ⟨fun _ => some 0, fun _ => true, fun _ _ => false⟩

theorem future_needs_transitions :
    ∃ (t₁ t₂ : Transition) (W : World) (q : World → Bool),
      futureQ t₁ q W ≠ futureQ t₂ q W ∧
        (gOn.Holds (t₁ W) ∧ ¬ gOn.Holds (t₂ W)) := by
  refine ⟨fun _ => wOn, fun _ => wOff, wOff, fun W => W.val 0 0, by decide, ?_, ?_⟩
  · exact ⟨0, rfl, rfl⟩
  · rintro ⟨b, hb, hv⟩
    simp [wOff] at hb hv

end Combined
