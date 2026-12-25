import CascadeMemory.Deterioration.UnobservedEvents

/-!
# Decisions between acts under an unseen condition

A decision is a table of losses, one for each act and each condition (intact or breached).  Two breach probabilities
have the same best acts in every decision between two acts iff they are equal (`best_eq_iff`).  The entropy of the
condition does not determine the best acts: `p` and `1 - p` have the same entropy, and for `p ≠ 1/2` some decision
between two acts has different best acts at them (`entropy_insufficient`).
-/

set_option autoImplicit false

namespace Cascade.Deterioration.UnobservedEvents
open Real

/-- The expected loss of an act when the condition is breached with probability `p`. -/
def risk {α : Type} (L : α → Bool → ℝ) (p : ℝ) (a : α) : ℝ := (1 - p) * L a false + p * L a true

/-- The acts of least expected loss. -/
def best {α : Type} (L : α → Bool → ℝ) (p : ℝ) : Set α := {a | ∀ b, risk L p a ≤ risk L p b}

theorem best_eq_iff {p p' : ℝ} : (∀ L : Bool → Bool → ℝ, best L p = best L p') ↔ p = p' := by
  refine ⟨fun h => ?_, fun h _ => by rw [h]⟩
  wlog hlt : p < p' generalizing p p'
  · by_contra hne
    exact hne (this (fun L => (h L).symm) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))).symm
  -- one act costs the midpoint in either condition; the other costs `1` if the condition is breached
  have hf := h fun a c => if a then (p + p') / 2 else if c then 1 else 0
  have h1 : false ∈ best (fun a c => if a then (p + p') / 2 else if c then 1 else 0) p := by
    intro b; cases b <;> simp [risk]; linarith
  have h2 := (hf ▸ h1 : _ ∈ best _ p') true
  simp [risk] at h2
  linarith

theorem entropy_insufficient {p : ℝ} (hp : p ≠ 2⁻¹) :
    binEntropy (1 - p) = binEntropy p ∧ ∃ L : Bool → Bool → ℝ, best L (1 - p) ≠ best L p := by
  refine ⟨binEntropy_one_sub p, ?_⟩
  by_contra! h
  exact hp (by linarith [best_eq_iff.1 h])

end Cascade.Deterioration.UnobservedEvents
