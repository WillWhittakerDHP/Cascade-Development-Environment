import Cascade.Bracket
import Mathlib.Tactic

/-!
# Two opposed sources behind gates

The bracket theorem decides a family of gate settings at its ends when the question is monotone in the setting and the
end settings belong to the family, that is, have an operating point.  Here a node with a positive load conductance is
fed through two gates and equal positive resistances by sources `E` and `-E`.  If `E ≠ 0`, "the potential is zero" is
monotone in no product order of the gates (`potential_zero_not_mono`).  If `0 ≤ E`, the signed potential rises with one
gate and falls with the other (`potential_ge_mono`), so its thresholds are decided at the ends of that order.  A gate
that shorts an ideal source `E ≠ 0` has no operating point when closed, so the closed end is not in the family
(`shorted_settings`).
-/

set_option autoImplicit false

namespace Cascade.Bracket.OpposedSources

/-- The potential `P` of a node with load conductance `G`, joined through resistances `r` to a source `E` when `s.1` and
to a source `-E` when `s.2`: the solution of `G * P = s.1 * (E - P) / r + s.2 * (-E - P) / r`. -/
noncomputable def potential (E r G : ℝ) (s : Bool × Bool) : ℝ :=
  E / r * (s.1.toNat - s.2.toNat) / (G + (s.1.toNat + s.2.toNat) / r)

variable {E r G : ℝ}

theorem potential_zero_not_mono (hE : E ≠ 0) (hr : 0 < r) (hG : 0 < G) (r₁ r₂ : Bool → Bool → Prop)
    (h₁ : r₁ = (· ≤ ·) ∨ r₁ = (· ≥ ·)) (h₂ : r₂ = (· ≤ ·) ∨ r₂ = (· ≥ ·)) :
    ¬ Mono (fun s t => r₁ s.1 t.1 ∧ r₂ s.2 t.2) (potential E r G · = 0) := by
  have h : G + 1 / r ≠ 0 := by positivity
  intro hm
  have h0 := hm (false, false) (true, false)
  have h1 := hm (true, true) (false, true)
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all [potential, hr.ne']

theorem potential_ge_mono (hE : 0 ≤ E) (hr : 0 < r) (hG : 0 < G) (c : ℝ) :
    Mono (fun s t : Bool × Bool => s.1 ≤ t.1 ∧ t.2 ≤ s.2) (c ≤ potential E r G ·) := by
  have h : 0 ≤ E / r / (G + r⁻¹) := by positivity
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> simp [potential, neg_div] <;> intros <;> linarith

theorem shorted_settings (hE : E ≠ 0) :
    {closed : Bool | ∃ v : ℝ, v = E ∧ (closed = true → v = 0)} = {false} := by
  ext s; cases s <;> simp [hE]

end Cascade.Bracket.OpposedSources
