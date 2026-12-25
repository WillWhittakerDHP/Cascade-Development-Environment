import Mathlib
import CascadeMemory.Feedback.ResponseWarrants.RelationalLoops
import CascadeMemory.Feedback.Balance.Scalar

open Cascade.Feedback.Balance.Scalar.Fibre (Balance U k)

/-!
# The scalar feedback loop as a drive map on its states

* In the balance coordinate `s` a balance need not determine its drive (`balance_not_driveSeparating`, `t` constant).
* On the states `(e, s)` with `p s = t e` (`State`) the drive is read by `driveMap`, `(e, s) ↦ e + h s`, and the states
  at drive `u` are the balances at `u` (`balanceEquiv`).  The coordinate `e` identifies the state space with `ℝ`
  (`stateEquiv`) and turns the drive map into `U` (`W_eq`).
* So balances exist, are at most one, or are unique at every drive iff `U` is surjective, injective or bijective
  (`balance_all_iff_U`).
-/

namespace Cascade.Feedback.ResponseWarrants.ScalarInstance

open ResponseWarrants Function

noncomputable section

variable (p : ℝ ≃ ℝ) (t : ℝ → ℝ) (h : ℝ)

/-! ## 1. Balance coordinates are not drive-separating -/

theorem balance_not_driveSeparating :
    ¬ ∃ W : ℝ → ℝ, ∀ u s, Balance (Equiv.refl ℝ) (fun _ => 0) 1 u s ↔ W s = u := by
  rintro ⟨W, hW⟩
  have h0 : W 0 = 0 := (hW 0 0).1 (by simp [Balance])
  have h1 : W 0 = 1 := (hW 1 0).1 (by simp [Balance])
  rw [h0] at h1; exact zero_ne_one h1

/-! ## 2. The whole-state instance -/

/-- The states: error `e` and balance variable `s` with the drive-free law `p s = t e`. -/
def State : Set (ℝ × ℝ) := {x | p x.2 = t x.1}

/-- The state space is the graph of `k`, parametrized by the error coordinate. -/
def stateEquiv : State p t ≃ ℝ where
  toFun x := x.1.1
  invFun e := ⟨(e, k p t e), by simp [k, State]⟩
  left_inv x := by
    obtain ⟨⟨e, s⟩, hx⟩ := x
    have hx' : p s = t e := hx
    apply Subtype.ext
    simp only [k, ← hx', Equiv.symm_apply_apply]
  right_inv e := rfl

theorem W_eq : driveMap (State p t) (h * ·) = U p t h ∘ stateEquiv p t := by
  funext x
  obtain ⟨⟨e, s⟩, hx⟩ := x
  have hx' : p s = t e := hx
  show e + h * s = e + h * p.symm (t e)
  rw [← hx', Equiv.symm_apply_apply]

theorem balance_all_iff_U : ((∀ u, ∃ s, Balance p t h u s) ↔ Surjective (U p t h)) ∧
    ((∀ u, {s | Balance p t h u s}.Subsingleton) ↔ Injective (U p t h)) ∧
    ((∀ u, ∃! s, Balance p t h u s) ↔ Bijective (U p t h)) := by
  have := balance_all_iff (State p t) (h * ·)
  rwa [W_eq, (stateEquiv p t).surjective_comp, (stateEquiv p t).injective_comp,
    (stateEquiv p t).bijective_comp] at this

end

end Cascade.Feedback.ResponseWarrants.ScalarInstance
