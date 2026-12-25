import CascadeMemory.Family.Expansion.ResidualMass
import CascadeMemory.Family.Expansion.Limits

/-!
# The grades of progress as quantities

A nonnegative weight on finitely many situations turns the grades of progress into the mass of the situations where
`o` settles the answer, the mass of those where it narrows it, and the mass of the confused pairs it separates
(`confusedMass_eq_add`).  Each is positive exactly when its grade holds on the support (`settledMass_pos_iff`,
`narrowedMass_pos_iff`, `separatedMass_pos_iff`).  The first is at most the second, and at completion both are the
mass of the situations that are confused with another.  No other bound up to a constant holds: the lower grade can
hold without the higher (`Examples.FourAnswers.converse_fails`, `Examples.FourPoint.converse_fails`), and the
separated pairs can have little mass when every situation is settled (`separated_small`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Mass

open Cascade.Observation Finset Classical Refinement Limits

variable {M A B C : Type} [Fintype M]

/-- The mass of the situations of the support at which adding `o` to `s` settles `q`. -/
noncomputable def settledMass (w : M → ℝ) (s : M → B) (o : M → C) (q : M → A) : ℝ :=
  ∑ x with SettlesAt (Function.support w) Eq Eq s o q x, w x

/-- The mass of the situations of the support at which adding `o` to `s` narrows `q`. -/
noncomputable def narrowedMass (w : M → ℝ) (s : M → B) (o : M → C) (q : M → A) : ℝ :=
  ∑ x with NarrowsAt (Function.support w) Eq Eq s o q x, w x

variable {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) {s : M → B} {o : M → C} {q : M → A}
include hw

theorem sum_filter_pos_iff (P : M → Prop) : 0 < ∑ x with P x, w x ↔ ∃ x ∈ Function.support w, P x := by
  rw [sum_pos_iff_of_nonneg fun x _ => hw x]
  exact exists_congr fun x => by simp [(hw x).lt_iff_ne', and_comm]

theorem settledMass_pos_iff : 0 < settledMass w s o q ↔ G1' (Function.support w) s o q :=
  (sum_filter_pos_iff hw _).trans exact_grades.1.symm

theorem narrowedMass_pos_iff : 0 < narrowedMass w s o q ↔ G2 (Function.support w) s o q :=
  (sum_filter_pos_iff hw _).trans exact_grades.2.symm

theorem settledMass_le_narrowedMass : settledMass w s o q ≤ narrowedMass w s o q :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ h => h.narrowsAt) fun x _ _ => hw x

omit hw in
theorem masses_of_completes (h : Resolves (Function.support w) (fun m => (s m, o m)) q) :
    settledMass w s o q = ∑ x with ∃ y, Confused (Function.support w) s q x y, w x ∧
      narrowedMass w s o q = ∑ x with ∃ y, Confused (Function.support w) s q x y, w x := by
  have hc {x} (hx : w x ≠ 0) := settlesAt_of_completes (σ := Eq) (τ := Eq) (x := x) (fun _ => rfl)
    (fun x hx y hy e => h x hx y hy (Prod.ext e.1 e.2)) hx
  simp only [settledMass, narrowedMass, sum_filter]
  constructor <;> refine sum_congr rfl fun x _ => ?_ <;> by_cases hx : w x = 0
  · simp only [hx, ite_self]
  · exact if_congr (hc hx) rfl rfl
  · simp only [hx, ite_self]
  · exact if_congr ⟨fun hn => let ⟨y, hy, _⟩ := hn.separates (fun _ => rfl) (fun _ => rfl) hx; ⟨y, hy⟩,
      fun hy => ((hc hx).2 hy).narrowsAt⟩ rfl rfl

omit hw in
theorem separated_small (c : ℝ) : ∃ w : Bool → ℝ, (∀ m, 0 < w m) ∧ ∑ m, w m = 1 ∧
    let s : Bool → Unit := fun _ => ()
    settledMass w s id id = 1 ∧
      c * (confusedMass w s id - confusedMass w (fun m => (s m, id m)) id) < 1 := by
  have hc : 0 < 2 * (|c| + 1) := by positivity
  have h1 : (2 * (|c| + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [abs_nonneg c])
  set e := (2 * (|c| + 1))⁻¹ with he
  have h0 : 0 < e := inv_pos.2 hc
  have hs : ∀ m : Bool, (0 : ℝ) < if m then e else 1 - e := by rintro (_ | _) <;> simp [h0, h1]
  refine ⟨fun m => if m then e else 1 - e, hs, by simp, ?_, ?_⟩
  · rw [settledMass, filter_true_of_mem]
    · simp
    · exact fun x _ => (settlesAt_of_completes (fun _ => rfl) (fun _ _ _ _ h => h.2) (hs x).ne').2
        ⟨!x, (hs x).ne', (hs _).ne', rfl, by simp⟩
  · have hm : 2 * (|c| + 1) * e = 1 := mul_inv_cancel₀ hc.ne'
    simp [confusedMass]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) (mul_pos h0 (sub_pos.2 h1)).le, abs_nonneg c,
      mul_nonneg (abs_nonneg c) (mul_pos h0 h0).le]

end Cascade.Family.Expansion.Mass
