import Cascade.Decomposition
import Mathlib.Algebra.Group.Nat.Even

/-!
# Chains of neighbours that differ

Every position of a chain of two-valued parts with neighbours different has both values feasible, whatever the number of
parts (`proj_alternating`), but the two ends differ exactly when the number of parts is even (`alternating_ends`).  So
the members whose ends also differ are all of them for an even number of parts and none for an odd number, with the
same feasible values in both cases.
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.AlternatingChains
open Cascade.Decomposition

theorem heads_alternating : ∀ n, heads (· != ·) (.replicate (n + 1) [false, true]) = [false, true]
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, heads_cons_of_ne_nil _ _ (by simp), heads_alternating n]; rfl

theorem fwd_alternating : ∀ n, fwd (· != ·) [false, true] (.replicate n [false, true]) = [false, true]
  | 0 => rfl
  | n + 1 => fwd_alternating n

theorem proj_alternating (i j : ℕ) :
    proj (· != ·) (.replicate i [false, true]) [false, true] (.replicate j [false, true]) = [false, true] := by
  have hl a : leftOK (· != ·) (.replicate i [false, true]) a = true := by
    cases i with
    | zero => rfl
    | succ i => rw [List.replicate_succ, leftOK, fwd_alternating]; cases a <;> rfl
  have hr a : rightOK (· != ·) (.replicate j [false, true]) a = true := by
    cases j with
    | zero => rfl
    | succ j => rw [List.replicate_succ, rightOK, ← List.replicate_succ, heads_alternating]; cases a <;> rfl
  simp [proj, hl, hr]

theorem alternating_ends {n : ℕ} {as : List Bool} (h : as ∈ joint (· != ·) (.replicate n [false, true])) (hn : n ≠ 0) :
    as.getLastD false ≠ as.headD false ↔ Even n := by
  obtain ⟨hf, hc⟩ := (mem_joint _).1 h
  obtain rfl : as.length = n := by simpa using hf.length_eq
  clear h hf
  induction as with
  | nil => simp at hn
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b as =>
      simp only [chainOK, Bool.and_eq_true, bne_iff_ne] at hc
      have := ih hc.2 (by simp)
      rw [List.length_cons, Nat.even_add_one, ← this]
      simp only [List.getLastD_cons, List.headD_cons] at this ⊢
      generalize List.getLastD as b = c at *
      revert hc; cases a <;> cases b <;> cases c <;> simp

end Cascade.Agreement.Rejoining.AlternatingChains
