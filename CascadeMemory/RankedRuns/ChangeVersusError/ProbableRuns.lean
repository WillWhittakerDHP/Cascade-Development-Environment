import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# Change and error under a probability over runs

When every change has the same weight `ε` and every staying step the same weight `σ`, the total weight of a set of runs
is fixed by how many of them make each number of changes (`sum_chainWeight_eq_card`), and if `0 < ε < σ`, the heaviest
runs are those with the fewest changes (`chainWeight_lt_iff`).

Take two states, equally likely at first, that change with chance `ε` at each step, a report "open at first" that is
wrong with chance `p`, and a certain report "shut at last". If `0 < ε < 1 / 2`, `p ≤ 1` and there is at least one step,
"shut throughout" is the one most probable run iff `ε < p` (`shut_mostProbable_iff`). "Open at first" is the more
probable answer iff `(1 - 2 * ε) ^ n < 1 - 2 * p` (`open_moreProbable_iff`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

open Finset

/-- Weight of a run whose steps are independent: `σ` for staying and `ε` for a change. -/
def chainWeight {W : Type*} [DecidableEq W] {n : ℕ} (σ ε : ℝ) (h : Run W n) : ℝ :=
  ∏ i : Fin n, if h i.castSucc = h i.succ then σ else ε

theorem chainWeight_eq {W : Type*} [DecidableEq W] {n : ℕ} (σ ε : ℝ) (h : Run W n) :
    chainWeight σ ε h =
      σ ^ (n - #{i : Fin n | h i.castSucc ≠ h i.succ}) * ε ^ #{i : Fin n | h i.castSucc ≠ h i.succ} := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => h i.castSucc = h i.succ)
  rw [card_univ, Fintype.card_fin] at h1
  rw [chainWeight, prod_ite, prod_const, prod_const, ← Nat.eq_sub_of_add_eq h1]

theorem chainWeight_lt_iff {W : Type*} [DecidableEq W] {n : ℕ} {σ ε : ℝ} (h0 : 0 < ε) (h1 : ε < σ) (h h' : Run W n) :
    chainWeight σ ε h < chainWeight σ ε h' ↔
      #{i : Fin n | h' i.castSucc ≠ h' i.succ} < #{i : Fin n | h i.castSucc ≠ h i.succ} := by
  have hle (h : Run W n) : #{i : Fin n | h i.castSucc ≠ h i.succ} ≤ n := (card_le_univ _).trans (by simp)
  have key {k l : ℕ} (hkl : k < l) (hl : l ≤ n) : σ ^ (n - l) * ε ^ l < σ ^ (n - k) * ε ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkl
    rw [show n - k = n - (k + d + 1) + (d + 1) by omega, add_assoc, pow_add, pow_add]
    have : ε ^ (d + 1) < σ ^ (d + 1) := pow_lt_pow_left₀ h1 h0.le d.succ_ne_zero
    have := mul_lt_mul_of_pos_left this (mul_pos (pow_pos (h0.trans h1) (n - (k + (d + 1)))) (pow_pos h0 k))
    calc _ = _ := by ring
      _ < _ := this
      _ = _ := by ring
  rw [chainWeight_eq, chainWeight_eq]
  refine ⟨fun H => ?_, fun H => key H (hle h)⟩
  by_contra! hn
  rcases hn.eq_or_lt with e | e
  · rw [e] at H; exact H.false
  · exact (key e (hle h')).not_gt H

theorem sum_chainWeight_eq_card {W : Type*} [DecidableEq W] {n : ℕ} (σ ε : ℝ) (S : Finset (Run W n)) :
    ∑ h ∈ S, chainWeight σ ε h = ∑ k ∈ range (n + 1),
      #{h ∈ S | #{i : Fin n | h i.castSucc ≠ h i.succ} = k} * (σ ^ (n - k) * ε ^ k) := by
  have hle (h : Run W n) : #{i : Fin n | h i.castSucc ≠ h i.succ} ≤ n := (card_le_univ _).trans (by simp)
  rw [← sum_fiberwise_of_maps_to (g := fun h : Run W n => #{i : Fin n | h i.castSucc ≠ h i.succ})
    (fun h _ => mem_range_succ_iff.2 (hle h))]
  refine sum_congr rfl fun k _ => ?_
  rw [← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun h hh => by rw [chainWeight_eq, (mem_filter.1 hh).2]

variable {n : ℕ} {ε p : ℝ}

theorem sum_chainWeight_ends (ε : ℝ) (n : ℕ) (a : Bool) :
    ∑ h : Run Bool n with h 0 = a ∧ h (Fin.last n) = false, chainWeight (1 - ε) ε h =
      (1 + (if a then -1 else 1) * (1 - 2 * ε) ^ n) / 2 := by
  induction n generalizing a with
  | zero =>
    rw [sum_filter, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    cases a <;> simp [chainWeight]
  | succ n ih =>
    have key : ∑ h : Run Bool (n + 1) with h 0 = a ∧ h (Fin.last (n + 1)) = false, chainWeight (1 - ε) ε h =
        ∑ b, (if a = b then 1 - ε else ε) *
          ∑ h : Run Bool n with h 0 = b ∧ h (Fin.last n) = false, chainWeight (1 - ε) ε h := by
      simp only [sum_filter, mul_sum]
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single a, sum_comm]
      · refine sum_congr rfl fun h _ => ?_
        rw [Fintype.sum_eq_single (h 0) (by intro b hb; simp [hb.symm])]
        simp [Fin.consEquiv, chainWeight, Fin.prod_univ_succ, ← Fin.succ_last]
      · intro b hb; simp [Fin.consEquiv, hb]
    rw [key, Fintype.sum_bool, ih, ih]
    cases a <;> simp <;> ring

theorem hasDerivAt_sum_chainWeight_change (n : ℕ) :
    HasDerivAt (fun ε => ∑ h : Run Bool n with h 0 = true ∧ h (Fin.last n) = false, chainWeight (1 - ε) ε h) n 0 := by
  simp only [sum_chainWeight_ends, if_true]
  convert ((((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1).fun_pow n).const_mul (-1)).const_add 1).div_const 2
    using 1
  simp

/-- Weight of a run given a report "open at first", wrong with chance `p`, both states being equally likely at first.
The common factor `1 / 2` is left out. -/
def reportedWeight (ε p : ℝ) (h : Run Bool n) : ℝ := (if h 0 then 1 - p else p) * chainWeight (1 - ε) ε h

theorem shut_mostProbable_iff (h0 : 0 < ε) (h1 : ε < 1 / 2) (hp : p ≤ 1) :
    (∀ h : Run Bool (n + 1), h (Fin.last _) = false → h ≠ (fun _ => false) →
      reportedWeight ε p h < reportedWeight (n := n + 1) ε p fun _ => false) ↔ ε < p := by
  have hs : 0 < 1 - ε := by linarith
  have hpow := pow_pos hs n
  have hc : reportedWeight (n := n + 1) ε p (fun _ => false) = p * ((1 - ε) ^ n * (1 - ε)) := by
    simp [reportedWeight, chainWeight, pow_succ]
  rw [hc]
  constructor
  · intro H
    have := H (Fin.cons true fun _ => false) (by rw [← Fin.succ_last, Fin.cons_succ]) fun h => by
      simpa using congrFun h 0
    simp only [reportedWeight, chainWeight, Fin.prod_univ_succ, ← Fin.succ_castSucc, Fin.castSucc_zero, Fin.cons_zero,
      Fin.cons_succ, if_true, Bool.true_eq_false, if_false, prod_const, card_univ, Fintype.card_fin] at this
    nlinarith
  · intro hε h hl hne
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), h i.castSucc ≠ h i.succ := by
      by_contra! H
      exact hne (funext fun i => Fin.reverseInduction hl (fun i ih => (H i).trans ih) i)
    have hw : chainWeight (1 - ε) ε h ≤ ε * (1 - ε) ^ n := by
      rw [chainWeight, ← mul_prod_erase _ _ (mem_univ i), if_neg hi]
      refine mul_le_mul_of_nonneg_left ((prod_le_prod₀ (g := fun _ => 1 - ε) ?_ ?_).trans ?_) h0.le
      · intro j _; split_ifs <;> linarith
      · intro j _; split_ifs <;> linarith
      · simp
    have hq : (if h 0 then 1 - p else p) * ε < p * (1 - ε) := by split_ifs <;> nlinarith
    calc reportedWeight ε p h ≤ (if h 0 then 1 - p else p) * (ε * (1 - ε) ^ n) :=
          mul_le_mul_of_nonneg_left hw (by split_ifs <;> linarith)
      _ < _ := by nlinarith

theorem open_moreProbable_iff :
    ∑ h : Run Bool n with h 0 = false ∧ h (Fin.last n) = false, reportedWeight ε p h <
      ∑ h : Run Bool n with h 0 = true ∧ h (Fin.last n) = false, reportedWeight ε p h ↔
      (1 - 2 * ε) ^ n < 1 - 2 * p := by
  have key (a : Bool) : ∑ h : Run Bool n with h 0 = a ∧ h (Fin.last n) = false, reportedWeight ε p h =
      (if a then 1 - p else p) * ((1 + (if a then -1 else 1) * (1 - 2 * ε) ^ n) / 2) := by
    rw [← sum_chainWeight_ends, mul_sum]
    exact sum_congr rfl fun h hh => by rw [reportedWeight, (mem_filter.1 hh).2.1]
  rw [key, key]
  simp only [Bool.false_eq_true, if_false, if_true]
  constructor <;> intro <;> nlinarith

theorem two_le_of_answers_disagree (h0 : 0 < ε) (hp : ε < p) (h : (1 - 2 * ε) ^ n < 1 - 2 * p) : 2 ≤ n := by
  by_contra! hn
  interval_cases n <;> norm_num at h <;> linarith

theorem answers_disagree_three_steps :
    (∀ h : Run Bool 3, h (Fin.last _) = false → h ≠ (fun _ => false) →
      reportedWeight (1 / 10) (1 / 5) h < reportedWeight (n := 3) (1 / 10) (1 / 5) fun _ => false) ∧
    ∑ h : Run Bool 3 with h 0 = false ∧ h (Fin.last 3) = false, reportedWeight (1 / 10) (1 / 5) h <
      ∑ h : Run Bool 3 with h 0 = true ∧ h (Fin.last 3) = false, reportedWeight (1 / 10) (1 / 5) h :=
  ⟨(shut_mostProbable_iff (n := 2) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    open_moreProbable_iff.2 (by norm_num)⟩

end Cascade.RankedRuns
