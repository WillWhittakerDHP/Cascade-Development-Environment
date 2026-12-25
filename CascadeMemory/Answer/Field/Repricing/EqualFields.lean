import CascadeMemory.Answer.Field.Repricing.JointReports

/-!
# Accounts with equal fields

`HiddenCost`: a parameter that no finite price reveals and an infinite one does, although every explanation wins
somewhere.  `OwnCost`: adding a report's price to the cost of one answer alone removes the tie at price 1 and leaves
none (`OwnCost.tie_removed`).  `UnsharedDifference`: two accounts with the same field at all prices, infinite ones
included, in which every explanation wins somewhere and whose least costs do not differ by an amount common to the
answers; so neither discarding explanations that never win (`Field.F_keep`) nor an amount common to all answers
(`Field.F_eq_of_common_shift`) relates them.
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing
open Finset

/-- The answer `true` costs `3 + k`, or `3` and the price of report `1`; the answer `false` costs the price of report
`0` and either `k` or the price of report `1`. -/
def HiddenCost.account (k : ℕ∞) : Repricing.Field (Fin 2) (Fin 4) Bool :=
  ⟨![3 + k, k, 3, 0], ![∅, {0}, {1}, {0, 1}], ![true, false, true, false]⟩

namespace HiddenCost

theorem K_eq (k : ℕ∞) (w : Fin 2 → ℕ∞) : (account k).K w = ![3 + k, w 0 + k, 3 + w 1, w 0 + w 1] := by
  funext e; fin_cases e <;> simp [Field.K, account, add_comm]

theorem each_wins (k : ℕ) (e : Fin 4) :
    ∃ w : Fin 2 → ℕ, ∀ f, (account k).K (fun i => w i) e ≤ (account k).K (fun i => w i) f := by
  refine ⟨![![3, k], ![3, k], ![3, k], ![3, k]] e, fun f => ?_⟩
  rw [K_eq]
  fin_cases e <;> fin_cases f <;> simp

theorem mem_F (k : ℕ∞) (w : Fin 2 → ℕ∞) (b : Bool) :
    b ∈ (account k).F w ↔ min k (w 1) ≠ ⊤ ∧ if b then 3 ≤ w 0 else w 0 ≤ 3 := by
  refine RankedRuns.Field.mem_field_iff_exists.trans ?_
  have h3 : (3 : ℕ∞) < ⊤ := ENat.natCast_lt_top 3
  rw [K_eq]
  generalize w 0 = x, w 1 = y
  cases b <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ, account] <;>
    cases k <;> cases x <;> cases y <;> simp [h3] <;> norm_cast <;> omega

theorem finite_prices (k k' : ℕ∞) {w : Fin 2 → ℕ∞} (h : w 1 ≠ ⊤) : (account k).F w = (account k').F w := by
  ext b; simp [mem_F, h]

theorem F_eq_empty_iff (k : ℕ∞) (w : Fin 2 → ℕ∞) : (account k).F w = ∅ ↔ k = ⊤ ∧ w 1 = ⊤ := by
  rw [Field.F_eq_empty_iff, K_eq]
  simp [Fin.forall_fin_succ]
  tauto

end HiddenCost

/-- The answer `true` costs 1 and the prices of the reports in `D`; `false` costs the price of the one report. -/
def OwnCost.account (D : Finset Unit) : Repricing.Field Unit Bool Bool :=
  ⟨fun e => if e then 1 else 0, fun e => if e then D else {()}, id⟩

theorem OwnCost.tie_removed : (∀ w, (account {()}).K w true = (account ∅).K w true + w ()) ∧
    (account ∅).F (fun _ => 1) = Set.univ ∧ ∀ w, (account {()}).F w ≠ Set.univ := by
  refine ⟨fun w => by simp [Field.K, account], Set.eq_univ_of_forall fun b => ?_, fun w h => ?_⟩
  · refine (Field.q_mem_F_iff (P := account ∅) Function.injective_id _ b).2 ?_
    cases b <;> simp [Field.K, account]
  · have := (Field.q_mem_F_iff (P := account {()}) Function.injective_id w true).1 (h ▸ Set.mem_univ _)
    have h2 := this.2 false
    generalize hx : w () = x at *
    simp [Field.K, account, hx] at this h2
    cases x <;> simp at this h2; norm_cast at h2; omega

/-- The answer `true` costs the prices of the reports in `D`, or 1; `false` costs 1 and the price of report `0`. -/
def UnsharedDifference.account (D : Finset (Fin 2)) : Repricing.Field (Fin 2) (Fin 3) Bool :=
  ⟨![0, 1, 1], ![D, ∅, {0}], ![true, true, false]⟩

namespace UnsharedDifference

theorem same_field (w : Fin 2 → ℕ∞) : (account {1}).F w = (account {0, 1}).F w := by
  ext b
  refine RankedRuns.Field.mem_field_iff_exists.trans (Iff.trans ?_ RankedRuns.Field.mem_field_iff_exists.symm)
  cases b <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ, account, Field.K] <;>
    generalize w 0 = x, w 1 = y <;> cases x <;> cases y <;> simp <;> norm_cast <;> omega

theorem each_wins (e : Fin 3) : ∃ w : Fin 2 → ℕ, ∀ D ∈ ({{1}, {0, 1}} : Finset (Finset (Fin 2))), ∀ f,
    (account D).K (fun i => w i) e ≤ (account D).K (fun i => w i) f := by
  refine ⟨![0, if e = 0 then 0 else 1], fun D hD f => ?_⟩
  simp only [mem_insert, mem_singleton] at hD
  rcases hD with rfl | rfl <;> fin_cases e <;> fin_cases f <;> simp [Field.K, account]

open Classical in
theorem least_costs : (account {1}).M ![1, 0] true = 0 ∧ (account {0, 1}).M ![1, 0] true = 1 ∧
    (account {1}).M ![1, 0] false = 2 ∧ (account {0, 1}).M ![1, 0] false = 2 := by
  have t : univ.filter (fun e : Fin 3 => ![true, true, false] e = true) = {0, 1} := by decide
  have f : univ.filter (fun e : Fin 3 => ![true, true, false] e = false) = {2} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first
    | (change (univ.filter fun e : Fin 3 => ![true, true, false] e = true).inf _ = _; rw [t]; simp [Field.K, account])
    | (change (univ.filter fun e : Fin 3 => ![true, true, false] e = false).inf _ = _; rw [f]
       simp [Field.K, account, one_add_one_eq_two])

end UnsharedDifference
end Cascade.Answer.Field.Repricing
