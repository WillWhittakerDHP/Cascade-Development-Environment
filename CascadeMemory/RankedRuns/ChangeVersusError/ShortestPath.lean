import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# Ranking runs is a shortest-path problem

For any number of dated reports and any change law, the rank of a run is the cost of a path through the pairs of
a time and a state: each step pays its change cost, and each pair visited pays for the reports about that time that
are false there (`rank_eq_path`). The least rank of the runs ending in a given state is computed one time after another
(`iInf_rank_eq_leastArrival`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W J : Type*} {n : ℕ}

open Classical in
/-- Total price of the reports about time `t` that are false in state `w`. -/
noncomputable def penaltyAt [Fintype J] (r : J → Report W n) (t : Fin (n + 1)) (w : W) : ℕ∞ :=
  ∑ j, if (r j).t = t ∧ w ∉ (r j).φ then (r j).e else 0

/-- Least cost of arriving at each state at the last time, starting at the prices `V` and paying the steps of `c`,
computed step by step. -/
noncomputable def leastArrival (V : W → ℕ∞) : {n : ℕ} → Law W n → W → ℕ∞
  | 0, _ => V
  | _ + 1, c => fun w' => ⨅ w, leastArrival V (fun i => c i.castSucc) w + c (Fin.last _) w w'

theorem rank_eq_path [Fintype J] (c : Law W n) (r : J → Report W n) (h : Run W n) :
    rank c r h = penaltyAt r 0 (h 0) + stepCost (fun i w w' => c i w w' + penaltyAt r i.succ w') h := by
  classical
  have key : ∑ j, pen (r j) h = ∑ t, penaltyAt r t (h t) := by
    simp only [penaltyAt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (r j).t (fun t _ ht => if_neg fun H => ht H.1.symm) (by simp)]
    by_cases hj : h (r j).t ∈ (r j).φ <;> simp [pen, hj]
  rw [rank, key, Fin.sum_univ_succ, stepCost, stepCost, Finset.sum_add_distrib, add_left_comm]

theorem leastArrival_eq (V : W → ℕ∞) (c : Law W n) (w : W) :
    leastArrival V c w = ⨅ (h : Run W n) (_ : h (Fin.last n) = w), V (h 0) + stepCost c h := by
  induction n generalizing w with
  | zero =>
    refine le_antisymm (le_iInf₂ fun h hw => ?_) (iInf₂_le_of_le (fun _ => w) rfl ?_)
    · subst hw; simp [leastArrival, stepCost]
    · simp [leastArrival, stepCost]
  | succ n ih =>
    simp only [leastArrival, ih, ENat.iInf_add]
    refine le_antisymm (le_iInf₂ fun h hw => ?_) (le_iInf fun a => le_iInf₂ fun h ha => ?_)
    · refine iInf_le_of_le _ (iInf₂_le_of_le (fun i => h i.castSucc) rfl ?_)
      subst hw
      simp [stepCost, Fin.sum_univ_castSucc, add_assoc]
    · refine iInf₂_le_of_le (Fin.snoc h w) (Fin.snoc_last _ _) ?_
      subst ha
      have h1 (i : Fin (n + 1)) : (Fin.snoc h w : Run W (n + 1)) i.castSucc = h i :=
        Fin.snoc_castSucc (α := fun _ => W) w h i
      have h2 (i : Fin n) : (Fin.snoc h w : Run W (n + 1)) i.castSucc.succ = h i.succ := h1 i.succ
      have h3 : (Fin.snoc h w : Run W (n + 1)) (Fin.last n).succ = w := Fin.snoc_last (α := fun _ => W) w h
      simp only [stepCost, Fin.sum_univ_castSucc, h1, h2, h3, show (Fin.snoc h w : Run W (n + 1)) 0 = h 0 from h1 0,
        ← add_assoc, le_refl]

theorem iInf_rank_eq_leastArrival [Fintype J] (c : Law W n) (r : J → Report W n) (w : W) :
    ⨅ (h : Run W n) (_ : h (Fin.last n) = w), rank c r h =
      leastArrival (penaltyAt r 0) (fun i w w' => c i w w' + penaltyAt r i.succ w') w := by
  simp only [leastArrival_eq, rank_eq_path]

end Cascade.RankedRuns
