import CascadeMemory.Histories.RunGrouping.Runs
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Readings at given dates: when they settle the time between

Let a condition hold exactly at the times in `U`, and let it be read at the dates `E`.  If it holds at `s` and at `t`,
and every reading between them finds that it holds, then it held all the time from `s` to `t` exactly when every run of
its failure inside `(s, t)` contains one of the dates (`held_between_iff`).  If `U` is an upper set there is no such run
(`no_run_between_of_isUpperSet`).

The readings at the cuts determine the whole history where between consecutive cuts it follows a law with one unknown
constant that the two end readings fix (`eqOn_of_cut_readings`), as when a level relaxes at a known rate towards an
unread target, which may change at each cut (`eqOn_of_relaxing`).  If the rate is unknown too, the readings can leave
the level between them open: from `0` it can come to `1/2` by relaxing towards `1` or, more slowly, towards `2`
(`unknown_rate_leaves_level_open`).  A level that rises from `0` at a steady rate `r ≥ 1` and stops at `1` reads `0` at
`0` and `1` at `1` whatever `r` is, and first reaches the cap at `1 / r` (`capped_readings`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set RunGrouping

section Between
variable {T : Type*} [LinearOrder T] {U E : Set T} {s t : T}

theorem held_between_iff (hs : s ∈ U) (ht : t ∈ U) (hE : E ∩ Icc s t ⊆ U) :
    Icc s t ⊆ U ↔ ∀ r ∈ runs Uᶜ, r ⊆ Ioo s t → (r ∩ E).Nonempty := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ hr
    exact absurd (h (Ioo_subset_Icc_self (hr (self_mem_ordConnectedComponent.2 hx)))) hx
  · intro h x hx
    by_contra hxU
    have hsub : Uᶜ.ordConnectedComponent x ⊆ Uᶜ := ordConnectedComponent_subset
    have hc : OrdConnected (Uᶜ.ordConnectedComponent x) := inferInstance
    have hxr : x ∈ Uᶜ.ordConnectedComponent x := self_mem_ordConnectedComponent.2 hxU
    have hr : Uᶜ.ordConnectedComponent x ⊆ Ioo s t := fun z hz =>
      ⟨not_le.1 fun h' => hsub (hc.out hz hxr ⟨h', hx.1⟩) hs, not_le.1 fun h' => hsub (hc.out hxr hz ⟨hx.2, h'⟩) ht⟩
    obtain ⟨e, her, heE⟩ := h _ ⟨x, hxU, rfl⟩ hr
    exact hsub her (hE ⟨heE, Ioo_subset_Icc_self (hr her)⟩)

theorem no_run_between_of_isUpperSet (hU : IsUpperSet U) : ∀ r ∈ runs Uᶜ, ¬ r ⊆ Ioo s t := by
  rintro _ ⟨x, hx, rfl⟩ hr
  have hsx := (hr (self_mem_ordConnectedComponent.2 hx)).1
  refine lt_irrefl s (hr (mem_ordConnectedComponent.2 fun z hz => ?_)).1
  rw [uIcc_of_ge hsx.le] at hz
  exact fun h => hx (hU hz.2 h)

theorem eqOn_of_cut_readings {V : Type*} {n : ℕ} {c : Fin (n + 1) → T} {x y : T → V}
    (h : ∀ i : Fin n, x (c i.castSucc) = y (c i.castSucc) → x (c i.succ) = y (c i.succ) →
      EqOn x y (Ioo (c i.castSucc) (c i.succ))) (he : ∀ i, x (c i) = y (c i)) :
    EqOn x y (Icc (c 0) (c (Fin.last n))) := by
  intro t ht
  by_cases hr : t ∈ range c
  · obtain ⟨i, rfl⟩ := hr
    exact he i
  · obtain ⟨g, hg⟩ := exists_gap (ht.1.lt_of_ne fun e => hr ⟨_, e⟩) hr _ (ht.2.lt_of_ne fun e => hr ⟨_, e.symm⟩)
    exact h g (he _) (he _) hg

end Between

theorem eqOn_of_relaxing {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : StrictMono c) {k : Fin n → ℝ} (hk : ∀ i, k i ≠ 0)
    {x y : ℝ → ℝ}
    (hx : ∀ i, ∃ u, ∀ t ∈ Icc (c i.castSucc) (c i.succ),
      x t = u + (x (c i.castSucc) - u) * Real.exp (-k i * (t - c i.castSucc)))
    (hy : ∀ i, ∃ u, ∀ t ∈ Icc (c i.castSucc) (c i.succ),
      y t = u + (y (c i.castSucc) - u) * Real.exp (-k i * (t - c i.castSucc)))
    (he : ∀ i, x (c i) = y (c i)) : EqOn x y (Icc (c 0) (c (Fin.last n))) := by
  refine eqOn_of_cut_readings (fun i h₀ h₁ t ht => ?_) he
  obtain ⟨u, hu⟩ := hx i
  obtain ⟨v, hv⟩ := hy i
  have hlt : c i.castSucc < c i.succ := hc Fin.castSucc_lt_succ
  have hE : Real.exp (-k i * (c i.succ - c i.castSucc)) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff]
    exact mul_ne_zero (neg_ne_zero.2 (hk i)) (sub_ne_zero.2 hlt.ne')
  have huv : u = v := by
    rw [hu _ (right_mem_Icc.2 hlt.le), hv _ (right_mem_Icc.2 hlt.le), h₀] at h₁
    refine mul_right_cancel₀ (sub_ne_zero.2 hE.symm) ?_
    linear_combination h₁
  rw [hu t (Ioo_subset_Icc_self ht), hv t (Ioo_subset_Icc_self ht), h₀, huv]

theorem unknown_rate_leaves_level_open : ∃ k k' : ℝ, 0 < k' ∧ k' < k ∧
    1 + (0 - 1) * Real.exp (-k * 1) = 1 / 2 ∧ 2 + (0 - 2) * Real.exp (-k' * 1) = 1 / 2 ∧
      1 + (0 - 1) * Real.exp (-k * (1 / 2)) ≠ 2 + (0 - 2) * Real.exp (-k' * (1 / 2)) := by
  have e : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have e' : Real.exp (-Real.log (4 / 3)) = 3 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ⟨Real.log 2, Real.log (4 / 3), Real.log_pos (by norm_num), Real.log_lt_log (by norm_num) (by norm_num),
    by rw [mul_one, e]; norm_num, by rw [mul_one, e']; norm_num, fun h => ?_⟩
  have a : Real.exp (-Real.log 2 * (1 / 2)) ^ 2 = 1 / 2 := by
    rw [← Real.exp_nat_mul]; convert e using 2; push_cast; ring
  have b : Real.exp (-Real.log (4 / 3) * (1 / 2)) ^ 2 = 3 / 4 := by
    rw [← Real.exp_nat_mul]; convert e' using 2; push_cast; ring
  have h7 : Real.exp (-Real.log (4 / 3) * (1 / 2)) = 7 / 8 := by nlinarith
  rw [h7] at b
  norm_num at b

theorem capped_readings {r : ℝ} (hr : 1 ≤ r) :
    min 1 (r * 0) = 0 ∧ min 1 (r * 1) = 1 ∧ IsLeast {t | min 1 (r * t) = 1} (1 / r) := by
  have h0 : 0 < r := one_pos.trans_le hr
  refine ⟨by simp, by simpa using hr, by simp [h0.ne'], fun t ht => ?_⟩
  rw [div_le_iff₀' h0]
  exact min_eq_left_iff.1 ht

end Cascade.Histories.Time
