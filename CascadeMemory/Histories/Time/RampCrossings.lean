import CascadeMemory.Histories.Time.BoundedRates
import CascadeMemory.Histories.Time.RampDurations
import CascadeMemory.Histories.Time.WindowDurations

/-!
# How long a level with bounded slope stays below a threshold

A real level goes from `u` at `a` to `v` at `c` with slope between `lo > 0` and `hi`, and `u ≤ θ ≤ v`.

* If the level is `θ` at `t₀`, it is at most `θ` for exactly the time `t₀ - a` (`dur_below_iff_of_crossing`), and it
  is `θ` at some instant (`exists_crossing`).
* The times that the level can spend at or below `θ` are the `d` for which a level can go from `u` to `θ` in the time
  `d` and from `θ` to `v` in the time `c - a - d` (`exists_dur_below_iff`).  They form a closed interval
  (`durs_below_eq_Icc`).
* If there is such a level, the two end values fix this time exactly when `θ` is one of them, the bounds are equal, or
  the level rises at a bound throughout (`dur_below_fixed_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

variable {lo hi a c u v θ d t₀ : ℝ} {p : ℝ → ℝ}

theorem dur_below_iff_of_crossing (hlo : 0 < lo) (hp : (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c p)
    (h₁ : a ≤ t₀) (h₂ : t₀ ≤ c) (h : p t₀ = θ) : Dur {t | p t ≤ θ} a c d ↔ d = t₀ - a := by
  have H := slopeLaw_const_iff.1 hp
  have key : Dur {t | p t ≤ θ} a c (t₀ - a) := by
    refine ((Dur.full h₁ fun t h3 h4 => ?_).cat (Dur.empty h₂ fun t h3 h4 ht => ?_)).of_eq (add_zero _)
    · have := (H t ⟨h3.le, h4.le.trans h₂⟩ t₀ ⟨h₁, h₂⟩ h4.le).1
      have h0 := mul_pos hlo (sub_pos.2 h4)
      simp only [id] at this
      rw [mem_setOf_eq]
      linarith
    · have := (H t₀ ⟨h₁, h₂⟩ t ⟨h₁.trans h3.le, h4.le⟩ h3.le).1
      have h0 := mul_pos hlo (sub_pos.2 h3)
      simp only [id, mem_setOf_eq] at this ht
      linarith
  exact ⟨fun h => h.unique key, fun h => h ▸ key⟩

theorem exists_crossing (hac : a ≤ c) (hp : (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c p)
    (h₁ : p a ≤ θ) (h₂ : θ ≤ p c) : ∃ t ∈ Icc a c, p t = θ :=
  intermediate_value_Icc hac (continuousOn_of_slopes hp) ⟨h₁, h₂⟩

theorem exists_dur_below_iff (hlo : 0 < lo) (hle : lo ≤ hi) (hac : a ≤ c) (hu : u ≤ θ) (hv : θ ≤ v) :
    (∃ p : ℝ → ℝ, (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c p ∧ p a = u ∧ p c = v ∧ Dur {t | p t ≤ θ} a c d) ↔
      (lo * d ≤ θ - u ∧ θ - u ≤ hi * d) ∧ lo * (c - a - d) ≤ v - θ ∧ v - θ ≤ hi * (c - a - d) := by
  have hhi := hlo.trans_le hle
  constructor
  · rintro ⟨p, hp, rfl, rfl, hd⟩
    obtain ⟨t, ht, rfl⟩ := exists_crossing hac hp hu hv
    obtain rfl := (dur_below_iff_of_crossing hlo hp ht.1 ht.2 rfl).1 hd
    have H := slopeLaw_const_iff.1 hp
    rw [sub_sub_sub_cancel_right]
    exact ⟨H a ⟨le_rfl, hac⟩ t ht ht.1, H t ht c ⟨hac, le_rfl⟩ ht.2⟩
  · rintro ⟨h1, h2⟩
    have hd : 0 ≤ d := nonneg_of_mul_nonneg_right ((sub_nonneg.2 hu).trans h1.2) hhi
    have hd' : 0 ≤ c - a - d := nonneg_of_mul_nonneg_right ((sub_nonneg.2 hv).trans h2.2) hhi
    have hm : a ≤ a + d := by linarith
    have hm' : a + d ≤ c := by linarith
    obtain ⟨p, hp, hpa, hpm⟩ := (exists_ramp_iff (K := ℝ) (u := u) (v := θ) (lo := lo) (hi := hi) hm).2
      (by simpa using h1)
    obtain ⟨q, hq, hqm, hqc⟩ := (exists_ramp_iff (K := ℝ) (u := θ) (v := v) (lo := lo) (hi := hi) hm').2
      (by rwa [← sub_sub])
    classical
    have hr := (IntervalLaw.adm_piecewise_iff _ hm hm' (hpm.trans hqm.symm)).2 ⟨hp, hq⟩
    have e : (Iic (a + d)).piecewise p q (a + d) = θ := (piecewise_eq_of_mem _ _ _ (mem_Iic.2 le_rfl)).trans hpm
    refine ⟨_, hr, (piecewise_eq_of_mem _ _ _ (mem_Iic.2 hm)).trans hpa, ?_,
      (dur_below_iff_of_crossing hlo hr hm hm' e).2 (by ring)⟩
    rcases hm'.eq_or_lt with h | h
    · rw [← h, e, ← hqm, h, hqc]
    · exact (piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 h)).trans hqc

theorem durs_below_eq_Icc (hlo : 0 < lo) (hle : lo ≤ hi) (hac : a ≤ c) (hu : u ≤ θ) (hv : θ ≤ v) :
    {d | ∃ p : ℝ → ℝ, (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c p ∧ p a = u ∧ p c = v ∧
      Dur {t | p t ≤ θ} a c d} =
    Icc (max ((θ - u) / hi) (c - a - (v - θ) / lo)) (min ((θ - u) / lo) (c - a - (v - θ) / hi)) := by
  ext d
  rw [mem_setOf_eq, exists_dur_below_iff hlo hle hac hu hv, mem_Icc, max_le_iff, le_min_iff,
    div_le_iff₀' (hlo.trans_le hle), le_div_iff₀' hlo, sub_le_comm (b := (v - θ) / lo), le_sub_comm (a := d),
    le_div_iff₀' hlo, div_le_iff₀' (hlo.trans_le hle)]
  tauto

theorem dur_below_fixed_iff (hlo : 0 < lo) (hle : lo ≤ hi) (hac : a ≤ c) (hu : u ≤ θ) (hv : θ ≤ v)
    (h₁ : lo * (c - a) ≤ v - u) (h₂ : v - u ≤ hi * (c - a)) :
    {d | ∃ p : ℝ → ℝ, (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c p ∧ p a = u ∧ p c = v ∧
      Dur {t | p t ≤ θ} a c d}.Subsingleton ↔
    θ = u ∨ θ = v ∨ lo = hi ∨ v - u = lo * (c - a) ∨ v - u = hi * (c - a) := by
  have hhi := hlo.trans_le hle
  constructor
  · rw [durs_below_eq_Icc hlo hle hac hu hv]
    intro H
    by_contra! hn
    obtain ⟨n1, n2, n3, n4, n5⟩ := hn
    have p1 : 0 < θ - u := sub_pos.2 (hu.lt_of_ne n1.symm)
    have p2 : 0 < v - θ := sub_pos.2 (hv.lt_of_ne n2)
    have p3 := hle.lt_of_ne n3
    have q1 : (v - u) / hi < c - a := (div_lt_iff₀' hhi).2 (h₂.lt_of_ne n5)
    have q2 : c - a < (v - u) / lo := (lt_div_iff₀' hlo).2 (h₁.lt_of_ne n4.symm)
    have e x : (v - u) / x = (θ - u) / x + (v - θ) / x := by rw [← add_div]; congr 1; ring
    rw [e] at q1 q2
    have h : max ((θ - u) / hi) (c - a - (v - θ) / lo) < min ((θ - u) / lo) (c - a - (v - θ) / hi) := by
      have r1 := div_lt_div_of_pos_left p1 hlo p3
      have r2 := div_lt_div_of_pos_left p2 hlo p3
      refine max_lt (lt_min r1 ?_) (lt_min ?_ ?_) <;> linarith
    exact h.ne (H ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩)
  · intro H d hd d' hd'
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (exists_dur_below_iff hlo hle hac hu hv).1 hd
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (exists_dur_below_iff hlo hle hac hu hv).1 hd'
    rw [mul_sub] at a3 a4 b3 b4
    rcases H with rfl | rfl | rfl | h | h
    · have := nonneg_of_mul_nonneg_right ((sub_self θ).symm.le.trans a2) hhi
      have := nonneg_of_mul_nonneg_right ((sub_self θ).symm.le.trans b2) hhi
      nlinarith
    · rw [sub_self, ← mul_sub] at a3 a4 b3 b4
      have := nonneg_of_mul_nonneg_right a4 hhi
      have := nonneg_of_mul_nonneg_right b4 hhi
      nlinarith
    · exact mul_left_cancel₀ hlo.ne' (by linarith)
    · exact mul_left_cancel₀ hlo.ne' (by linarith)
    · exact mul_left_cancel₀ hhi.ne' (by linarith)

end Cascade.Histories.Time
