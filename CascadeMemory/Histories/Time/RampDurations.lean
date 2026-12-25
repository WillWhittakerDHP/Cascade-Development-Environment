import CascadeMemory.Histories.Time.SlopeLaws
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-!
# How long a level takes between two values when its slope is bounded

The slope of a level lies between `lo` and `hi` (`slopeLaw`, with constant bounds).

* A straight line goes from `u` at `a` to `v` at `c`, and all bounds that its slope satisfies admit it (`exists_line`).
* The level can go from `u` at `a` to `v` at `c` exactly when `v - u` lies between `lo * (c - a)` and `hi * (c - a)`
  (`exists_ramp_iff`).  Two levels that must be equal at every instant, each with its own bounds, can do so together
  exactly when each can alone (`exists_common_ramp_iff`).
* For `0 < lo ≤ hi` and `u ≤ v` the durations are those from `(v - u) / hi` to `(v - u) / lo` (`ramp_durations`), so
  `u` and `v` fix the duration only if they or the two bounds are equal (`ramp_duration_fixed_iff`).
* Values listed in between, reached one after the other, leave the same total durations (`exists_stages_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {lo hi lo' hi' a c u v : K}

theorem slopeLaw_instant {V : Type*} (q : V → K) (lo hi a : K) (x : V) :
    (slopeLaw q (fun _ => lo) fun _ => hi).Adm a a fun _ => x :=
  slopeLaw_const_iff.2 fun s hs t ht _ => by simp [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]

theorem exists_line (hac : a ≤ c) (h : a = c → u = v) :
    ∃ p : K → K, p a = u ∧ p c = v ∧ (∀ t, a < t → t < c → ∃ r, 0 < r ∧ r < 1 ∧ p t = u + r * (v - u)) ∧
      ∀ lo hi, lo * (c - a) ≤ v - u → v - u ≤ hi * (c - a) → (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c p := by
  rcases hac.eq_or_lt with rfl | hlt
  · obtain rfl := h rfl
    exact ⟨fun _ => u, rfl, rfl, fun t h1 h2 => absurd h1 h2.not_gt, fun lo hi _ _ => slopeLaw_instant id lo hi a u⟩
  have h0 := sub_pos.2 hlt
  refine ⟨fun t => u + (v - u) / (c - a) * (t - a), by simp, by simp [div_mul_cancel₀ _ h0.ne'], fun t h1 h2 =>
    ⟨(t - a) / (c - a), div_pos (sub_pos.2 h1) h0, (div_lt_one h0).2 (sub_lt_sub_right h2 a), by ring⟩,
    fun lo hi h1 h2 => slopeLaw_const_iff.2 fun s _ t _ hst => ?_⟩
  have h3 := sub_nonneg.2 hst
  have e : id (u + (v - u) / (c - a) * (t - a)) - id (u + (v - u) / (c - a) * (s - a)) =
    (v - u) / (c - a) * (t - s) := by simp only [id]; ring
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ h0).2 h1) h3, mul_le_mul_of_nonneg_right ((div_le_iff₀ h0).2 h2) h3⟩

theorem exists_common_ramp_iff (hac : a ≤ c) :
    (∃ p : K → K, (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c p ∧
      (slopeLaw id (fun _ => lo') fun _ => hi').Adm a c p ∧ p a = u ∧ p c = v) ↔
      (lo * (c - a) ≤ v - u ∧ v - u ≤ hi * (c - a)) ∧ lo' * (c - a) ≤ v - u ∧ v - u ≤ hi' * (c - a) := by
  constructor
  · rintro ⟨p, h, h', rfl, rfl⟩
    exact ⟨slopeLaw_const_iff.1 h a ⟨le_rfl, hac⟩ c ⟨hac, le_rfl⟩ hac,
      slopeLaw_const_iff.1 h' a ⟨le_rfl, hac⟩ c ⟨hac, le_rfl⟩ hac⟩
  · rintro ⟨h, h'⟩
    obtain ⟨p, ha, hc, -, hp⟩ := exists_line (u := u) (v := v) hac fun e => by
      rw [e, sub_self, mul_zero, mul_zero] at h; linarith [h.1, h.2]
    exact ⟨p, hp _ _ h.1 h.2, hp _ _ h'.1 h'.2, ha, hc⟩

theorem exists_ramp_iff (hac : a ≤ c) :
    (∃ p : K → K, (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c p ∧ p a = u ∧ p c = v) ↔
      lo * (c - a) ≤ v - u ∧ v - u ≤ hi * (c - a) := by
  have := exists_common_ramp_iff (lo := lo) (hi := hi) (lo' := lo) (hi' := hi) (u := u) (v := v) hac
  simpa only [and_self, ← and_assoc] using this

theorem ramp_durations (hlo : 0 < lo) (hhi : lo ≤ hi) (huv : u ≤ v) :
    {d | 0 ≤ d ∧ ∃ p : K → K, (slopeLaw id (fun _ => lo) fun _ => hi).Adm a (a + d) p ∧ p a = u ∧ p (a + d) = v} =
      Icc ((v - u) / hi) ((v - u) / lo) := by
  have hh := hlo.trans_le hhi
  ext d
  rw [mem_Icc, div_le_iff₀ hh, le_div_iff₀ hlo, mul_comm d, mul_comm d, and_comm (a := v - u ≤ _)]
  constructor
  · rintro ⟨hd, h⟩
    simpa using (exists_ramp_iff (le_add_of_nonneg_right hd)).1 h
  · intro h
    have hd : 0 ≤ d := nonneg_of_mul_nonneg_right ((sub_nonneg.2 huv).trans h.2) hh
    exact ⟨hd, (exists_ramp_iff (le_add_of_nonneg_right hd)).2 (by simpa using h)⟩

theorem ramp_duration_fixed_iff (hlo : 0 < lo) (hhi : lo ≤ hi) (huv : u ≤ v) :
    {d | 0 ≤ d ∧ ∃ p : K → K, (slopeLaw id (fun _ => lo) fun _ => hi).Adm a (a + d) p ∧ p a = u ∧
      p (a + d) = v}.Subsingleton ↔ u = v ∨ lo = hi := by
  have hh := hlo.trans_le hhi
  have hle := div_le_div_of_nonneg_left (sub_nonneg.2 huv) hlo hhi
  rw [ramp_durations hlo hhi huv]
  constructor
  · intro h
    have e := h ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
    rw [div_eq_div_iff hh.ne' hlo.ne'] at e
    rcases mul_eq_mul_left_iff.1 e with e | e
    · exact .inr e
    · exact .inl (sub_eq_zero.1 e).symm
  · rintro (rfl | rfl) <;> simp

theorem exists_stages_iff (hlo : 0 < lo) {n : ℕ} {x : Fin (n + 1) → K} (hx : Monotone x) :
    (∃ t : Fin (n + 1) → K, t 0 = a ∧ t (Fin.last n) = c ∧ Monotone t ∧ ∀ i : Fin n, ∃ p : K → K,
      (slopeLaw id (fun _ => lo) fun _ => hi).Adm (t i.castSucc) (t i.succ) p ∧
        p (t i.castSucc) = x i.castSucc ∧ p (t i.succ) = x i.succ) ↔
      a ≤ c ∧ lo * (c - a) ≤ x (Fin.last n) - x 0 ∧ x (Fin.last n) - x 0 ≤ hi * (c - a) := by
  constructor
  · rintro ⟨t, rfl, rfl, ht, h⟩
    refine ⟨ht (Fin.zero_le _), ?_⟩
    have key (i : Fin (n + 1)) : lo * (t i - t 0) ≤ x i - x 0 ∧ x i - x 0 ≤ hi * (t i - t 0) := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have := (exists_ramp_iff (ht (Fin.castSucc_le_succ i))).1 (h i)
        constructor <;> linarith [this.1, this.2, ih.1, ih.2]
    exact key _
  · rintro ⟨hac, h1, h2⟩
    have hd := sub_nonneg.2 (hx (Fin.zero_le (Fin.last n)))
    -- the dates divide the span as the values divide their range
    let t (i : Fin (n + 1)) : K := a + (c - a) * ((x i - x 0) / (x (Fin.last n) - x 0))
    have hmono : Monotone t := fun i j hij => by
      have := div_le_div_of_nonneg_right (sub_le_sub_right (hx hij) (x 0)) hd
      have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 hac)
      simpa [t] using this
    refine ⟨t, by simp [t], ?_, hmono, fun i => (exists_ramp_iff (hmono (Fin.castSucc_le_succ i))).2 ?_⟩
    · rcases hd.eq_or_lt with h0 | h0
      · rw [← h0] at h1
        have : c - a ≤ 0 := nonpos_of_mul_nonpos_right h1 hlo
        simp [t, ← h0]
        linarith
      · simp [t, div_self h0.ne']
    · have e : t i.succ - t i.castSucc = (c - a) * ((x i.succ - x i.castSucc) / (x (Fin.last n) - x 0)) := by
        simp only [t]; ring
      have hi0 := sub_nonneg.2 (hx (Fin.castSucc_le_succ i))
      rw [e]
      rcases hd.eq_or_lt with h0 | h0
      · have h3 := hx (Fin.zero_le i.castSucc)
        have h4 := hx (Fin.le_last i.succ)
        have : x i.succ - x i.castSucc = 0 := by linarith
        simp [this]
      · have h3 := div_nonneg hi0 h0.le
        have h4 := mul_le_mul_of_nonneg_right h1 h3
        have h5 := mul_le_mul_of_nonneg_right h2 h3
        rw [mul_div_cancel₀ _ h0.ne', mul_assoc] at h4 h5
        exact ⟨h4, h5⟩

end Cascade.Histories.Time
