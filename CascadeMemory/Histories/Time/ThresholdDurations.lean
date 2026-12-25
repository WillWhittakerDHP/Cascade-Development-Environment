import CascadeMemory.Histories.Time.RateBounds
import CascadeMemory.Histories.Time.TimeInConditions

/-!
# How long a level can stay at a threshold or above it, between two readings

A real level changes at most at the rate `ρ > 0`, is not changed by any step, and is `x` at `a` and `y` at `c`, with
`|y - x| ≤ ρ * (c - a)`.

* The times that it can spend at `θ` or above are exactly those of one closed interval (`exists_timeIn_ge_iff`).  The
  two readings fix this time exactly when `ρ * (c - a) ≤ |x - θ| + |y - θ|` (`timeIn_ge_fixed_iff`).
* At a date strictly between `a` and `c` the readings fix the level exactly when `|y - x| = ρ * (c - a)`
  (`level_fixed_iff`).
* The level can reach `θ` exactly when `θ ≤ (x + y + ρ * (c - a)) / 2` (`exists_reaches_iff`).

Without a bound on the rate, the levels that never rise and pass from `x ≥ θ` to `y < θ` spend at `θ` or above any time
from `0` to `c - a` (`antitone_timeAbove_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

variable {O : Type*} {Ev : O → ℝ → ℝ → Prop} {ρ a c d t x y θ : ℝ}

/-! ## Straight pieces -/

private theorem exists_above (hac : a ≤ c) (h : |y - x| ≤ ρ * (c - a)) (hx : θ ≤ x) (hy : θ ≤ y) :
    ∃ h : Hist (rateLaw univ ρ) Ev a c x y, h.TimeIn (θ ≤ ·) a c (c - a) := by
  obtain ⟨p, hp, hpa, rfl, hl⟩ := exists_segment ordConnected_univ trivial trivial hac h
  refine ⟨.seg p hac hp hpa (.done c _ trivial), .full hac fun t h1 h2 => ⟨p t, .inl ⟨h1.le, h2.le, rfl⟩, ?_⟩⟩
  obtain ⟨r, h3, h4, e⟩ := hl t h1 h2
  rw [e]
  nlinarith

private theorem exists_below (hac : a ≤ c) (h : |y - x| ≤ ρ * (c - a)) (hx : x ≤ θ) (hy : y ≤ θ)
    (hxy : x < θ ∨ y < θ) : ∃ h : Hist (rateLaw univ ρ) Ev a c x y, h.TimeIn (θ ≤ ·) a c 0 := by
  obtain ⟨p, hp, hpa, rfl, hl⟩ := exists_segment ordConnected_univ trivial trivial hac h
  refine ⟨.seg p hac hp hpa (.done c _ trivial), .empty hac fun t h1 h2 ht => ?_⟩
  obtain ⟨r, h3, h4, e⟩ := hl t h1 h2
  have := (Hist.mem_timesAny_seg_head h1 h2).1 ht
  rw [e] at this
  rcases hxy with h | h <;> nlinarith

private theorem exists_append {b d₁ d₂ z : ℝ} (h₁ : ∃ h : Hist (rateLaw univ ρ) Ev a b x z, h.TimeIn (θ ≤ ·) a b d₁)
    (h₂ : ∃ h : Hist (rateLaw univ ρ) Ev b c z y, h.TimeIn (θ ≤ ·) b c d₂) :
    ∃ h : Hist (rateLaw univ ρ) Ev a c x y, h.TimeIn (θ ≤ ·) a c (d₁ + d₂) :=
  let ⟨h, hd⟩ := h₁
  let ⟨h', hd'⟩ := h₂
  ⟨h.append h', h.timeIn_append h' hd hd'⟩

/-! ## The possible durations -/

theorem exists_timeIn_ge_iff (hρ : 0 < ρ) (hE : ∀ o x z, Ev o x z → z = x) (hac : a ≤ c)
    (hxy : |y - x| ≤ ρ * (c - a)) :
    (∃ h : Hist (rateLaw univ ρ) Ev a c x y, h.TimeIn (θ ≤ ·) a c d) ↔
      min (c - a) (max 0 (x - θ) / ρ + max 0 (y - θ) / ρ) ≤ d ∧
        d ≤ max 0 (c - a - (max 0 (θ - x) / ρ + max 0 (θ - y) / ρ)) := by
  have cancel (u : ℝ) : ρ * (u / ρ) = u := mul_div_cancel₀ _ hρ.ne'
  constructor
  · rintro ⟨h, hd⟩
    have hb {t z : ℝ} (hv : h.Visits t z) : |z - x| ≤ ρ * (t - a) ∧ |y - z| ≤ ρ * (c - t) :=
      ((exists_hist_visits_iff (Ev := Ev) ordConnected_univ fun o x z h => ⟨trivial, hE o x z h⟩).1 ⟨h, hv⟩).2.2
    have early {u t : ℝ} (h1 : a < t) (h2 : t < a + max 0 u / ρ) : ρ * (t - a) < u := by
      rcases le_total u 0 with hu | hu
      · rw [max_eq_left hu, zero_div] at h2; linarith
      · rw [max_eq_right hu] at h2
        have : ρ * (t - a) < ρ * (u / ρ) := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.2 h2) hρ
        rwa [cancel] at this
    have late {u t : ℝ} (h1 : t < c) (h2 : c - max 0 u / ρ < t) : ρ * (c - t) < u := by
      rcases le_total u 0 with hu | hu
      · rw [max_eq_left hu, zero_div] at h2; linarith
      · rw [max_eq_right hu] at h2
        have : ρ * (c - t) < ρ * (u / ρ) := mul_lt_mul_of_pos_left (sub_lt_comm.1 h2) hρ
        rwa [cancel] at this
    have pos (u : ℝ) : 0 ≤ max 0 u / ρ := div_nonneg (le_max_left _ _) hρ.le
    have mem {t : ℝ} (h1 : a < t) (h2 : t < c) (h3 : t < a + max 0 (x - θ) / ρ ∨ c - max 0 (y - θ) / ρ < t) :
        t ∈ h.timesAny (θ ≤ ·) := by
      obtain ⟨z, hz⟩ := h.visits_exists h1.le h2.le
      refine ⟨z, hz, show θ ≤ z from ?_⟩
      rcases h3 with h3 | h3
      · linarith [early h1 h3, (abs_le.1 (hb hz).1).1]
      · linarith [late h2 h3, (abs_le.1 (hb hz).2).2]
    have notMem {t : ℝ} (h1 : a < t) (h2 : t < c) (h3 : t < a + max 0 (θ - x) / ρ ∨ c - max 0 (θ - y) / ρ < t) :
        t ∉ h.timesAny (θ ≤ ·) := by
      rintro ⟨z, hz, hθ : θ ≤ z⟩
      rcases h3 with h3 | h3
      · linarith [early h1 h3, (abs_le.1 (hb hz).1).2]
      · linarith [late h2 h3, (abs_le.1 (hb hz).2).1]
    constructor
    · have hu := pos (x - θ)
      have hv := pos (y - θ)
      rcases lt_or_ge (c - max 0 (y - θ) / ρ) (a + max 0 (x - θ) / ρ) with hm | hm
      · exact (min_le_left _ _).trans (hd.eq_span_of_full fun t h1 h2 => mem h1 h2 <|
          (lt_or_ge t _).imp_right fun h => hm.trans_le h).ge
      · obtain ⟨d₁, d', k₁, k', rfl⟩ := hd.split (le_add_of_nonneg_right hu) (hm.trans (sub_le_self _ hv))
        obtain ⟨d₂, d₃, k₂, k₃, rfl⟩ := k'.split hm (sub_le_self _ hv)
        have e₁ := k₁.eq_span_of_full fun t h1 h2 => mem h1 (by linarith) (.inl h2)
        have e₃ := k₃.eq_span_of_full fun t h1 h2 => mem (by linarith) h2 (.inr h1)
        exact (min_le_right _ _).trans (by linarith [k₂.nonneg])
    · have hu := pos (θ - x)
      have hv := pos (θ - y)
      rcases lt_or_ge (c - max 0 (θ - y) / ρ) (a + max 0 (θ - x) / ρ) with hm | hm
      · exact (hd.eq_zero_of_empty fun t h1 h2 => notMem h1 h2 <|
          (lt_or_ge t _).imp_right fun h => hm.trans_le h).le.trans (le_max_left _ _)
      · obtain ⟨d₁, d', k₁, k', rfl⟩ := hd.split (le_add_of_nonneg_right hu) (hm.trans (sub_le_self _ hv))
        obtain ⟨d₂, d₃, k₂, k₃, rfl⟩ := k'.split hm (sub_le_self _ hv)
        have e₁ := k₁.eq_zero_of_empty fun t h1 h2 => notMem h1 (by linarith) (.inl h2)
        have e₃ := k₃.eq_zero_of_empty fun t h1 h2 => notMem (by linarith) h2 (.inr h1)
        exact le_trans (by linarith [k₂.le_span]) (le_max_right _ _)
  · rintro ⟨h1, h2⟩
    have hab := abs_le.1 hxy
    rcases le_or_gt θ x with hx | hx <;> rcases le_or_gt θ y with hy | hy
    · rw [max_eq_right (sub_nonneg.2 hx), max_eq_right (sub_nonneg.2 hy)] at h1
      rw [max_eq_left (sub_nonpos.2 hx), max_eq_left (sub_nonpos.2 hy), zero_div, add_zero, sub_zero,
        max_eq_right (sub_nonneg.2 hac)] at h2
      rcases h2.eq_or_lt with rfl | h2
      · exact exists_above hac hxy hx hy
      replace h1 := (min_le_iff.1 h1).resolve_left h2.not_ge
      have hu : 0 ≤ (x - θ) / ρ := div_nonneg (sub_nonneg.2 hx) hρ.le
      have hv : 0 ≤ (y - θ) / ρ := div_nonneg (sub_nonneg.2 hy) hρ.le
      set g := c - a - d with hg
      have hg0 : 0 < g := sub_pos.2 h2
      set s := a + (d - (y - θ) / ρ) with hs
      have hsa : (x - θ) / ρ ≤ s - a := by linarith
      have hcs : c - (s + g / 2 + g / 2) = (y - θ) / ρ := by linarith
      have k₁ := exists_above (Ev := Ev) (ρ := ρ) (θ := θ) (a := a) (c := s) (x := x) (y := θ) (by linarith) (by
        rw [abs_of_nonpos (by linarith), neg_sub, ← cancel (x - θ)]
        exact mul_le_mul_of_nonneg_left hsa hρ.le) hx le_rfl
      have hneg : 0 < ρ * (g / 2) := by positivity
      have k₂ := exists_below (Ev := Ev) (ρ := ρ) (θ := θ) (a := s) (c := s + g / 2) (x := θ) (y := θ - ρ * (g / 2))
        (by linarith) (by rw [abs_of_nonpos (by linarith)]; ring_nf; rfl) le_rfl (by linarith) (.inr (by linarith))
      have k₃ := exists_below (Ev := Ev) (ρ := ρ) (θ := θ) (a := s + g / 2) (c := s + g / 2 + g / 2)
        (x := θ - ρ * (g / 2)) (y := θ) (by linarith) (by rw [abs_of_nonneg (by linarith)]; ring_nf; rfl)
        (by linarith) le_rfl (.inl (by linarith))
      have k₄ := exists_above (Ev := Ev) (ρ := ρ) (θ := θ) (a := s + g / 2 + g / 2) (c := c) (x := θ) (y := y)
        (by linarith) (by rw [hcs, cancel, abs_of_nonneg (by linarith)]) le_rfl hy
      obtain ⟨h, hh⟩ := exists_append k₁ (exists_append k₂ (exists_append k₃ k₄))
      exact ⟨h, hh.of_eq (by rw [hcs, hs]; ring)⟩
    · rw [max_eq_right (sub_nonneg.2 hx), max_eq_left (sub_nonpos.2 hy.le), zero_div, add_zero] at h1
      rw [max_eq_left (sub_nonpos.2 hx), max_eq_right (sub_nonneg.2 hy.le), zero_div, zero_add] at h2
      have e1 : (x - θ) / ρ ≤ c - a := (div_le_iff₀' hρ).2 (by linarith)
      have e2 : (θ - y) / ρ ≤ c - a := (div_le_iff₀' hρ).2 (by linarith)
      rw [min_eq_right e1] at h1
      rw [max_eq_right (sub_nonneg.2 e2)] at h2
      have hd0 : 0 ≤ d := (div_nonneg (sub_nonneg.2 hx) hρ.le).trans h1
      have hv : 0 ≤ (θ - y) / ρ := div_nonneg (sub_nonneg.2 hy.le) hρ.le
      obtain ⟨h, hh⟩ := exists_append
        (exists_above (Ev := Ev) (ρ := ρ) (θ := θ) (a := a) (c := a + d) (x := x) (y := θ) (by linarith) (by
          rw [abs_of_nonpos (by linarith), add_sub_cancel_left, neg_sub]; exact (div_le_iff₀' hρ).1 h1) hx le_rfl)
        (exists_below (Ev := Ev) (ρ := ρ) (θ := θ) (a := a + d) (c := c) (x := θ) (y := y) (by linarith) (by
          rw [abs_of_nonpos (by linarith), neg_sub]; exact (div_le_iff₀' hρ).1 (by linarith)) le_rfl hy.le (.inr hy))
      exact ⟨h, hh.of_eq (by ring)⟩
    · rw [max_eq_left (sub_nonpos.2 hx.le), max_eq_right (sub_nonneg.2 hy), zero_div, zero_add] at h1
      rw [max_eq_right (sub_nonneg.2 hx.le), max_eq_left (sub_nonpos.2 hy), zero_div, add_zero] at h2
      have e1 : (y - θ) / ρ ≤ c - a := (div_le_iff₀' hρ).2 (by linarith)
      have e2 : (θ - x) / ρ ≤ c - a := (div_le_iff₀' hρ).2 (by linarith)
      rw [min_eq_right e1] at h1
      rw [max_eq_right (sub_nonneg.2 e2)] at h2
      have hd0 : 0 ≤ d := (div_nonneg (sub_nonneg.2 hy) hρ.le).trans h1
      have hv : 0 ≤ (θ - x) / ρ := div_nonneg (sub_nonneg.2 hx.le) hρ.le
      obtain ⟨h, hh⟩ := exists_append
        (exists_below (Ev := Ev) (ρ := ρ) (θ := θ) (a := a) (c := c - d) (x := x) (y := θ) (by linarith) (by
          rw [abs_of_nonneg (by linarith)]; exact (div_le_iff₀' hρ).1 (by linarith)) hx.le le_rfl (.inl hx))
        (exists_above (Ev := Ev) (ρ := ρ) (θ := θ) (a := c - d) (c := c) (x := θ) (y := y) (by linarith) (by
          rw [abs_of_nonneg (by linarith), sub_sub_cancel]; exact (div_le_iff₀' hρ).1 h1) le_rfl hy)
      exact ⟨h, hh.of_eq (by ring)⟩
    · rw [max_eq_left (sub_nonpos.2 hx.le), max_eq_left (sub_nonpos.2 hy.le), zero_div, add_zero,
        min_eq_right (sub_nonneg.2 hac)] at h1
      rw [max_eq_right (sub_nonneg.2 hx.le), max_eq_right (sub_nonneg.2 hy.le)] at h2
      rcases h1.eq_or_lt with rfl | h1
      · exact exists_below hac hxy hx.le hy.le (.inl hx)
      replace h2 := (le_max_iff.1 h2).resolve_left h1.not_ge
      have hu : 0 ≤ (θ - x) / ρ := div_nonneg (sub_nonneg.2 hx.le) hρ.le
      have hv : 0 ≤ (θ - y) / ρ := div_nonneg (sub_nonneg.2 hy.le) hρ.le
      set s := c - (θ - y) / ρ - d with hs
      obtain ⟨h, hh⟩ := exists_append
        (exists_below (Ev := Ev) (ρ := ρ) (θ := θ) (a := a) (c := s) (x := x) (y := θ) (by linarith) (by
          rw [abs_of_nonneg (by linarith)]; exact (div_le_iff₀' hρ).1 (by linarith)) hx.le le_rfl (.inl hx))
        (exists_append
          (exists_above (Ev := Ev) (ρ := ρ) (θ := θ) (a := s) (c := s + d) (x := θ) (y := θ) (by linarith)
            (by rw [sub_self, abs_zero, add_sub_cancel_left]; positivity) le_rfl le_rfl)
          (exists_below (Ev := Ev) (ρ := ρ) (θ := θ) (a := s + d) (c := c) (x := θ) (y := y) (by linarith) (by
            rw [abs_of_nonpos (by linarith), neg_sub]; exact (div_le_iff₀' hρ).1 (by linarith)) le_rfl hy.le (.inr hy)))
      exact ⟨h, hh.of_eq (by ring)⟩

theorem timeIn_ge_fixed_iff (hρ : 0 < ρ) (hE : ∀ o x z, Ev o x z → z = x) (hac : a ≤ c)
    (hxy : |y - x| ≤ ρ * (c - a)) :
    (∀ (h h' : Hist (rateLaw univ ρ) Ev a c x y) (d d' : ℝ), h.TimeIn (θ ≤ ·) a c d → h'.TimeIn (θ ≤ ·) a c d' →
      d = d') ↔ ρ * (c - a) ≤ |x - θ| + |y - θ| := by
  have key : min (c - a) (max 0 (x - θ) / ρ + max 0 (y - θ) / ρ) ≤
      max 0 (c - a - (max 0 (θ - x) / ρ + max 0 (θ - y) / ρ)) ∧
      (max 0 (c - a - (max 0 (θ - x) / ρ + max 0 (θ - y) / ρ)) ≤
        min (c - a) (max 0 (x - θ) / ρ + max 0 (y - θ) / ρ) ↔ ρ * (c - a) ≤ |x - θ| + |y - θ|) := by
    have hab := abs_le.1 hxy
    have hT := sub_nonneg.2 hac
    obtain ⟨T, eT⟩ : ∃ T, ρ * (c - a) = T := ⟨_, rfl⟩
    have e : c - a = T / ρ := by rw [← eT, mul_div_cancel_left₀ _ hρ.ne']
    have hT' : 0 ≤ T := eT ▸ mul_nonneg hρ.le hT
    rw [eT] at hab ⊢
    have m0 (u : ℝ) : max 0 (u / ρ) = max 0 u / ρ := by rw [← max_div_div_right hρ.le, zero_div]
    rw [e, ← add_div, ← add_div, ← sub_div, min_div_div_right hρ.le, m0, div_le_div_iff_of_pos_right hρ,
      div_le_div_iff_of_pos_right hρ]
    rcases le_total θ x with hx | hx <;> rcases le_total θ y with hy | hy <;>
      simp only [hx, hy, max_eq_left, max_eq_right, sub_nonneg, sub_nonpos, abs_of_nonneg, abs_of_nonpos, neg_sub] <;>
      exact ⟨by simp only [le_max_iff, min_le_iff]; grind, by simp only [max_le_iff, le_min_iff]; grind⟩
  constructor
  · intro H
    obtain ⟨h, hd⟩ := (exists_timeIn_ge_iff (Ev := Ev) (θ := θ) hρ hE hac hxy).2 ⟨le_rfl, key.1⟩
    obtain ⟨h', hd'⟩ := (exists_timeIn_ge_iff (Ev := Ev) (θ := θ) hρ hE hac hxy).2 ⟨key.1, le_rfl⟩
    exact key.2.1 (H h h' _ _ hd hd').ge
  · intro H h h' d d' hd hd'
    have h1 := (exists_timeIn_ge_iff hρ hE hac hxy).1 ⟨h, hd⟩
    have h2 := (exists_timeIn_ge_iff hρ hE hac hxy).1 ⟨h', hd'⟩
    exact le_antisymm (h1.2.trans ((key.2.2 H).trans h2.1)) (h2.2.trans ((key.2.2 H).trans h1.1))

/-! ## The level at a date, and the levels reached -/

theorem level_fixed_iff (hρ : 0 < ρ) (hE : ∀ o x z, Ev o x z → z = x) (h1 : a < t) (h2 : t < c)
    (hxy : |y - x| ≤ ρ * (c - a)) :
    (∀ (h h' : Hist (rateLaw univ ρ) Ev a c x y) (z z' : ℝ), h.Visits t z → h'.Visits t z' → z = z') ↔
      |y - x| = ρ * (c - a) := by
  have key {z : ℝ} := exists_hist_visits_iff (Ev := Ev) (ρ := ρ) (a := a) (c := c) (t := t) (x := x) (y := y) (z := z)
    ordConnected_univ fun o x z h => ⟨trivial, hE o x z h⟩
  have p1 : 0 < ρ * (t - a) := mul_pos hρ (sub_pos.2 h1)
  have p2 : 0 < ρ * (c - t) := mul_pos hρ (sub_pos.2 h2)
  have e : ρ * (c - a) = ρ * (t - a) + ρ * (c - t) := by ring
  have hab := abs_le.1 hxy
  constructor
  · intro H
    by_contra hne
    have hlt := abs_lt.1 (hxy.lt_of_ne hne)
    have k1 : max (x - ρ * (t - a)) (y - ρ * (c - t)) < min (x + ρ * (t - a)) (y + ρ * (c - t)) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hlt.1, hlt.2]
    have k {z : ℝ} (h : z ∈ Icc (max (x - ρ * (t - a)) (y - ρ * (c - t))) (min (x + ρ * (t - a)) (y + ρ * (c - t)))) :
        ∃ h : Hist (rateLaw univ ρ) Ev a c x y, h.Visits t z := by
      obtain ⟨h3, h4⟩ := h
      rw [max_le_iff] at h3
      rw [le_min_iff] at h4
      refine key.2 ⟨⟨h1.le, h2.le⟩, ⟨trivial, trivial, trivial⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
        linarith [h3.1, h3.2, h4.1, h4.2]
    obtain ⟨h, hv⟩ := k (left_mem_Icc.2 k1.le)
    obtain ⟨h', hv'⟩ := k (right_mem_Icc.2 k1.le)
    exact k1.ne (H h h' _ _ hv hv')
  · intro H h h' z z' hv hv'
    obtain ⟨-, -, k1, k2⟩ := key.1 ⟨h, hv⟩
    obtain ⟨-, -, k3, k4⟩ := key.1 ⟨h', hv'⟩
    rw [abs_le] at k1 k2 k3 k4
    rcases abs_cases (y - x) with h | h <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]

theorem exists_reaches_iff (hρ : 0 < ρ) (hE : ∀ o x z, Ev o x z → z = x)
    (hxy : |y - x| ≤ ρ * (c - a)) :
    (∃ (h : Hist (rateLaw univ ρ) Ev a c x y) (t z : ℝ), h.Visits t z ∧ θ ≤ z) ↔
      θ ≤ (x + y + ρ * (c - a)) / 2 := by
  have key {t z : ℝ} := exists_hist_visits_iff (Ev := Ev) (ρ := ρ) (a := a) (c := c) (t := t) (x := x) (y := y)
    (z := z) ordConnected_univ fun o x z h => ⟨trivial, hE o x z h⟩
  constructor
  · rintro ⟨h, t, z, hv, hz⟩
    obtain ⟨-, -, k1, k2⟩ := key.1 ⟨h, hv⟩
    linarith [(abs_le.1 k1).2, (abs_le.1 k2).1]
  · intro hθ
    have hab := abs_le.1 hxy
    set u := (y - x + ρ * (c - a)) / 2 with hu
    have e : ρ * (u / ρ) = u := mul_div_cancel₀ _ hρ.ne'
    have h3 : 0 ≤ u / ρ := div_nonneg (by linarith) hρ.le
    have h4 : u / ρ ≤ c - a := (div_le_iff₀' hρ).2 (by linarith)
    obtain ⟨h, hv⟩ := (key (t := a + u / ρ) (z := (x + y + ρ * (c - a)) / 2)).2 ⟨⟨by linarith, by linarith⟩,
      ⟨trivial, trivial, trivial⟩, by
        rw [add_sub_cancel_left, e, abs_of_nonneg (by linarith)]; linarith, by
        rw [show ρ * (c - (a + u / ρ)) = ρ * (c - a) - ρ * (u / ρ) by ring, e, abs_of_nonpos (by linarith)]
        linarith⟩
    exact ⟨h, _, _, hv, hθ⟩

/-! ## No bound on the rate -/

theorem antitone_timeAbove_iff (hac : a < c) (hx : θ ≤ x) (hy : y < θ) :
    (∃ p : ℝ → ℝ, AntitoneOn p (Icc a c) ∧ p a = x ∧ p c = y ∧ Dur {t | θ ≤ p t} a c d) ↔ 0 ≤ d ∧ d ≤ c - a := by
  refine ⟨fun ⟨p, _, _, _, h⟩ => ⟨h.nonneg, h.le_span⟩, fun ⟨h1, h2⟩ => ?_⟩
  refine ⟨fun t => if t = a ∨ t < a + d then x else y, fun s hs t ht hst => ?_, by simp, ?_, ?_⟩
  · beta_reduce
    split_ifs with h3 h4 h4
    · exact le_rfl
    · exact absurd (h3.imp (fun h => (hst.trans h.le).antisymm hs.1) hst.trans_lt) h4
    · linarith
    · exact le_rfl
  · beta_reduce
    rw [if_neg]
    rintro (h | h) <;> linarith
  · refine ((Dur.full (by linarith : a ≤ a + d) fun t _ h => ?_).cat
      (Dur.empty (by linarith : a + d ≤ c) fun t h _ ht => ?_)).of_eq (by ring)
    · simpa [h] using hx
    · have : ¬ (t = a ∨ t < a + d) := by rintro (h | h) <;> linarith
      simp only [mem_setOf_eq, if_neg this] at ht
      linarith

end Cascade.Histories.Time
