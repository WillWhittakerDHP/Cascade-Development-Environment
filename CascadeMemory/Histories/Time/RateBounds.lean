import CascadeMemory.Histories.Time.BoundedRates
import CascadeMemory.Histories.Time.RampDurations
import CascadeMemory.Histories.Time.SegmentedHistories

/-!
# Histories whose segments bound the rate of change of a quantity

Suppose that on every segment a quantity `q` with values in a metric space changes at most at the rate `ρ`
(`RateBound`).  Between any two visits of a history it changes by at most `ρ` times the time between them and the sum of
the jumps at the steps dated then (`Hist.dist_le_add_jumps`).  So a larger change than `ρ` allows shows that a step
between the two dates changed `q` (`Hist.exists_jump_of_lt`).

For a real level that stays in an interval `S`, at the rate `ρ` at most, and that no step changes, the bounds are exact.

* A history from `x` at `a` to `y` at `c` can be at `z` at `t`, for levels in `S` and `a ≤ t ≤ c`, exactly when
  `|z - x| ≤ ρ * (t - a)` and `|y - z| ≤ ρ * (c - t)` (`exists_hist_visits_iff`).
* Let `m` be the least level in `S`.  If `0 ≤ ρ`, the first level `x` shows that the level stays at `θ` or above exactly
  when `θ ≤ max m (x - ρ * (c - a))` (`floor_of_start_iff`).  If `|y - x| ≤ ρ * (c - a)`, the first level `x` and the
  last level `y` together show it exactly when `θ ≤ max m ((x + y - ρ * (c - a)) / 2)` (`floor_of_ends_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

section Bound
variable {V O E : Type*} [PseudoMetricSpace E] {D : SegmentLaw ℝ V} {Ev : O → V → V → Prop} {q : V → E} {ρ : ℝ}

/-- On every segment `q` changes at most at the rate `ρ`. -/
def RateBound (D : SegmentLaw ℝ V) (q : V → E) (ρ : ℝ) : Prop :=
  ∀ ⦃a b p⦄, D.L.Adm a b p → ∀ s t, a ≤ s → s ≤ t → t ≤ b → dist (q (p t)) (q (p s)) ≤ ρ * (t - s)

/-- The sum of the changes of `q` at the occurrences in `l` that are dated in `[s, t]`. -/
noncomputable def jumps (q : V → E) (l : List (Step ℝ O V)) (s t : ℝ) : ℝ :=
  ((l.filter fun σ => s ≤ σ.time ∧ σ.time ≤ t).map fun σ => dist (q σ.post) (q σ.pre)).sum

theorem jumps_cons (σ : Step ℝ O V) (l : List (Step ℝ O V)) (s t : ℝ) :
    jumps q (σ :: l) s t = (if s ≤ σ.time ∧ σ.time ≤ t then dist (q σ.post) (q σ.pre) else 0) + jumps q l s t := by
  by_cases h : s ≤ σ.time ∧ σ.time ≤ t <;> simp [jumps, h]

theorem jumps_nonneg (l : List (Step ℝ O V)) (s t : ℝ) : 0 ≤ jumps q l s t := by
  refine List.sum_nonneg fun d hd => ?_
  obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hd
  exact dist_nonneg

theorem jumps_anti {l : List (Step ℝ O V)} {s s' t : ℝ} (h : s ≤ s') : jumps q l s' t ≤ jumps q l s t := by
  induction l with
  | nil => exact le_rfl
  | cons σ l ih =>
    rw [jumps_cons, jumps_cons]
    refine add_le_add ?_ ih
    split_ifs with h1 h2 h2
    exacts [le_rfl, absurd ⟨h.trans h1.1, h1.2⟩ h2, dist_nonneg, le_rfl]

namespace Hist
variable {a c s t : ℝ} {x y v w : V}

theorem dist_le_add_jumps (hD : RateBound D q ρ) (h : Hist D Ev a c x y) (hst : s ≤ t) (hv : h.Visits s v)
    (hw : h.Visits t w) : dist (q w) (q v) ≤ ρ * (t - s) + jumps q h.stepList s t := by
  induction h generalizing s t v w with
  | done =>
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨rfl, rfl⟩ := hw
    simpa using jumps_nonneg (q := q) _ _ _
  | @seg a b c x y p hab hp hx rest ih =>
    have h0 := jumps_nonneg (q := q) rest.stepList s t
    rcases hv with ⟨h1, h2, rfl⟩ | hv <;> rcases hw with ⟨h3, h4, rfl⟩ | hw
    · exact (hD hp s t h1 hst h4).trans (le_add_of_nonneg_right h0)
    · have hbt := (rest.visits_time hw).1
      have h5 := ih hbt rest.visits_start hw
      have h6 := hD hp s b h1 h2 le_rfl
      have h7 := jumps_anti (q := q) (l := rest.stepList) (t := t) h2
      have h8 := dist_triangle (q w) (q (p b)) (q (p s))
      change _ ≤ _ + jumps q rest.stepList s t
      linarith
    · obtain rfl : s = b := (hst.trans h4).antisymm (rest.visits_time hv).1
      obtain rfl : s = t := hst.antisymm h4
      rw [dist_comm]
      exact ih le_rfl rest.visits_start hv
    · exact ih hst hv hw
  | @evt a c x z y o hE rest ih =>
    rw [stepList, jumps_cons]
    rcases hv with ⟨rfl, rfl⟩ | hv
    · rw [if_pos ⟨le_rfl, hst⟩]
      rcases hw with ⟨rfl, rfl⟩ | hw
      · rw [dist_self, sub_self, mul_zero, zero_add]
        exact add_nonneg dist_nonneg (jumps_nonneg _ _ _)
      · have h5 := ih hst rest.visits_start hw
        have h6 := dist_triangle (q w) (q z) (q v)
        change _ ≤ _ + (dist (q z) (q v) + _)
        linarith
    · rcases hw with ⟨rfl, rfl⟩ | hw
      · obtain rfl : s = t := hst.antisymm (rest.visits_time hv).1
        rw [if_pos ⟨le_rfl, le_rfl⟩]
        have h5 := ih le_rfl rest.visits_start hv
        have h6 := dist_triangle (q v) (q z) (q w)
        rw [dist_comm]
        change _ ≤ _ + (dist (q z) (q w) + _)
        linarith
      · refine (ih hst hv hw).trans (add_le_add_right (le_add_of_nonneg_left ?_) _)
        split_ifs
        exacts [dist_nonneg, le_rfl]

theorem exists_jump_of_lt (hD : RateBound D q ρ) (h : Hist D Ev a c x y) (hst : s ≤ t) (hv : h.Visits s v)
    (hw : h.Visits t w) (hlt : ρ * (t - s) < dist (q w) (q v)) :
    ∃ σ ∈ h.stepList, s ≤ σ.time ∧ σ.time ≤ t ∧ 0 < dist (q σ.post) (q σ.pre) := by
  by_contra! H
  have h0 : jumps q h.stepList s t = 0 := by
    refine List.sum_eq_zero fun d hd => ?_
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hd
    simp only [List.mem_filter, decide_eq_true_eq] at hσ
    exact (H σ hσ.1 hσ.2.1 hσ.2.2).antisymm dist_nonneg
  linarith [h.dist_le_add_jumps hD hst hv hw]

theorem dist_le_of_steps_keep (hD : RateBound D q ρ) (h : Hist D Ev a c x y)
    (hE : ∀ σ ∈ h.stepList, s ≤ σ.time → σ.time ≤ t → q σ.post = q σ.pre) (hst : s ≤ t) (hv : h.Visits s v)
    (hw : h.Visits t w) : dist (q w) (q v) ≤ ρ * (t - s) := by
  by_contra! hlt
  obtain ⟨σ, hσ, h1, h2, h3⟩ := h.exists_jump_of_lt hD hst hv hw hlt
  exact h3.ne' (by rw [hE σ hσ h1 h2, dist_self])

end Hist

end Bound

/-! ## A level that moves at most at a given rate -/

section Level
variable {O : Type*} {S : Set ℝ} {ρ : ℝ} {Ev : O → ℝ → ℝ → Prop} {a c m t x y z θ : ℝ}

/-- The level stays in `S` and changes at most at the rate `ρ`. -/
noncomputable def rateLaw (S : Set ℝ) (ρ : ℝ) : SegmentLaw ℝ ℝ :=
  .ofFormed (· ∈ S) (rateAtMost ρ) fun a x _ => slopeLaw_instant id (-ρ) ρ a x

theorem rateBound_rateLaw : RateBound (rateLaw S ρ) (id : ℝ → ℝ) ρ := fun _ _ _ hp s t h1 h2 h3 =>
  rate_adm_iff.1 hp.2 s ⟨h1, h2.trans h3⟩ t ⟨h1.trans h2, h3⟩ h2

theorem exists_segment (hS : S.OrdConnected) (hx : x ∈ S) (hy : y ∈ S) (hac : a ≤ c) (h : |y - x| ≤ ρ * (c - a)) :
    ∃ p, (rateLaw S ρ).L.Adm a c p ∧ p a = x ∧ p c = y ∧
      ∀ t, a < t → t < c → ∃ r, 0 < r ∧ r < 1 ∧ p t = x + r * (y - x) := by
  obtain ⟨p, ha, hc, hl, hp⟩ := exists_line (u := x) (v := y) hac fun e => by
    rw [e, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at h; exact h.symm
  refine ⟨p, ⟨fun t h1 h2 => ?_, hp _ _ (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2⟩, ha, hc, hl⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact ha ▸ hx
  rcases h2.eq_or_lt with rfl | h2
  · exact hc ▸ hy
  obtain ⟨r, h3, h4, e⟩ := hl t h1 h2
  rw [e]
  refine hS.uIcc_subset hx hy ?_
  rcases le_total x y with hxy | hxy
  · rw [uIcc_of_le hxy]
    constructor <;> nlinarith
  · rw [uIcc_of_ge hxy]
    constructor <;> nlinarith

theorem exists_hist_visits_iff (hS : S.OrdConnected) (hE : ∀ o x z, Ev o x z → x ∈ S ∧ z = x) :
    (∃ h : Hist (rateLaw S ρ) Ev a c x y, h.Visits t z) ↔
      (a ≤ t ∧ t ≤ c) ∧ (x ∈ S ∧ z ∈ S ∧ y ∈ S) ∧ |z - x| ≤ ρ * (t - a) ∧ |y - z| ≤ ρ * (c - t) := by
  constructor
  · rintro ⟨h, hz⟩
    have ht := h.visits_time hz
    have form {s v} (hv : h.Visits s v) : v ∈ S := h.visits_formed (fun o x z h => (hE o x z h).1) hv
    have keep : ∀ σ ∈ h.stepList, σ.post = σ.pre := fun σ hσ => (hE _ _ _ (h.stepList_ev hσ)).2
    exact ⟨ht, ⟨form h.visits_start, form hz, form h.visits_stop⟩,
      h.dist_le_of_steps_keep rateBound_rateLaw (fun σ hσ _ _ => keep σ hσ) ht.1 h.visits_start hz,
      h.dist_le_of_steps_keep rateBound_rateLaw (fun σ hσ _ _ => keep σ hσ) ht.2 hz h.visits_stop⟩
  · rintro ⟨⟨h1, h2⟩, ⟨hx, hz, hy⟩, h3, h4⟩
    obtain ⟨p, hp, hpa, rfl, -⟩ := exists_segment hS hx hz h1 h3
    obtain ⟨r, hr, hra, rfl, -⟩ := exists_segment hS hz hy h2 h4
    exact ⟨.seg p h1 hp hpa (.seg r h2 hr hra (.done c _ hy)), .inl ⟨h1, le_rfl, rfl⟩⟩

theorem floor_of_start_iff (hS : S.OrdConnected) (hm : IsLeast S m) (hE : ∀ o x z, Ev o x z → x ∈ S ∧ z = x)
    (hx : x ∈ S) (hac : a ≤ c) (hρ : 0 ≤ ρ) :
    (∀ (y : ℝ) (h : Hist (rateLaw S ρ) Ev a c x y) (t z : ℝ), h.Visits t z → θ ≤ z) ↔
      θ ≤ max m (x - ρ * (c - a)) := by
  have h0 : 0 ≤ ρ * (c - a) := mul_nonneg hρ (sub_nonneg.2 hac)
  constructor
  · intro H
    have hle : max m (x - ρ * (c - a)) ≤ x := max_le (hm.2 hx) (by linarith)
    have hz : max m (x - ρ * (c - a)) ∈ S := hS.out hm.1 hx ⟨le_max_left _ _, hle⟩
    obtain ⟨h, hv⟩ := (exists_hist_visits_iff (Ev := Ev) (ρ := ρ) (a := a) (t := c) hS hE).2
      ⟨⟨hac, le_rfl⟩, ⟨hx, hz, hz⟩, by
        rw [abs_of_nonpos (sub_nonpos.2 hle)]; linarith [le_max_right m (x - ρ * (c - a))], by simp⟩
    exact H _ h _ _ hv
  · intro hθ y h t z hv
    obtain ⟨⟨-, h2⟩, ⟨-, hz, -⟩, h3, -⟩ := (exists_hist_visits_iff hS hE).1 ⟨h, hv⟩
    have h4 : ρ * (t - a) ≤ ρ * (c - a) := mul_le_mul_of_nonneg_left (by linarith) hρ
    exact hθ.trans (max_le (hm.2 hz) (by linarith [(abs_le.1 h3).1]))

theorem floor_of_ends_iff (hS : S.OrdConnected) (hm : IsLeast S m) (hE : ∀ o x z, Ev o x z → x ∈ S ∧ z = x)
    (hx : x ∈ S) (hy : y ∈ S) (hac : a ≤ c) (hxy : |y - x| ≤ ρ * (c - a)) :
    (∀ (h : Hist (rateLaw S ρ) Ev a c x y) (t z : ℝ), h.Visits t z → θ ≤ z) ↔
      θ ≤ max m ((x + y - ρ * (c - a)) / 2) := by
  have hd := abs_le.1 hxy
  constructor
  · intro H
    set z := max m ((x + y - ρ * (c - a)) / 2) with hz
    have hzx : z ≤ x := max_le (hm.2 hx) (by linarith)
    have hzy : z ≤ y := max_le (hm.2 hy) (by linarith)
    have hzl : (x + y - ρ * (c - a)) / 2 ≤ z := le_max_right _ _
    have hzS : z ∈ S := hS.out hm.1 hx ⟨le_max_left _ _, hzx⟩
    obtain ⟨t, h1, h2, h3, h4⟩ : ∃ t, a ≤ t ∧ t ≤ c ∧ x - z ≤ ρ * (t - a) ∧ y - z ≤ ρ * (c - t) := by
      rcases le_or_gt ρ 0 with hρ | hρ
      · have : ρ * (c - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ (sub_nonneg.2 hac)
        exact ⟨a, le_rfl, hac, by rw [sub_self, mul_zero]; linarith, by linarith⟩
      · have e : ρ * ((x - z) / ρ) = x - z := mul_div_cancel₀ _ hρ.ne'
        refine ⟨a + (x - z) / ρ, le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hzx) hρ.le), ?_, ?_, ?_⟩
        · have : (x - z) / ρ ≤ c - a := (div_le_iff₀' hρ).2 (by linarith)
          linarith
        · rw [add_sub_cancel_left, e]
        · rw [show c - (a + (x - z) / ρ) = c - a - (x - z) / ρ by ring, mul_sub, e]
          linarith
    obtain ⟨h, hv⟩ := (exists_hist_visits_iff (Ev := Ev) hS hE).2 ⟨⟨h1, h2⟩, ⟨hx, hzS, hy⟩,
      by rwa [abs_of_nonpos (sub_nonpos.2 hzx), neg_sub], by rwa [abs_of_nonneg (sub_nonneg.2 hzy)]⟩
    exact H h t z hv
  · intro hθ h t z hv
    obtain ⟨-, ⟨-, hz, -⟩, h3, h4⟩ := (exists_hist_visits_iff hS hE).1 ⟨h, hv⟩
    exact hθ.trans (max_le (hm.2 hz) (by linarith [(abs_le.1 h3).1, (abs_le.1 h4).2]))

end Level

end Cascade.Histories.Time
