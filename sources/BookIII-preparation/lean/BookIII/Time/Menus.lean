import BookIII.Time.Rate
import Cascade.Agreement

/-!
# BookIII.Time.Menus — what a threshold-duration menu can and cannot settle (draft 21.2)

A *menu* is a set `M` of thresholds; the menu record of a history is `θ ↦` (time at level at least `θ`), read
on `M`.  The draft's Proposition 21.2 was supported by a table of twelve sampled thresholds.  Here every
statement is for ALL real thresholds.

General (any set of times, real time):
* `Dur.translate`, `Dur.reflect`: duration is invariant under translation and under time reversal.
* `Dur.exchange`: and under exchanging two pieces of the window.  So no record of durations over a window can
  settle a question that such a rearrangement changes.

The basin:
* `steady_menu`, `dip_menu`, `peak_menu`: the three records in closed form, for every threshold.
* **21.2(a)** `menu_steady_eq_dip_iff`, `menu_separates_iff`: a menu tells `steadyOpen` from `dip` exactly when
  it meets `(6, 10]`.  `sampled_menu_blind`: a sampled menu that misses that interval is blind to a difference
  of `2` at threshold `8`.
* **21.2(b)** `dip_peak_same_time`: `dip` and `peak` spend the same time in EVERY condition on the present over
  the window — not only above every threshold; `menu_dip_eq_peak`.  They are separated by an at-time question
  (`startLevel_separates`, `level_at_two_separates`), by a joint question (`joint_separates`: time at level at
  least `8` together with `dip` is `2` against `0`) and by the same threshold on a sub-window
  (`subwindow_separates`).  `startLevel_field_on_menu`: the start level has field `{10, 6}` on the fibre of the
  full menu record.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Time

open ASIMath ASIMath.Inquiry ASIMath.Duration Cascade.Answer Cascade.Family

/-! ## Rearrangements of time preserve duration -/

/-- **Translation.** -/
theorem Dur.translate {S : Set ℝ} {s e d : ℝ} (h : Dur S s e d) (τ : ℝ) :
    Dur {t | t - τ ∈ S} (s + τ) (e + τ) d := by
  induction h with
  | @full s e hse hS =>
    exact (Dur.full (S := {t | t - τ ∈ S}) (by linarith) fun t h1 h2 =>
      hS (t - τ) (by linarith) (by linarith)).of_eq (by ring)
  | @empty s e hse hS =>
    exact Dur.empty (S := {t | t - τ ∈ S}) (by linarith) fun t h1 h2 ht =>
      hS (t - τ) (by linarith) (by linarith) ht
  | cat _ _ ih₁ ih₂ => exact Dur.cat ih₁ ih₂

/-- **Time reversal** about `κ / 2`. -/
theorem Dur.reflect {S : Set ℝ} {s e d : ℝ} (h : Dur S s e d) (κ : ℝ) :
    Dur {t | κ - t ∈ S} (κ - e) (κ - s) d := by
  induction h with
  | @full s e hse hS =>
    exact (Dur.full (S := {t | κ - t ∈ S}) (by linarith) fun t h1 h2 =>
      hS (κ - t) (by linarith) (by linarith)).of_eq (by ring)
  | @empty s e hse hS =>
    exact Dur.empty (S := {t | κ - t ∈ S}) (by linarith) fun t h1 h2 ht =>
      hS (κ - t) (by linarith) (by linarith) ht
  | cat _ _ ih₁ ih₂ => exact (Dur.cat ih₂ ih₁).of_eq (by ring)

/-- **Exchange of two pieces.**  Cut the window `[s, e]` at `m` and lay the second piece before the first: if
`S'` is `S` rearranged that way (off the three cut instants), it occupies the same total time. -/
theorem Dur.exchange {S S' : Set ℝ} {s m e d : ℝ} (h : Dur S s e d) (hsm : s ≤ m) (hme : m ≤ e)
    (h₁ : ∀ t, s < t → t < s + (e - m) → (t ∈ S' ↔ t + (m - s) ∈ S))
    (h₂ : ∀ t, s + (e - m) < t → t < e → (t ∈ S' ↔ t - (e - m) ∈ S)) : Dur S' s e d := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hd⟩ := h.split m hsm hme
  have q₂ : Dur S' s (s + (e - m)) d₂ := by
    have := Dur.translate hd₂ (-(m - s))
    have e1 : m + -(m - s) = s := by ring
    have e2 : e + -(m - s) = s + (e - m) := by ring
    rw [e1, e2] at this
    exact this.congr fun t a b => by
      rw [h₁ t a b]
      show t - -(m - s) ∈ S ↔ t + (m - s) ∈ S
      rw [sub_neg_eq_add]
  have q₁ : Dur S' (s + (e - m)) e d₁ := by
    have := Dur.translate hd₁ (e - m)
    have e2 : m + (e - m) = e := by ring
    rw [e2] at this
    exact this.congr fun t a b => (h₂ t a b).symm
  exact (Dur.cat q₂ q₁).of_eq (by rw [hd]; ring)

namespace Basin

open ASIInterp.Dynamics13.Basin ASIInterp.Dynamics16.Basin ASIInterp.Dynamics17.Basin

/-! ## The three menu records, for every threshold -/

/-- `steadyOpen`: the whole window up to threshold `10`, nothing above. -/
theorem steady_menu (θ : ℝ) : steadyOpen.hist.TimeIn (Above θ) 0 4 (if θ ≤ 10 then 4 else 0) := by
  split_ifs with h
  · exact (Dur.full (S := steadyOpen.hist.timesAny (Above θ)) (by norm_num) fun t h1 h2 =>
      ⟨o10, Or.inl ⟨le_of_lt h1, le_of_lt h2, rfl⟩, show θ ≤ (10 : ℝ) from h⟩).of_eq (by norm_num)
  · exact Dur.empty (by norm_num) fun t _ _ ⟨v, hv, hp⟩ => by
      rw [holdCase_visits _ _ _ hv] at hp
      exact h hp

theorem dip_mem_lo (P : Pres → Prop) {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    t ∈ dip.hist.timesAny P ↔ P (dipDown t) := by
  constructor
  · rintro ⟨v, hv, hp⟩
    rcases (dip_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
    · exact hp
    · linarith
    · linarith
  · exact fun hp => ⟨dipDown t, (dip_visits_iff t _).2 (Or.inl ⟨le_of_lt h0, le_of_lt h2, rfl⟩), hp⟩

theorem dip_mem_hi (P : Pres → Prop) {t : ℝ} (h2 : 2 < t) (h4 : t < 4) :
    t ∈ dip.hist.timesAny P ↔ P (dipUp t) := by
  constructor
  · rintro ⟨v, hv, hp⟩
    rcases (dip_visits_iff t v).1 hv with ⟨_, h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩
    · linarith
    · exact hp
    · linarith
  · exact fun hp => ⟨dipUp t, (dip_visits_iff t _).2 (Or.inr (Or.inl ⟨le_of_lt h2, le_of_lt h4, rfl⟩)), hp⟩

theorem peak_mem_lo (P : Pres → Prop) {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    t ∈ peak.hist.timesAny P ↔ P (peakUp t) := by
  constructor
  · rintro ⟨v, hv, hp⟩
    rcases (peak_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
    · exact hp
    · linarith
    · linarith
  · exact fun hp => ⟨peakUp t, (peak_visits_iff t _).2 (Or.inl ⟨le_of_lt h0, le_of_lt h2, rfl⟩), hp⟩

theorem peak_mem_hi (P : Pres → Prop) {t : ℝ} (h2 : 2 < t) (h4 : t < 4) :
    t ∈ peak.hist.timesAny P ↔ P (peakDown t) := by
  constructor
  · rintro ⟨v, hv, hp⟩
    rcases (peak_visits_iff t v).1 hv with ⟨_, h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩
    · linarith
    · exact hp
    · linarith
  · exact fun hp => ⟨peakDown t, (peak_visits_iff t _).2 (Or.inr (Or.inl ⟨le_of_lt h2, le_of_lt h4, rfl⟩)), hp⟩

theorem peakUp_eq (t : ℝ) : peakUp t = dipUp (t + 2) := pres_eq (by ring)
theorem peakDown_eq (t : ℝ) : peakDown t = dipDown (t - 2) := pres_eq (by ring)

/-- **21.2(b), in full.**  `dip` and `peak` spend the same time in EVERY condition on the present over the
window `[0, 4]`: `peak` is `dip` with its two halves exchanged. -/
theorem dip_peak_same_time (P : Pres → Prop) {d : ℝ} :
    dip.hist.TimeIn P 0 4 d ↔ peak.hist.TimeIn P 0 4 d := by
  constructor
  · intro h
    refine Dur.exchange (m := 2) h (by norm_num) (by norm_num) (fun t h1 h2 => ?_) (fun t h1 h2 => ?_)
    · rw [peak_mem_lo P h1 (by linarith), dip_mem_hi P (by linarith) (by linarith), peakUp_eq]
      norm_num
    · rw [peak_mem_hi P (by linarith) h2, dip_mem_lo P (by linarith) (by linarith), peakDown_eq]
      norm_num
  · intro h
    refine Dur.exchange (m := 2) h (by norm_num) (by norm_num) (fun t h1 h2 => ?_) (fun t h1 h2 => ?_)
    · rw [dip_mem_lo P h1 (by linarith), peak_mem_hi P (by linarith) (by linarith), peakDown_eq]
      norm_num
    · rw [dip_mem_hi P (by linarith) h2, peak_mem_lo P (by linarith) (by linarith), peakUp_eq]
      norm_num

/-- The closed form of `dip`'s (and `peak`'s) menu record. -/
noncomputable def dipMenu (θ : ℝ) : ℝ := if θ ≤ 6 then 4 else if θ ≤ 10 then 10 - θ else 0

/-- **`dip`'s menu record, for every threshold.** -/
theorem dip_menu (θ : ℝ) : dip.hist.TimeIn (Above θ) 0 4 (dipMenu θ) := by
  unfold dipMenu
  split_ifs with h6 h10
  · refine (Dur.full (S := dip.hist.timesAny (Above θ)) (by norm_num) fun t h1 h2 => ?_).of_eq (by norm_num)
    rcases le_total t 2 with ht | ht
    · exact ⟨dipDown t, (dip_visits_iff t _).2 (Or.inl ⟨le_of_lt h1, ht, rfl⟩),
        show θ ≤ (dipDown t).level by rw [dipDown_level]; linarith⟩
    · exact ⟨dipUp t, (dip_visits_iff t _).2 (Or.inr (Or.inl ⟨ht, le_of_lt h2, rfl⟩)),
        show θ ≤ (dipUp t).level by rw [dipUp_level]; linarith⟩
  · have h6' : 6 < θ := not_le.1 h6
    have p₁ : Dur (dip.hist.timesAny (Above θ)) 0 ((10 - θ) / 2) ((10 - θ) / 2 - 0) :=
      Dur.full (by linarith) fun t h1 h2 =>
        ⟨dipDown t, (dip_visits_iff t _).2 (Or.inl ⟨le_of_lt h1, by linarith, rfl⟩),
          show θ ≤ (dipDown t).level by rw [dipDown_level]; linarith⟩
    have p₂ : Dur (dip.hist.timesAny (Above θ)) ((10 - θ) / 2) (4 - (10 - θ) / 2) 0 :=
      Dur.empty (by linarith) fun t h1 h2 ⟨v, hv, hp⟩ => by
        have hp' : θ ≤ v.level := hp
        rcases (dip_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
        · rw [dipDown_level] at hp'; linarith
        · rw [dipUp_level] at hp'; linarith
        · linarith
    have p₃ : Dur (dip.hist.timesAny (Above θ)) (4 - (10 - θ) / 2) 4 (4 - (4 - (10 - θ) / 2)) :=
      Dur.full (by linarith) fun t h1 h2 =>
        ⟨dipUp t, (dip_visits_iff t _).2 (Or.inr (Or.inl ⟨by linarith, le_of_lt h2, rfl⟩)),
          show θ ≤ (dipUp t).level by rw [dipUp_level]; linarith⟩
    exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by ring)
  · exact Dur.empty (by norm_num) fun t h1 h2 ⟨v, hv, hp⟩ => by
      have hp' : θ ≤ v.level := hp
      rcases (dip_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
      · rw [dipDown_level] at hp'; linarith
      · rw [dipUp_level] at hp'; linarith
      · linarith

theorem peak_menu (θ : ℝ) : peak.hist.TimeIn (Above θ) 0 4 (dipMenu θ) :=
  (dip_peak_same_time _).1 (dip_menu θ)

/-- **The menu record** of a case: the time at level at least `θ`, as a function of the threshold. -/
noncomputable def menu (h : Case 2 false) (θ : ℝ) : ℝ := dur (h.hist.timesAny (Above θ)) 0 4

theorem menu_steady (θ : ℝ) : menu steadyOpen θ = if θ ≤ 10 then 4 else 0 := dur_eq (steady_menu θ)
theorem menu_dip (θ : ℝ) : menu dip θ = dipMenu θ := dur_eq (dip_menu θ)
theorem menu_peak (θ : ℝ) : menu peak θ = dipMenu θ := dur_eq (peak_menu θ)

/-- **`dip` and `peak` have the same record on every menu.** -/
theorem menu_dip_eq_peak : menu dip = menu peak := funext fun θ => (menu_dip θ).trans (menu_peak θ).symm

/-- **21.2(a), threshold by threshold.**  `steadyOpen` and `dip` have the same time at level at least `θ`
exactly when `θ` is outside `(6, 10]`. -/
theorem menu_steady_eq_dip_iff (θ : ℝ) : menu steadyOpen θ = menu dip θ ↔ θ ≤ 6 ∨ 10 < θ := by
  rw [menu_steady, menu_dip, dipMenu]
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_le, not_lt] at hn
    rw [if_pos hn.2, if_neg (not_le.2 hn.1), if_pos hn.2] at h
    linarith
  · rintro (h | h)
    · rw [if_pos (by linarith), if_pos h]
    · rw [if_neg (not_le.2 h), if_neg (by linarith), if_neg (not_le.2 h)]

/-- **21.2(a).**  A menu's record tells `steadyOpen` from `dip` exactly when the menu meets `(6, 10]`. -/
theorem menu_separates_iff (M : Set ℝ) :
    (∃ θ ∈ M, menu steadyOpen θ ≠ menu dip θ) ↔ (M ∩ Set.Ioc 6 10).Nonempty := by
  constructor
  · rintro ⟨θ, hθ, hne⟩
    refine ⟨θ, hθ, ?_⟩
    by_contra hn
    refine hne ((menu_steady_eq_dip_iff θ).2 ?_)
    by_contra hc
    rw [not_or, not_le, not_lt] at hc
    exact hn ⟨hc.1, hc.2⟩
  · rintro ⟨θ, hθ, h6, h10⟩
    exact ⟨θ, hθ, fun e => by rcases (menu_steady_eq_dip_iff θ).1 e with h | h <;> linarith⟩

/-- **A sampled menu is not the full menu.**  The five thresholds `4, 5, 6, 10.5, 11` give `steadyOpen` and
`dip` the same record, while at threshold `8` the two differ by `2`. -/
theorem sampled_menu_blind :
    (∀ θ ∈ ({4, 5, 6, 21 / 2, 11} : Set ℝ), menu steadyOpen θ = menu dip θ) ∧
      menu steadyOpen 8 = 4 ∧ menu dip 8 = 2 := by
  refine ⟨fun θ hθ => (menu_steady_eq_dip_iff θ).2 ?_, ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
    rcases hθ with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [menu_steady]; norm_num
  · rw [menu_dip, dipMenu]; norm_num

/-! ## What separates `dip` from `peak` -/

/-- **An at-time question**: the level at the start is `10` for `dip` and `6` for `peak`. -/
theorem startLevel_separates : dip.start.level = 10 ∧ peak.start.level = 6 :=
  ⟨rfl, by show (peakUp 0).level = 6; rw [peakUp_level]; norm_num⟩

/-- **An at-time question**: at time `2` every level read is `6` for `dip` and `10` for `peak` (the source's
`clock_reading_separates`). -/
theorem level_at_two_separates :
    (∀ v, dip.hist.Visits 2 v → v.level = 6) ∧ (∀ v, peak.hist.Visits 2 v → v.level = 10) :=
  clock_reading_separates

/-- **A joint question**: the time at level at least `8` together with `dip`, on one clock, is `2` for `dip`
and `0` for `peak` (the source's `dip_dip_joint`, `dip_peak_joint`). -/
theorem joint_separates :
    Dur (jointTimes dip.hist (Above 8) dip.hist (Above 8)) 0 4 2 ∧
      Dur (jointTimes dip.hist (Above 8) peak.hist (Above 8)) 0 4 0 :=
  ⟨dip_dip_joint, dip_peak_joint⟩

/-- **The same threshold on a sub-window**: over `[0, 1]`, `dip` is at level at least `8` for `1` and `peak`
for `0`.  The menu record is a record of the whole window. -/
theorem subwindow_separates :
    dip.hist.TimeIn (Above 8) 0 1 1 ∧ peak.hist.TimeIn (Above 8) 0 1 0 := by
  constructor
  · exact (Dur.full (S := dip.hist.timesAny (Above 8)) (by norm_num) fun t h1 h2 =>
      (dip_mem_lo _ h1 (by linarith)).2 (show (8 : ℝ) ≤ (dipDown t).level by rw [dipDown_level]; linarith)).of_eq
      (by norm_num)
  · exact Dur.empty (by norm_num) fun t h1 h2 ht => by
      have : (8 : ℝ) ≤ (peakUp t).level := (peak_mem_lo _ h1 (by linarith)).1 ht
      rw [peakUp_level] at this
      linarith

/-- **The start level on the fibre of the full menu record**: `{10, 6}`.  Over the two histories `dip` and
`peak`, the complete threshold-duration profile is one record, and the start level is underdetermined on it. -/
theorem startLevel_field_on_menu :
    Field (restrict ({dip, peak} : Set (Case 2 false)) fun h => menu h = menu dip) (fun h => h.start.level) =
      {10, 6} := by
  ext l
  constructor
  · rintro ⟨h, ⟨hm, -⟩, rfl⟩
    rcases hm with rfl | rfl
    · exact Or.inl startLevel_separates.1
    · exact Or.inr startLevel_separates.2
  · rintro (rfl | rfl)
    · exact ⟨dip, ⟨Or.inl rfl, rfl⟩, startLevel_separates.1⟩
    · exact ⟨peak, ⟨Or.inr rfl, menu_dip_eq_peak.symm⟩, startLevel_separates.2⟩

/-- So on the histories of the basin the start level is a function of no reading of the full menu record. -/
theorem startLevel_not_factors_through_menu :
    ¬ ∃ g : (Unit → ℝ → ℝ) → ℝ, ∀ h : Case 2 false,
      h.start.level = g (Cascade.Agreement.view (fun (_ : Unit) (h : Case 2 false) => menu h) h) := by
  rw [Cascade.Agreement.factors_iff (fun (_ : Unit) (h : Case 2 false) => menu h) fun h => h.start.level]
  intro H
  have := H dip peak fun _ => menu_dip_eq_peak
  rw [startLevel_separates.1, startLevel_separates.2] at this
  norm_num at this

end Basin

end Cascade.Time
