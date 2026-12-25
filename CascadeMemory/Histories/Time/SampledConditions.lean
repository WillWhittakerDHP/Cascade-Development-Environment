import CascadeMemory.Histories.Time.QuestionScopes
import CascadeMemory.Histories.Time.RateBounds

/-!
# What readings at chosen dates settle about a condition

A condition is read at the dates in `E` along histories over `[a, c]` whose states move only at steps, where a step may
take any state to any other.  Some state has the condition and the state at both ends does not.

* The readings settle whether the condition was ever met exactly when every date of the window is read
  (`readings_settle_occurrence_iff`): two steps at one unread instant can bring it about and end it.
* They settle whether it occupied a positive time exactly when the dates are dense in the window
  (`readings_settle_positive_time_iff`), so finitely many dates never do if `a < c`
  (`finite_readings_leave_positive_time`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

universe u

variable {V : Type u} {P : V → Prop} {a c s e : ℝ} {x y : V}

/-- The state is `y` but for the stay in `x` from `s` to `e`. -/
noncomputable def stay (y x : V) (has : a ≤ s) (hse : s ≤ e) (hec : e ≤ c) : Steady V a c y y :=
  (still has y).append (.evt () trivial ((still hse x).append (.evt () trivial (still hec y))))

theorem mem_timesAny_stay (hx : P x) (hy : ¬ P y) (has : a ≤ s) (hse : s ≤ e) (hec : e ≤ c) (t : ℝ) :
    t ∈ (stay y x has hse hec).timesAny P ↔ s ≤ t ∧ t ≤ e := by
  simp only [Hist.timesAny, stay, still, Hist.append, Hist.Visits, mem_ofPred_eq]
  constructor
  · rintro ⟨v, h, hv⟩
    rcases h with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, h2, -⟩ | ⟨rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩
    exacts [absurd hv hy, absurd hv hy, ⟨h1, h2⟩, ⟨hse, le_rfl⟩, absurd hv hy, absurd hv hy]
  · exact fun h => ⟨x, .inr (.inr (.inl ⟨h.1, h.2, rfl⟩)), hx⟩

theorem not_mem_timesAny_still (hy : ¬ P y) (hac : a ≤ c) (t : ℝ) : t ∉ (still hac y).timesAny P := by
  rintro ⟨v, ⟨-, -, rfl⟩ | ⟨-, rfl⟩, hv⟩ <;> exact hy hv

theorem readings_settle_occurrence_iff (hx : P x) (hy : ¬ P y) (hac : a ≤ c) {E : Set ℝ} :
    (∀ h h' : Steady V a c y y, (∀ t ∈ E, t ∈ h.timesAny P ↔ t ∈ h'.timesAny P) →
      ((h.timesAny P).Nonempty ↔ (h'.timesAny P).Nonempty)) ↔ Icc a c ⊆ E := by
  constructor
  · intro H t ht
    by_contra hn
    obtain ⟨u, hu⟩ := (H (stay y x ht.1 le_rfl ht.2) (still hac y) fun u hu => by
      refine iff_of_false (fun h => hn ?_) (not_mem_timesAny_still hy hac u)
      rw [mem_timesAny_stay hx hy] at h
      exact h.1.antisymm h.2 ▸ hu).1 ⟨t, (mem_timesAny_stay hx hy ..).2 ⟨le_rfl, le_rfl⟩⟩
    exact not_mem_timesAny_still hy hac u hu
  · intro hE h h' H
    have key {k : Steady V a c y y} {t : ℝ} (ht : t ∈ k.timesAny P) : t ∈ E := by
      obtain ⟨v, hv, -⟩ := ht
      exact hE (k.visits_time hv)
    exact ⟨fun ⟨t, ht⟩ => ⟨t, (H t (key ht)).1 ht⟩, fun ⟨t, ht⟩ => ⟨t, (H t (key ht)).2 ht⟩⟩

theorem mem_timesAny_of_no_step {h : Steady V a c x y} {l r t u : ℝ} (hn : ∀ w ∈ Ioo l r, ¬ h.StepAt w)
    (ht : t ∈ Ioo l r) (hu : u ∈ Ioo l r) (hau : a ≤ u) (huc : u ≤ c) (hP : t ∈ h.timesAny P) : u ∈ h.timesAny P := by
  classical
  have hD : RateBound (steady V) (fun v => if P v then (1 : ℝ) else 0) 0 := fun b d p hp s t h1 h2 h3 => by
    have e : p t = p s := (hp t (h1.trans h2) h3).trans (hp s h1 (h2.trans h3)).symm
    simp [e]
  have off {s t : ℝ} (hs : s ∈ Ioo l r) (ht : t ∈ Ioo l r) : ∀ σ ∈ h.stepList, s ≤ σ.time → σ.time ≤ t →
      (if P σ.post then (1 : ℝ) else 0) = if P σ.pre then 1 else 0 := fun σ hσ h1 h2 =>
    absurd ⟨σ, hσ, rfl⟩ (hn σ.time ⟨hs.1.trans_le h1, h2.trans_lt ht.2⟩)
  obtain ⟨v, hv, hP⟩ := hP
  obtain ⟨w, hw⟩ := h.visits_exists hau huc
  have e : dist (if P w then (1 : ℝ) else 0) (if P v then 1 else 0) ≤ 0 := by
    rcases le_total t u with htu | htu
    · simpa using h.dist_le_of_steps_keep hD (off ht hu) htu hv hw
    · rw [dist_comm]
      simpa using h.dist_le_of_steps_keep hD (off hu ht) htu hw hv
  refine ⟨w, hw, ?_⟩
  by_contra hw'
  norm_num [hP, hw'] at e

theorem exists_timeIn (h : Steady V a c x y) (P : V → Prop) : ∃ d, h.TimeIn P a c d := by
  refine ⟨_, h.timeIn_scan ?_⟩
  induction h with
  | done => trivial
  | @seg b m _ _ _ p _ hp _ _ ih =>
    refine ⟨(em (P (p b))).imp (fun h t h1 h2 => ?_) (fun h t h1 h2 => ?_), ih⟩ <;>
      rwa [show p t = p b from hp t h1.le h2.le]
  | evt _ _ _ ih => exact ih

theorem readings_settle_positive_time_iff (hx : P x) (hy : ¬ P y) (hac : a ≤ c) {E : Set ℝ} :
    (∀ h h' : Steady V a c y y, (∀ t ∈ E, t ∈ h.timesAny P ↔ t ∈ h'.timesAny P) →
      (h.TimeIn P a c 0 ↔ h'.TimeIn P a c 0)) ↔ Ioo a c ⊆ closure E := by
  constructor
  · intro H t ht
    by_contra hn
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (Filter.inter_mem (Ioo_mem_nhds ht.1 ht.2) (isClosed_closure.isOpen_compl.mem_nhds hn))
    obtain ⟨s, hls, hst⟩ := exists_between hl
    obtain ⟨e, hte, her⟩ := exists_between hr
    have hs := (hsub ⟨hls, hst.trans hr⟩).1
    have he := (hsub ⟨hl.trans hte, her⟩).1
    have hse := hst.trans hte
    have h0 := (H (stay y x hs.1.le hse.le he.2.le) (still hac y) fun u hu => by
      refine iff_of_false (fun h => ?_) (not_mem_timesAny_still hy hac u)
      rw [mem_timesAny_stay hx hy] at h
      exact (hsub ⟨hls.trans_le h.1, h.2.trans_lt her⟩).2 (subset_closure hu)).2
      (.empty hac fun u _ _ => not_mem_timesAny_still hy hac u)
    have := h0.mono (Dur.Icc hs.1.le hse.le he.2.le) fun u _ _ hu => (mem_timesAny_stay hx hy ..).2 hu
    linarith
  · intro hE
    have key (h h' : Steady V a c y y) (H : ∀ t ∈ E, t ∈ h.timesAny P ↔ t ∈ h'.timesAny P)
        (h0 : h.TimeIn P a c 0) : h'.TimeIn P a c 0 := by
      obtain ⟨d, hd⟩ := exists_timeIn h' P
      rcases hd.nonneg.eq_or_lt with rfl | hpos
      · exact hd
      obtain ⟨u, w, hau, huw, hwc, hsub⟩ := hd.exists_Ioo hpos
      obtain ⟨m, hm, hmn⟩ := (Ioo_infinite huw).exists_notMem_finite (List.finite_toSet h.stamps)
      obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 (Filter.inter_mem (Ioo_mem_nhds hm.1 hm.2)
        ((List.finite_toSet h.stamps).isClosed.isOpen_compl.mem_nhds hmn))
      obtain ⟨t, ht, htE⟩ := mem_closure_iff.1 (hE ⟨hau.trans_lt hm.1, hm.2.trans_le hwc⟩) _ isOpen_Ioo ⟨hl, hr⟩
      have hP := (H t htE).2 (hsub (hlr ht).1)
      obtain ⟨s, hls, hsm⟩ := exists_between hl
      obtain ⟨e, hme, her⟩ := exists_between hr
      have hs := (hlr ⟨hls, hsm.trans hr⟩).1
      have he := (hlr ⟨hl.trans hme, her⟩).1
      have := h0.mono (Dur.Icc (hau.trans hs.1.le) (hsm.trans hme).le (he.2.le.trans hwc)) fun z hz hz' hzI =>
        mem_timesAny_of_no_step (fun q hq hst => (hlr hq).2 ((h.mem_stamps_iff q).2 hst)) ht
          ⟨hls.trans_le hzI.1, hzI.2.trans_lt her⟩ hz.le hz'.le hP
      linarith
    exact fun h h' H => ⟨key h h' H, key h' h fun t ht => (H t ht).symm⟩

theorem finite_readings_leave_positive_time (hx : P x) (hy : ¬ P y) (hac : a < c) {E : Set ℝ} (hE : E.Finite) :
    ∃ h h' : Steady V a c y y, (∀ t ∈ E, t ∈ h.timesAny P ↔ t ∈ h'.timesAny P) ∧ h.TimeIn P a c 0 ∧
      ¬ h'.TimeIn P a c 0 := by
  have hn : ¬ Ioo a c ⊆ closure E := fun h => Ioo_infinite hac (hE.subset (hE.isClosed.closure_eq ▸ h))
  rw [← readings_settle_positive_time_iff hx hy hac.le] at hn
  push Not at hn
  obtain ⟨h, h', H, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hn
  exacts [⟨h, h', H, h1, h2⟩, ⟨h', h, fun t ht => (H t ht).symm, h2, h1⟩]

end Cascade.Histories.Time
