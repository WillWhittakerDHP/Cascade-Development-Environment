import BookIII.Time.Threshold
import BookIII.Source.Basin
import BookIII.History.Log

/-!
# BookIII.Time.Rate — samples at which a rate bound is attained determine the profile (gap G 19a)

The first draft conjectured that an event-free basin history sampled at levels `10, 6, 10` at times `0, 2, 4`
under the rate bound `2` has the level profile of `dip`, "conditional on a backward bracket not in the source".
The source's rate law `ASIMath.RBoundLaw` is already two-sided between ANY two instants of a segment, so the
backward bracket is the law itself.

* `eq_of_attained_fall`, `eq_of_attained_rise`: a channel that obeys a rate bound `ρ` on `[a, b]` and whose
  endpoint values differ by exactly `ρ · (b − a)` is the straight line between them.
* `visits_rate_of_eventFree`: along an event-free history whose segments obey the bound, any two visited
  presents obey it — across segment boundaries.
* `visits_eq_of_attained_fall`, `…_rise`: hence the same conclusion for the visits of an event-free history
  between two sampled instants.
* `timeAbove_field_rate`: with the rate bound, the field `[0, 2]` of `timeAbove_field_antitone` collapses to
  `{1}`.
* **The basin** `basin_levels_of_samples`, `basin_above_of_samples`, `field_above_of_samples`: over the
  event-free histories of the declared basin on `[0, 4]` with start level `10`, a level `6` read at time `2`
  and stop level `10`, the time at level at least `8` is determined: `2`.  This is the positive counterpart of
  the source's `endsAndLog_mixed` (endpoints and empty log leave it open: `endsAndLog_underdetermined`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Time

open ASIMath ASIMath.Inquiry ASIMath.Duration Cascade.Answer Cascade.Family Cascade.History

/-! ## One segment -/

section Segment
variable {V : Type} {ch : V → ℝ} {ρ a b : ℝ} {p : ℝ → V}

/-- **A fall at the full rate is a straight line.**  If the channel obeys the rate bound on `[a, b]` and falls
by exactly `ρ · (b − a)`, then at every instant `t` of the segment it is `ch (p a) − ρ · (t − a)`: the bound
from `a` forwards and the bound from `b` backwards meet. -/
theorem eq_of_attained_fall (h : (RBoundLaw ch ρ).Adm a b p) (hatt : ch (p a) - ch (p b) = ρ * (b - a))
    {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) : ch (p t) = ch (p a) - ρ * (t - a) := by
  have h₁ := (h a t le_rfl hat htb).2
  have h₂ := (h t b hat htb le_rfl).2
  have e : ρ * (b - a) = ρ * (b - t) + ρ * (t - a) := by ring
  linarith

/-- **A rise at the full rate is a straight line.** -/
theorem eq_of_attained_rise (h : (RBoundLaw ch ρ).Adm a b p) (hatt : ch (p b) - ch (p a) = ρ * (b - a))
    {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) : ch (p t) = ch (p a) + ρ * (t - a) := by
  have h₁ := (h a t le_rfl hat htb).1
  have h₂ := (h t b hat htb le_rfl).1
  have e : ρ * (b - a) = ρ * (b - t) + ρ * (t - a) := by ring
  linarith

end Segment

/-! ## Event-free histories -/

section EventFree
variable {V O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop}

/-- **The rate bound holds between any two visits of an event-free history**, when every admissible segment
obeys it — within a segment by the law, across segment boundaries through the shared present. -/
theorem visits_rate_of_eventFree (ch : V → ℝ) (ρ : ℝ)
    (hlaw : ∀ (a b : ℝ) (p : ℝ → V), D.L.Adm a b p → (RBoundLaw ch ρ).Adm a b p) :
    ∀ {a c : ℝ} {x y : V} (h : Hist D Ev a c x y), h.ops = [] → ∀ {s t : ℝ} {u v : V}, s ≤ t →
      h.Visits s u → h.Visits t v → ch v - ch u ≤ ρ * (t - s) ∧ ch u - ch v ≤ ρ * (t - s)
  | _, _, _, _, Hist.done _ _ _, _, s, t, u, v, _, hu, hv => by
    rw [hu.1, hu.2, hv.1, hv.2]
    constructor <;> simp
  | a, _, _, _, Hist.seg (b := b) p hab hp hx rest, hops, s, t, u, v, hst, hu, hv => by
    have hops' : rest.ops = [] := hops
    have hn : ¬ rest.StepAt b := fun hst' => by
      obtain ⟨o, ho⟩ := (Hist.stepAt_iff_ops rest b).1 hst'
      rw [hops'] at ho
      exact absurd ho List.not_mem_nil
    rcases hu with ⟨hs1, hs2, rfl⟩ | hu <;> rcases hv with ⟨ht1, ht2, rfl⟩ | hv
    · exact hlaw a b p hp s t hs1 hst ht2
    · have hbt : b ≤ t := (Hist.visits_time rest hv).1
      have i := visits_rate_of_eventFree ch ρ hlaw rest hops' hbt (Hist.visits_start rest) hv
      have j := hlaw a b p hp s b hs1 hs2 le_rfl
      have e : ρ * (t - s) = ρ * (t - b) + ρ * (b - s) := by ring
      constructor <;> linarith [i.1, i.2, j.1, j.2]
    · have hbs : b ≤ s := (Hist.visits_time rest hu).1
      have hsb : s = b := le_antisymm (le_trans hst ht2) hbs
      have htb : t = b := le_antisymm ht2 (le_trans hbs hst)
      subst hsb
      have hu' := Hist.visits_start_unique rest hn u hu
      rw [hu', htb]
      constructor <;> simp
    · exact visits_rate_of_eventFree ch ρ hlaw rest hops' hst hu hv
  | _, _, _, _, Hist.evt _ _ _, hops, _, _, _, _, _, _, _ => by cases hops

/-- A sampled fall at the full rate fixes every visited value between the two samples. -/
theorem visits_eq_of_attained_fall (ch : V → ℝ) (ρ : ℝ)
    (hlaw : ∀ (a b : ℝ) (p : ℝ → V), D.L.Adm a b p → (RBoundLaw ch ρ).Adm a b p)
    {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (hops : h.ops = []) {s e : ℝ} {u w : V} (hu : h.Visits s u)
    (hw : h.Visits e w) (hatt : ch u - ch w = ρ * (e - s)) {t : ℝ} {v : V} (hst : s ≤ t) (hte : t ≤ e)
    (hv : h.Visits t v) : ch v = ch u - ρ * (t - s) := by
  have h₁ := (visits_rate_of_eventFree ch ρ hlaw h hops hst hu hv).2
  have h₂ := (visits_rate_of_eventFree ch ρ hlaw h hops hte hv hw).2
  have e' : ρ * (e - s) = ρ * (e - t) + ρ * (t - s) := by ring
  linarith

/-- A sampled rise at the full rate fixes every visited value between the two samples. -/
theorem visits_eq_of_attained_rise (ch : V → ℝ) (ρ : ℝ)
    (hlaw : ∀ (a b : ℝ) (p : ℝ → V), D.L.Adm a b p → (RBoundLaw ch ρ).Adm a b p)
    {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (hops : h.ops = []) {s e : ℝ} {u w : V} (hu : h.Visits s u)
    (hw : h.Visits e w) (hatt : ch w - ch u = ρ * (e - s)) {t : ℝ} {v : V} (hst : s ≤ t) (hte : t ≤ e)
    (hv : h.Visits t v) : ch v = ch u + ρ * (t - s) := by
  have h₁ := (visits_rate_of_eventFree ch ρ hlaw h hops hst hu hv).1
  have h₂ := (visits_rate_of_eventFree ch ρ hlaw h hops hte hv hw).1
  have e' : ρ * (e - s) = ρ * (e - t) + ρ * (t - s) := by ring
  linarith

end EventFree

/-! ## The field of `timeAbove` under the rate bound -/

/-- The profiles of `fallFamily` that also obey the rate bound `2`. -/
def fallRateFamily : Set (ℝ → ℝ) :=
  {ℓ | ℓ ∈ fallFamily ∧ (RBoundLaw (fun x : ℝ => x) 2).Adm 0 2 ℓ}

theorem fallRate_profile {ℓ : ℝ → ℝ} (hℓ : ℓ ∈ fallRateFamily) {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    ℓ t = 10 - 2 * t := by
  have := eq_of_attained_fall (ch := fun x : ℝ => x) hℓ.2 (by rw [hℓ.1.2.1, hℓ.1.2.2]; norm_num) h0 h2
  rw [this, hℓ.1.2.1]
  ring

/-- **With the rate bound the field collapses.**  Over the non-increasing profiles on `[0, 2]` from `10` to `6`
that obey the rate bound `2`, the time at level at least `8` is `1`. -/
theorem timeAbove_field_rate : Field fallRateFamily timeAbove = {1} := by
  have key : ∀ ℓ ∈ fallRateFamily, timeAbove ℓ = 1 := by
    intro ℓ hℓ
    have p₁ : Dur {t | 8 ≤ ℓ t} 0 1 (1 - 0) := Dur.full (by norm_num) fun t h1 h2 => by
      show (8 : ℝ) ≤ ℓ t
      rw [fallRate_profile hℓ (le_of_lt h1) (by linarith)]
      linarith
    have p₂ : Dur {t | 8 ≤ ℓ t} 1 2 0 := Dur.empty (by norm_num) fun t h1 h2 ht => by
      have : (8 : ℝ) ≤ ℓ t := ht
      rw [fallRate_profile hℓ (by linarith) (le_of_lt h2)] at this
      linarith
    exact dur_eq ((Dur.cat p₁ p₂).of_eq (by norm_num))
  have hmem : (fun t : ℝ => 10 - 2 * t) ∈ fallRateFamily := by
    refine ⟨⟨fun s _ t _ hst => by show 10 - 2 * t ≤ 10 - 2 * s; linarith, by norm_num, by norm_num⟩, ?_⟩
    intro s t _ hst _
    constructor <;> (show _ ≤ (2 : ℝ) * (t - s)) <;> linarith
  exact Field.determined_iff.1 ⟨⟨_, hmem⟩, key⟩

/-! ## The basin: three samples -/

namespace Basin

open ASIInterp.Dynamics13.Basin ASIInterp.Dynamics16.Basin

/-- The basin's segments obey the rate bound on the level (the source's `seg_rate`). -/
theorem basin_law (a b : ℝ) (p : ℝ → Pres) (hp : (basin 2 false).L.Adm a b p) :
    (RBoundLaw (fun x : Pres => x.level) 2).Adm a b p := seg_rate hp

/-- **The family**: event-free histories of the declared basin over `[0, 4]`. -/
def eventFree : Set (Case 2 false) := {h | h.ops = []}

/-- **The record**: level `10` at the start, a level `6` read at time `2`, level `10` at the stop. -/
def threeSamples (h : Case 2 false) : Prop :=
  h.start.level = 10 ∧ (∃ w, h.hist.Visits 2 w ∧ w.level = 6) ∧ h.stop.level = 10

/-- **The question**: the time spent at level at least `8` over `[0, 4]`. -/
noncomputable def timeAbove8 (h : Case 2 false) : ℝ := dur (h.hist.timesAny (Above 8)) 0 4

/-- **Three samples fix the level at every instant** of an event-free basin history: it is `dip`'s profile. -/
theorem basin_levels_of_samples {h : Case 2 false} (hops : h ∈ eventFree) (hs : threeSamples h) {t : ℝ}
    {v : Pres} (hv : h.hist.Visits t v) :
    (t ≤ 2 → v.level = 10 - 2 * t) ∧ (2 ≤ t → v.level = 2 + 2 * t) := by
  obtain ⟨h0, ⟨w, hw, hw6⟩, h4⟩ := hs
  obtain ⟨ht0, ht4⟩ := Hist.visits_time h.hist hv
  constructor
  · intro ht2
    have := visits_eq_of_attained_fall (fun x : Pres => x.level) 2 basin_law h.hist hops
      (Hist.visits_start h.hist) hw (by rw [h0, hw6]; norm_num) ht0 ht2 hv
    rw [this, h0]
    ring
  · intro ht2
    have := visits_eq_of_attained_rise (fun x : Pres => x.level) 2 basin_law h.hist hops
      hw (Hist.visits_stop h.hist) (by rw [h4, hw6]; norm_num) ht2 ht4 hv
    rw [this, hw6]
    ring

/-- **Hence the time at level at least `8` is `2`.** -/
theorem basin_above_of_samples {h : Case 2 false} (hops : h ∈ eventFree) (hs : threeSamples h) :
    h.hist.TimeIn (Above 8) 0 4 2 := by
  have lv := fun {t : ℝ} {v : Pres} (hv : h.hist.Visits t v) => basin_levels_of_samples hops hs hv
  have p₁ : Dur (h.hist.timesAny (Above 8)) 0 1 (1 - 0) := Dur.full (by norm_num) fun t h1 h2 => by
    obtain ⟨v, hv⟩ := Hist.visits_exists h.hist (t := t) (by linarith) (by linarith)
    exact ⟨v, hv, show (8 : ℝ) ≤ v.level by rw [(lv hv).1 (by linarith)]; linarith⟩
  have p₂ : Dur (h.hist.timesAny (Above 8)) 1 3 0 := Dur.empty (by norm_num) fun t h1 h2 ⟨v, hv, hp⟩ => by
    have hp' : (8 : ℝ) ≤ v.level := hp
    rcases le_total t 2 with ht | ht
    · rw [(lv hv).1 ht] at hp'; linarith
    · rw [(lv hv).2 ht] at hp'; linarith
  have p₃ : Dur (h.hist.timesAny (Above 8)) 3 4 (4 - 3) := Dur.full (by norm_num) fun t h1 h2 => by
    obtain ⟨v, hv⟩ := Hist.visits_exists h.hist (t := t) (by linarith) (by linarith)
    exact ⟨v, hv, show (8 : ℝ) ≤ v.level by rw [(lv hv).2 (by linarith)]; linarith⟩
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)

theorem dip_eventFree : dip ∈ eventFree := rfl

theorem dip_threeSamples : threeSamples dip :=
  ⟨rfl, ⟨dipDown 2, dip_visits_mid, by rw [dipDown_level]; norm_num⟩, by
    show (dipUp 4).level = 10
    rw [dipUp_level]; norm_num⟩

/-- **The answer field on the three-sample record**: determined, `2`. -/
theorem field_above_of_samples : Field (restrict eventFree threeSamples) timeAbove8 = {2} :=
  Field.determined_iff.1 ⟨⟨dip, dip_eventFree, dip_threeSamples⟩,
    fun _ hh => dur_eq (basin_above_of_samples hh.1 hh.2)⟩

/-- The weaker record: start level `10`, stop level `10`, empty log.  (The source's `endsAndLog`, by levels.) -/
def endLevels (h : Case 2 false) : Prop := h.start.level = 10 ∧ h.stop.level = 10

/-- **Endpoints and the empty log leave it open** (the source's `endsAndLog_mixed`, as an answer field with two
realized values: `4` for `steadyOpen`, `2` for `dip`). -/
theorem endsAndLog_underdetermined : Field.Underdetermined (restrict eventFree endLevels) timeAbove8 := by
  refine ⟨steadyOpen, ⟨rfl, rfl, rfl⟩, dip, ⟨dip_eventFree, dip_threeSamples.1, dip_threeSamples.2.2⟩, ?_⟩
  rw [show timeAbove8 steadyOpen = 4 from dur_eq steady_above, show timeAbove8 dip = 2 from dur_eq dip_above]
  norm_num

end Basin

end Cascade.Time
