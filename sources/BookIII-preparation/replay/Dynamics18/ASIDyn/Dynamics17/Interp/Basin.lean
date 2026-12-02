import ASIDyn.Dynamics17.Math.TimeAttach
import ASIDyn.Dynamics17.Math.Joint
import ASIDyn.Dynamics16.Interp.Basin
import ASIDyn.Dynamics15.Interp.Basin

/-!
# ASIDyn.Dynamics17.Interp.Basin — time above a level, through an ideal level receiver

STATUS: Private candidate of the isolated ASI extension (Dynamics17; not accepted, not promoted; Cascade unchanged).
An interpretation on the declared Dynamics13 basin `basin 2 false` with the Dynamics11 ideal receiver attached by
Dynamics15 (`outer 2 false`, `attach 2 false β`).  Nothing here is a claim about a physical basin or instrument.

## The two lifted histories

`liftSteady β` and `liftDip β` are the Dynamics16 pair `steadyOpen` (level `10` held) and `dip` (level `10` down to
`6` and back), each lifted on the SAME identified offset `β` (`attach 2 false β`).  The condition is
`IndAbove (8 + β)`: the receiver indication is at least `8 + β`.

| result | declaration |
|---|---|
| the pullback of `IndAbove (8 + β)` along the attachment is `Above 8` at every present | `ind_pullback` |
| exact amounts `4` and `2` on `[0, 4]` | `liftSteady_time`, `liftDip_time` |
| same actual endpoint presents and the same exact empty typed log | `lifted_same_record` |
| on that single record fiber, "at least `3` with indication at least `8 + β`" is mixed | `exactRecord_mixed` |
| a sufficient time-indexed record: the at-time indication readings on the open window decide the duration, both ways | `atReadings_time_iff`, `atReadings_determinedTrue`, `atReadings_determinedFalse` |
| every outer history (not only lifts): indication time is the projected basin's level time at the start offset | `recover_ind_time` |
| the joint threshold "level at least `8` and indication at least `8 +` start offset" has the same time set as each part | `joint_level_ind` |
| what fails without the identified offset: one projection, times `4` and `0` at a fixed threshold | `offset_needed` |
| separate histories: same separate times, different joint times | `separate_same_joint_differs`, `separate_mixed` |
| a common-clock reading separates the two pairs | `clock_reading_separates` |

## Scope

The separate-history discriminator is on the UNCOUPLED product family `PM` (two basin histories, no law between
them).  A law relating two conditions can make separate amounts determine a joint amount; the checked instance is on
one furnace history (`callNotFiring_eq_diff`, law F), not a two-history coupling.

The joint level-and-indication test is degenerate by design: under the fixed-offset law the two conditions coincide
at every visited present, so the joint/overlap distinction cannot appear there; the stamp-level distinction is
tested on the furnace.

The exact-log record (`exactRecord`) states the endpoint presents and that the typed log is EXACTLY empty.  It is a
stronger record than Dynamics15's `logComplete witnessLog` (completeness only), and the mixed finding here is on that
stronger record.  The Dynamics15 witness `pointwise_not_history` keeps its original scope; it is not restated.

The fixed-offset law is Dynamics15 `visit_ind` (from `recv_Det` and `recv_bearerKept`): at every visited outer
present `ind = level + start offset`.  It is what relates the level condition to the indication condition on an
arbitrary outer history (`recover_ind_time`, `joint_level_ind`).  Without an identified offset the indication
threshold is not a level threshold (`offset_needed`); without determinate formation or a kept bearer the visited
indication need not be a function of the level at all (Dynamics15 `det_needed`, `kept_needed`, kept at their scope).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics17.Basin

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics13.Basin ASIInterp.Dynamics15.Basin ASIInterp.Dynamics16.Basin
open ASIInterp.Dynamics.Thermal.Downstream

noncomputable section

/-- The receiver indication is at least `θ`. -/
def IndAbove (θ : ℝ) (X : OPres) : Prop := θ ≤ X.2.ind

/-- The tank level is at least `θ`. -/
def LevelAbove (θ : ℝ) (X : OPres) : Prop := θ ≤ X.1.1.level

/-- The outer model: actual histories of `outer 2 false` over `[0, 4]`. -/
abbrev OM : Model (OCase 2 false) := histModel (outer 2 false).conn.dyn (outer 2 false).conn.SEv 0 4

variable (β : ℝ)

/-- `steadyOpen` lifted on offset `β`. -/
def liftSteady : OCase 2 false := (attach 2 false β).case steadyOpen

/-- `dip` lifted on the same offset `β`. -/
def liftDip : OCase 2 false := (attach 2 false β).case dip

/-! ## Transport of the two amounts -/

/-- **The explicit pullback**: along the attachment on `β`, `IndAbove (θ + β)` is `Above θ` at every present. -/
theorem ind_pullback (θ : ℝ) (h : Case 2 false) {s e d : ℝ} :
    ((attach 2 false β).hist h.hist).TimeIn (IndAbove (θ + β)) s e d ↔ h.hist.TimeIn (Above θ) s e d :=
  (attach 2 false β).timeIn_hist_of_agree h.hist _ _ fun _ v _ _ _ => by
    show θ + β ≤ v.level + β ↔ θ ≤ v.level
    constructor <;> intro hh <;> linarith

theorem liftSteady_time : (liftSteady β).hist.TimeIn (IndAbove (8 + β)) 0 4 4 :=
  (ind_pullback β 8 steadyOpen).2 steady_above

theorem liftDip_time : (liftDip β).hist.TimeIn (IndAbove (8 + β)) 0 4 2 :=
  (ind_pullback β 8 dip).2 dip_above

/-- **The same actual record**: the same endpoint presents, and both typed logs are exactly empty. -/
theorem lifted_same_record :
    (liftSteady β).endpoints = (liftDip β).endpoints ∧ (liftSteady β).ops = [] ∧ (liftDip β).ops = [] := by
  refine ⟨?_, ((attach 2 false β).ops_hist steadyOpen.hist).trans rfl, ((attach 2 false β).ops_hist dip.hist).trans rfl⟩
  show ((attach 2 false β).f o10, (attach 2 false β).f o10) = ((attach 2 false β).f o10, (attach 2 false β).f (dipUp 4))
  rw [dipUp_four]

/-- The record: the endpoint presents are those of the lifted pair and the typed log is exactly empty. -/
def exactRecord : Obs (OCase 2 false) :=
  fun H => H.endpoints = ((attach 2 false β).f o10, (attach 2 false β).f o10) ∧ H.ops = []

/-- **Question**: at least `τ` of `[0, 4]` with indication at least `8 + β`. -/
def indAtLeast (τ : ℝ) (H : OCase 2 false) : Prop := AtLeast (H.hist.timesAny (IndAbove (8 + β))) 0 4 τ

theorem liftSteady_record : exactRecord β (liftSteady β) :=
  ⟨rfl, (lifted_same_record β).2.1⟩

theorem liftDip_record : exactRecord β (liftDip β) :=
  ⟨(lifted_same_record β).1.symm, (lifted_same_record β).2.2⟩

/-- **Mixed on the single exact-log fiber** (both cases certified; the fiber is nonempty on both sides). -/
theorem exactRecord_mixed : Mixed OM (exactRecord β) (indAtLeast β 3) :=
  Mixed.intro (liftSteady β) (liftDip β) trivial (liftSteady_record β)
    ((liftSteady_time β).atLeast_iff.2 (by norm_num)) trivial (liftDip_record β) fun hq => by
      have := (liftDip_time β).atLeast_iff.1 hq
      norm_num at this

/-! ## A sufficient time-indexed record -/

/-- The indication time set is the set of times at which the at-time indication reading clears the threshold. -/
theorem timesAny_ind_eq (θ : ℝ) (H : OCase 2 false) :
    H.hist.timesAny (IndAbove θ) = {t | ∃ r, H.Reading ochan ⟨OSub.ind, Window.at t⟩ r ∧ θ ≤ r} := by
  ext t
  constructor
  · rintro ⟨V, hV, hθ⟩
    exact ⟨V.2.ind, ⟨V, hV, rfl⟩, hθ⟩
  · rintro ⟨r, ⟨V, hV, rfl⟩, hθ⟩
    exact ⟨V, hV, hθ⟩

/-- **The at-time indication readings on the open window decide the duration.** -/
theorem atReadings_time_iff (θ : ℝ) (H H' : OCase 2 false)
    (hsame : ∀ t, 0 < t → t < 4 → ∀ r,
      H.Reading ochan ⟨OSub.ind, Window.at t⟩ r ↔ H'.Reading ochan ⟨OSub.ind, Window.at t⟩ r) {d : ℝ} :
    H.hist.TimeIn (IndAbove θ) 0 4 d ↔ H'.hist.TimeIn (IndAbove θ) 0 4 d := by
  unfold Hist.TimeIn
  rw [timesAny_ind_eq θ H, timesAny_ind_eq θ H']
  have hc : ∀ t, 0 < t → t < 4 → (t ∈ {t | ∃ r, H.Reading ochan ⟨OSub.ind, Window.at t⟩ r ∧ θ ≤ r} ↔
      t ∈ {t | ∃ r, H'.Reading ochan ⟨OSub.ind, Window.at t⟩ r ∧ θ ≤ r}) := fun t h1 h2 =>
    ⟨fun ⟨r, hr, hθ⟩ => ⟨r, (hsame t h1 h2 r).1 hr, hθ⟩, fun ⟨r, hr, hθ⟩ => ⟨r, (hsame t h1 h2 r).2 hr, hθ⟩⟩
  exact ⟨fun hd => hd.congr hc, fun hd => hd.congr fun t h1 h2 => (hc t h1 h2).symm⟩

/-- The record "the at-time indication readings on `(0, 4)` are those of `H₀`". -/
def atReadingsOf (H₀ : OCase 2 false) : Obs (OCase 2 false) :=
  fun H => ∀ t, 0 < t → t < 4 → ∀ r,
    H.Reading ochan ⟨OSub.ind, Window.at t⟩ r ↔ H₀.Reading ochan ⟨OSub.ind, Window.at t⟩ r

/-- **With the at-time record of the held lift, "at least `3`" is determined true.** -/
theorem atReadings_determinedTrue : DeterminedTrue OM (atReadingsOf (liftSteady β)) (indAtLeast β 3) :=
  DeterminedTrue.intro (liftSteady β) trivial (fun _ _ _ _ => Iff.rfl) fun H _ ho =>
    ((atReadings_time_iff (8 + β) H (liftSteady β) ho).2 (liftSteady_time β)).atLeast_iff.2 (by norm_num)

/-- **With the at-time record of the dipping lift, it is determined false.** -/
theorem atReadings_determinedFalse : DeterminedFalse OM (atReadingsOf (liftDip β)) (indAtLeast β 3) :=
  DeterminedFalse.intro (liftDip β) trivial (fun _ _ _ _ => Iff.rfl) fun H _ ho hq => by
    have := ((atReadings_time_iff (8 + β) H (liftDip β) ho).2 (liftDip_time β)).atLeast_iff.1 hq
    norm_num at this

/-! ## Every outer history, and the joint threshold -/

/-- **Every outer history** spends in `IndAbove (θ + start offset)` exactly what its projected basin history spends
in `Above θ`.  Generic `recover_timeIn` (Dynamics15 `recv_Det`, `recv_bearerKept`), then the join map. -/
theorem recover_ind_time {ρ : ℝ} {d : Bool} (H : OCase ρ d) (θ : ℝ) {s e δ : ℝ} :
    H.hist.TimeIn (IndAbove (θ + H.start.2.off)) s e δ ↔ (under H).hist.TimeIn (Above θ) s e δ := by
  rw [recover_timeIn recvTotal recv_Det recv_bearerKept H.hist]
  have e1 : (under H).hist = (toBasin ρ d).hist ((recvProj _ _ _ _).hist H.hist) :=
    (recvProj _ _ _ _).hist_comp (toBasin ρ d) H.hist
  rw [e1]
  refine Iff.trans ?_ ((toBasin ρ d).timeIn_hist_iff _ (Above θ)).symm
  refine ⟨fun hd => hd.congr fun t _ _ => ?_, fun hd => hd.congr fun t _ _ => ?_⟩
  · constructor
    · rintro ⟨v, hv, hp⟩
      exact ⟨v, hv, show θ ≤ v.1.level by
        have : θ + H.start.2.off ≤ v.1.level + H.start.2.off := hp
        linarith⟩
    · rintro ⟨v, hv, hp⟩
      exact ⟨v, hv, show θ + H.start.2.off ≤ v.1.level + H.start.2.off by
        have : θ ≤ v.1.level := hp
        linarith⟩
  · constructor
    · rintro ⟨v, hv, hp⟩
      exact ⟨v, hv, show θ + H.start.2.off ≤ v.1.level + H.start.2.off by
        have : θ ≤ v.1.level := hp
        linarith⟩
    · rintro ⟨v, hv, hp⟩
      exact ⟨v, hv, show θ ≤ v.1.level by
        have : θ + H.start.2.off ≤ v.1.level + H.start.2.off := hp
        linarith⟩

/-- **The joint threshold on a single history.**  Level at least `θ` and indication at least `θ +` start offset
have the same time set as each part, on every outer history: the fixed-offset law (`visit_ind`) makes the two
conditions one at every visit. -/
theorem joint_level_ind {ρ : ℝ} {d : Bool} (H : OCase ρ d) (θ : ℝ) :
    H.hist.timesAny (fun X => LevelAbove θ X ∧ IndAbove (θ + H.start.2.off) X) = H.hist.timesAny (LevelAbove θ) ∧
      H.hist.timesAny (IndAbove (θ + H.start.2.off)) = H.hist.timesAny (LevelAbove θ) := by
  have key : ∀ t V, H.hist.Visits t V → (IndAbove (θ + H.start.2.off) V ↔ LevelAbove θ V) := fun _ V hV => by
    unfold IndAbove LevelAbove
    rw [visit_ind H.hist hV]
    constructor <;> intro hh <;> linarith
  constructor
  · ext t
    exact ⟨fun ⟨V, hV, hl, _⟩ => ⟨V, hV, hl⟩, fun ⟨V, hV, hl⟩ => ⟨V, hV, hl, (key t V hV).2 hl⟩⟩
  · ext t
    exact ⟨fun ⟨V, hV, hi⟩ => ⟨V, hV, (key t V hV).1 hi⟩, fun ⟨V, hV, hl⟩ => ⟨V, hV, (key t V hV).2 hl⟩⟩

/-- The lifted pair, read jointly: `4` and `2`. -/
theorem lifted_joint_times :
    (liftSteady β).hist.TimeIn (fun X => LevelAbove 8 X ∧ IndAbove (8 + (liftSteady β).start.2.off) X) 0 4 4 ∧
      (liftDip β).hist.TimeIn (fun X => LevelAbove 8 X ∧ IndAbove (8 + (liftDip β).start.2.off) X) 0 4 2 := by
  have hs : (liftSteady β).start.2.off = β := rfl
  have hd : (liftDip β).start.2.off = β := rfl
  unfold Hist.TimeIn
  rw [(joint_level_ind (liftSteady β) 8).1, (joint_level_ind (liftDip β) 8).1,
    ← (joint_level_ind (liftSteady β) 8).2, ← (joint_level_ind (liftDip β) 8).2, hs, hd]
  exact ⟨liftSteady_time β, liftDip_time β⟩

/-! ## Without the identified offset -/

/-- **One projection, two durations at a fixed threshold.**  The held basin history lifted on offsets `0` and `−3`
projects to the same basin history; the indication is at least `8` for the whole span on the first and never on the
second. -/
theorem offset_needed :
    under (liftSteady 0) = under (liftSteady (-3)) ∧ (liftSteady 0).hist.TimeIn (IndAbove 8) 0 4 4 ∧
      (liftSteady (-3)).hist.TimeIn (IndAbove 8) 0 4 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show (⟨_, _, (detach 2 false).hist ((attach 2 false 0).hist steadyOpen.hist)⟩ : Case 2 false) =
      ⟨_, _, (detach 2 false).hist ((attach 2 false (-3)).hist steadyOpen.hist)⟩
    rw [detach_attach, detach_attach]
    rfl
  · have := liftSteady_time 0
    rwa [add_zero] at this
  · have h := (ind_pullback (-3) 11 steadyOpen (s := 0) (e := 4) (d := 0)).2
      (Dur.empty (by norm_num) fun t _ _ ⟨v, hv, hp⟩ => by
        rw [holdCase_visits _ _ _ hv] at hp
        have : (11 : ℝ) ≤ 10 := hp
        norm_num at this)
    have e : (11 : ℝ) + -3 = 8 := by norm_num
    rw [e] at h
    exact h

/-! ## Separate histories: same separate times, different joint times -/

/-- Level `6 + 2t` on `[0, 2]`. -/
def peakUp : ℝ → Pres := ramp 20 Mode.opened 6 2

/-- Level `14 − 2t` on `[2, 4]`. -/
def peakDown : ℝ → Pres := ramp 20 Mode.opened 14 (-2)

theorem peakUp_adm : (basin 2 false).L.Adm 0 2 peakUp :=
  ramp_adm (by norm_num) (by norm_num) fun t h0 h2 => ⟨by linarith, by linarith⟩

theorem peakDown_adm : (basin 2 false).L.Adm 2 4 peakDown :=
  ramp_adm (by norm_num) (by norm_num) fun t h2 h4 => ⟨by linarith, by linarith⟩

theorem peakDown_two : peakDown 2 = peakUp 2 := pres_eq (by norm_num)

theorem peakUp_level (t : ℝ) : (peakUp t).level = 6 + 2 * t := rfl
theorem peakDown_level (t : ℝ) : (peakDown t).level = 14 + -2 * t := rfl

/-- **The peaking history**: level `6` up to `10` at time `2` and back to `6`. -/
def peak : Case 2 false :=
  ⟨peakUp 0, peakDown 4,
    Hist.seg (b := 2) peakUp (by norm_num) peakUp_adm rfl
      (Hist.seg peakDown (by norm_num) peakDown_adm peakDown_two
        (Hist.done 4 (peakDown 4) (seg_formed peakDown_adm (by norm_num) (le_refl 4))))⟩

theorem peak_visits_iff (t : ℝ) (v : Pres) :
    peak.hist.Visits t v ↔ (0 ≤ t ∧ t ≤ 2 ∧ v = peakUp t) ∨ (2 ≤ t ∧ t ≤ 4 ∧ v = peakDown t) ∨
      (t = 4 ∧ v = peakDown 4) :=
  Iff.rfl

/-- `peak` spends `2` above `8`: `[1, 3]`. -/
theorem peak_above : peak.hist.TimeIn (Above 8) 0 4 2 := by
  have p₁ : Dur (peak.hist.timesAny (Above 8)) 0 1 0 := Dur.empty (by norm_num) fun t h1 h2 ⟨v, hv, hp⟩ => by
    unfold Above at hp
    rcases (peak_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨e, _⟩
    · rw [peakUp_level] at hp; linarith
    · linarith
    · linarith
  have p₂ : Dur (peak.hist.timesAny (Above 8)) 1 3 (3 - 1) := Dur.full (by norm_num) fun t h1 h2 => by
    rcases le_total t 2 with ht | ht
    · exact ⟨peakUp t, (peak_visits_iff t _).2 (Or.inl ⟨by linarith, ht, rfl⟩),
        show (8 : ℝ) ≤ (peakUp t).level by rw [peakUp_level]; linarith⟩
    · exact ⟨peakDown t, (peak_visits_iff t _).2 (Or.inr (Or.inl ⟨ht, by linarith, rfl⟩)),
        show (8 : ℝ) ≤ (peakDown t).level by rw [peakDown_level]; linarith⟩
  have p₃ : Dur (peak.hist.timesAny (Above 8)) 3 4 0 := Dur.empty (by norm_num) fun t h1 h2 ⟨v, hv, hp⟩ => by
    unfold Above at hp
    rcases (peak_visits_iff t v).1 hv with ⟨_, h, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
    · linarith
    · rw [peakDown_level] at hp; linarith
    · linarith
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)

/-- The paired model: two separate basin histories over `[0, 4]`, no condition between them. -/
abbrev PM : Model (Case 2 false × Case 2 false) := Model.prod BM BM

/-- The record: each history spends `2` above `8`. -/
def separateTwo : Obs (Case 2 false × Case 2 false) :=
  fun pr => pr.1.hist.TimeIn (Above 8) 0 4 2 ∧ pr.2.hist.TimeIn (Above 8) 0 4 2

/-- **Question**: at least `τ` of `[0, 4]` with both levels at least `8`, on the common clock. -/
def jointAtLeast (τ : ℝ) (pr : Case 2 false × Case 2 false) : Prop :=
  AtLeast (jointTimes pr.1.hist (Above 8) pr.2.hist (Above 8)) 0 4 τ

theorem dip_dip_joint : Dur (jointTimes dip.hist (Above 8) dip.hist (Above 8)) 0 4 2 :=
  dip_above.congr fun _ _ _ => ⟨fun h => ⟨h, h⟩, fun h => h.1⟩

theorem dip_peak_joint : Dur (jointTimes dip.hist (Above 8) peak.hist (Above 8)) 0 4 0 :=
  Dur.of_finite [1, 3] (by norm_num) fun t _ _ ⟨⟨v, hv, hp⟩, ⟨w, hw, hq⟩⟩ => by
    unfold Above at hp hq
    have hd : t ≤ 1 ∨ 3 ≤ t := by
      rcases (dip_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨rfl, _⟩
      · rw [dipDown_level] at hp; left; linarith
      · rw [dipUp_level] at hp; right; linarith
      · right; norm_num
    have hk : 1 ≤ t ∧ t ≤ 3 := by
      rcases (peak_visits_iff t w).1 hw with ⟨_, h2, rfl⟩ | ⟨h2, _, rfl⟩ | ⟨rfl, rfl⟩
      · rw [peakUp_level] at hq; exact ⟨by linarith, by linarith⟩
      · rw [peakDown_level] at hq; exact ⟨by linarith, by linarith⟩
      · rw [peakDown_level] at hq; norm_num at hq
    rcases hd with hd | hd
    · exact List.mem_cons.2 (Or.inl (le_antisymm hd hk.1))
    · exact List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl (le_antisymm hk.2 hd)))

/-- **The discriminator**: two admissible pairs on one declared joint family, each history spending `2` above `8`,
with joint times `2` and `0`. -/
theorem separate_same_joint_differs :
    separateTwo (dip, dip) ∧ separateTwo (dip, peak) ∧
      Dur (jointTimes dip.hist (Above 8) dip.hist (Above 8)) 0 4 2 ∧
      Dur (jointTimes dip.hist (Above 8) peak.hist (Above 8)) 0 4 0 :=
  ⟨⟨dip_above, dip_above⟩, ⟨dip_above, peak_above⟩, dip_dip_joint, dip_peak_joint⟩

/-- **Mixed**: the separate times do not determine "jointly at least `1`". -/
theorem separate_mixed : Mixed PM separateTwo (jointAtLeast 1) :=
  Mixed.intro (dip, dip) (dip, peak) ⟨trivial, trivial⟩ ⟨dip_above, dip_above⟩
    (dip_dip_joint.atLeast_iff.2 (by norm_num)) ⟨trivial, trivial⟩ ⟨dip_above, peak_above⟩ fun hq => by
      have := dip_peak_joint.atLeast_iff.1 hq
      norm_num at this

/-- **A common-clock reading separates the two pairs**: at time `2` the second history of the first pair visits
level `6` only, that of the second pair level `10` only. -/
theorem clock_reading_separates :
    (∀ v, dip.hist.Visits 2 v → v.level = 6) ∧ (∀ v, peak.hist.Visits 2 v → v.level = 10) := by
  constructor
  · intro v hv
    rcases (dip_visits_iff 2 v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
    · rw [dipDown_level]; norm_num
    · rw [dipUp_level]; norm_num
    · norm_num at e
  · intro v hv
    rcases (peak_visits_iff 2 v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
    · rw [peakUp_level]; norm_num
    · rw [peakDown_level]; norm_num
    · norm_num at e

end

end ASIInterp.Dynamics17.Basin
