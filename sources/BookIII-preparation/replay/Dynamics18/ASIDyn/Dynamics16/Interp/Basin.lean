import ASIDyn.Dynamics16.Math.HistDuration
import ASIDyn.Dynamics13.Interp.Basin

/-!
# ASIDyn.Dynamics16.Interp.Basin — time above a level in a varying history

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics16 interpretation.  A declared model; nothing here describes a physical basin.

## Model

The Dynamics13 basin `basin 2 false` (rate bound `2`, no `dump`), unchanged, over `[0, 4]`: the model
`BM := histModel (basin 2 false) (BEv false) 0 4`.  The condition is `Above θ`: the level is at least `θ`.
The inherited pair: `steadyOpen` holds level `10`; `dip` falls from `10` to `6` on `[0, 2]` and rises back to `10`
on `[2, 4]`.  Both are admissible, both have the empty typed log, both have the endpoint pair `(o10, o10)`.

## Results

| claim | declaration |
|---|---|
| `steadyOpen` spends `4` above `8` | `steady_above` |
| `dip` spends `2` above `8`: `[0, 1]` and `[3, 4]` | `dip_above` |
| same span, same endpoints, same (empty) typed log, unequal times | `same_log_same_ends_unequal` |
| the crossings at `1` and `3` add nothing: "at least `8`" and "above `8`" have the same time | `dip_strict_above` |
| within-segment behaviour is decisive: the condition is not constant on `dip`'s segments | `dip_not_segConst` |
| the segment scan at threshold `9` gives `2`; the time is `1` (at `8` it happens to give the right `2`) | `scan_wrong_at_nine` |
| the time is read off the retained level readings | `above_from_seen`, `dip_above_seen` |
| endpoints and log: "at least `3` above `8`" mixed | `endsAndLog_mixed` |
| rate law and start reading: "at least `1` above `8`" determined true | `start_determines_one` |
| one more reading, the span floor `8`: "at least `3`" determined true | `floor_determines_three` |

**What the result uses.**  The amounts are computed from the declared profiles (`dipDown`, `dipUp`), which give the
certificate's pieces; `above_from_seen` then transports each amount, unchanged, to the at-time level readings of
the retained record on the open window.  The certificate is the regularity
premise: nothing here says that every admissible history of `basin 2 false` has a duration for `Above 8`.  The
questions use `AtLeast`, which is defined for every history; on a history with no certificate a "no" would mean
only that no certified part reaches `τ`, and every "no" here is on a certified case.  The endpoint pair, the typed log and the start
reading lose the amount; the rate law with the start reading recovers a lower bound on `[0, 1]` only.  A bound
from the stop reading backwards in time is not proved here.  The span floor reading in `floor_determines_three`
is close to the question itself (the condition held throughout); it shows the readings that suffice, not a
cheap instrument.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics16.Basin

open ASIMath ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics13.Basin

noncomputable section

/-- The level is at least `θ`. -/
def Above (θ : ℝ) (v : Pres) : Prop := θ ≤ v.level

/-- The level is strictly above `θ`. -/
def StrictAbove (θ : ℝ) (v : Pres) : Prop := θ < v.level

instance (θ : ℝ) : DecidablePred (Above θ) := fun v => inferInstanceAs (Decidable (θ ≤ v.level))

/-- The model: actual histories of `basin 2 false` over `[0, 4]`. -/
abbrev BM : Model (Case 2 false) := histModel (basin 2 false) (BEv false) 0 4

theorem dipDown_level (t : ℝ) : (dipDown t).level = 10 + -2 * t := rfl
theorem dipUp_level (t : ℝ) : (dipUp t).level = 2 + 2 * t := rfl

theorem dip_visits_iff (t : ℝ) (v : Pres) :
    dip.hist.Visits t v ↔ (0 ≤ t ∧ t ≤ 2 ∧ v = dipDown t) ∨ (2 ≤ t ∧ t ≤ 4 ∧ v = dipUp t) ∨ (t = 4 ∧ v = dipUp 4) :=
  Iff.rfl

/-! ## The amounts -/

/-- **`steadyOpen` spends the whole span above `8`.** -/
theorem steady_above : steadyOpen.hist.TimeIn (Above 8) 0 4 4 :=
  (Dur.full (S := steadyOpen.hist.timesAny (Above 8)) (by norm_num) fun t h1 h2 =>
    ⟨o10, Or.inl ⟨le_of_lt h1, le_of_lt h2, rfl⟩, show (8 : ℝ) ≤ 10 by norm_num⟩).of_eq (by norm_num)

/-- **`dip` spends `2` above `8`.**  Pieces `[0, 1]` (in), `[1, 3]` (out), `[3, 4]` (in). -/
theorem dip_above : dip.hist.TimeIn (Above 8) 0 4 2 := by
  have p₁ : Dur (dip.hist.timesAny (Above 8)) 0 1 (1 - 0) := Dur.full (by norm_num) fun t h1 h2 =>
    ⟨dipDown t, (dip_visits_iff t _).2 (Or.inl ⟨le_of_lt h1, by linarith, rfl⟩),
      show (8 : ℝ) ≤ (dipDown t).level by rw [dipDown_level]; linarith⟩
  have p₂ : Dur (dip.hist.timesAny (Above 8)) 1 3 0 := Dur.empty (by norm_num) fun t h1 h2 ⟨v, hv, hp⟩ => by
    unfold Above at hp
    rcases (dip_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
    · rw [dipDown_level] at hp; linarith
    · rw [dipUp_level] at hp; linarith
    · linarith
  have p₃ : Dur (dip.hist.timesAny (Above 8)) 3 4 (4 - 3) := Dur.full (by norm_num) fun t h1 h2 =>
    ⟨dipUp t, (dip_visits_iff t _).2 (Or.inr (Or.inl ⟨by linarith, le_of_lt h2, rfl⟩)),
      show (8 : ℝ) ≤ (dipUp t).level by rw [dipUp_level]; linarith⟩
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)

/-- **The adverse pair**: same span, same endpoint pair, same (empty) typed log, times `4` and `2`. -/
theorem same_log_same_ends_unequal :
    steadyOpen.ops = [] ∧ dip.ops = [] ∧ steadyOpen.endpoints = dip.endpoints ∧
      steadyOpen.hist.TimeIn (Above 8) 0 4 4 ∧ dip.hist.TimeIn (Above 8) 0 4 2 :=
  ⟨rfl, rfl, steadyOpen_endpoints.trans dip_endpoints.symm, steady_above, dip_above⟩

/-- **The crossing instants add nothing**: "above `8`" has the same time as "at least `8`".  The two time sets
differ only at `1` and `3`. -/
theorem dip_strict_above : dip.hist.TimeIn (StrictAbove 8) 0 4 2 :=
  dip_above.modify_list [1, 3] fun t _ _ hl => by
    have h1 : t ≠ 1 := fun e => hl (e ▸ List.mem_cons_self)
    have h3 : t ≠ 3 := fun e => hl (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    constructor
    · rintro ⟨v, hv, hp⟩
      refine ⟨v, hv, lt_of_le_of_ne hp fun e => ?_⟩
      rcases (dip_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨rfl, rfl⟩
      · rw [dipDown_level] at e; exact h1 (by linarith)
      · rw [dipUp_level] at e; exact h3 (by linarith)
      · rw [dipUp_level] at e; norm_num at e
    · rintro ⟨v, hv, hp⟩
      exact ⟨v, hv, le_of_lt hp⟩

/-- **Within-segment behaviour is decisive**: on `dip`'s first segment the condition changes, so the premise of
the constant-segment scan fails. -/
theorem dip_not_segConst : ¬ dip.hist.SegConst (Above 8) := fun h => by
  have := (h.1 (3 / 2) (by norm_num) (by norm_num)).2 (show (8 : ℝ) ≤ (dipDown 0).level by
    rw [dipDown_level]; norm_num)
  unfold Above at this
  rw [dipDown_level] at this
  norm_num at this

/-- `dip` spends `1` at level at least `9`. -/
theorem dip_above_nine : dip.hist.TimeIn (Above 9) 0 4 1 := by
  have p₁ : Dur (dip.hist.timesAny (Above 9)) 0 (1 / 2) (1 / 2 - 0) := Dur.full (by norm_num) fun t h1 h2 =>
    ⟨dipDown t, (dip_visits_iff t _).2 (Or.inl ⟨le_of_lt h1, by linarith, rfl⟩),
      show (9 : ℝ) ≤ (dipDown t).level by rw [dipDown_level]; linarith⟩
  have p₂ : Dur (dip.hist.timesAny (Above 9)) (1 / 2) (7 / 2) 0 := Dur.empty (by norm_num)
    fun t h1 h2 ⟨v, hv, hp⟩ => by
      unfold Above at hp
      rcases (dip_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
      · rw [dipDown_level] at hp; linarith
      · rw [dipUp_level] at hp; linarith
      · linarith
  have p₃ : Dur (dip.hist.timesAny (Above 9)) (7 / 2) 4 (4 - 7 / 2) := Dur.full (by norm_num) fun t h1 h2 =>
    ⟨dipUp t, (dip_visits_iff t _).2 (Or.inr (Or.inl ⟨by linarith, le_of_lt h2, rfl⟩)),
      show (9 : ℝ) ≤ (dipUp t).level by rw [dipUp_level]; linarith⟩
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)

/-- **The segment scan, applied where its premise fails, is wrong**: at threshold `9` it reads each segment at its
start and gives `2`; the time is `1`. -/
theorem scan_wrong_at_nine : dip.hist.scan (Above 9) = 2 ∧ dip.hist.TimeIn (Above 9) 0 4 1 := by
  refine ⟨?_, dip_above_nine⟩
  show (if Above 9 (dipDown 0) then (2 : ℝ) - 0 else 0) + ((if Above 9 (dipUp 2) then (4 : ℝ) - 2 else 0) + 0) = 2
  have e₁ : Above 9 (dipDown 0) := show (9 : ℝ) ≤ (dipDown 0).level by rw [dipDown_level]; norm_num
  have e₂ : ¬ Above 9 (dipUp 2) := show ¬ (9 : ℝ) ≤ (dipUp 2).level by rw [dipUp_level]; norm_num
  rw [ite_eq_left e₁, ite_eq_right e₂]
  norm_num

/-! ## Recovery from the retained level readings -/

/-- The retained key: the level. -/
def lvl (x : Pres) : ℝ := x.level

/-- **Time above `θ` is read off the retained level readings** through the `at` window. -/
theorem above_from_seen {θ : ℝ} (h : Case 2 false) {s e d : ℝ} :
    h.hist.TimeIn (Above θ) s e d ↔ Dur ((h.hist.retained lvl).timesSeen (fun k => θ ≤ k)) s e d :=
  Hist.timeIn_iff_seen lvl h.hist fun _ => Iff.rfl

theorem dip_above_seen : Dur ((dip.hist.retained lvl).timesSeen (fun k => 8 ≤ k)) 0 4 2 :=
  (above_from_seen dip).1 dip_above

/-! ## What a record determines -/

/-- **Question**: at least `τ` of `[0, 4]` is spent at level at least `8`.  Defined for every case; on a case with
no certificate a "no" means only that no certified part reaches `τ`.  Every "no" below is on a certified case. -/
def aboveAtLeast (τ : ℝ) (h : Case 2 false) : Prop := AtLeast (h.hist.timesAny (Above 8)) 0 4 τ

/-- The record: the endpoint pair is `(o10, o10)` and the typed log is empty. -/
def endsAndLog : Obs (Case 2 false) := fun h => h.endpoints = (o10, o10) ∧ h.ops = []

/-- **Endpoints and log leave the time open.** -/
theorem endsAndLog_mixed : Mixed BM endsAndLog (aboveAtLeast 3) :=
  Mixed.intro steadyOpen dip trivial ⟨steadyOpen_endpoints, rfl⟩ (steady_above.atLeast_iff.2 (by norm_num))
    trivial ⟨dip_endpoints, rfl⟩ fun hq => by
      have := dip_above.atLeast_iff.1 hq
      norm_num at this

/-- **The rate law and the start reading give a lower bound**: on `[0, 1]` every visited level is at least
`10 − 2t ≥ 8` (inherited `maintenance`). -/
theorem start_determines_one : DeterminedTrue BM (startLevel 10) (aboveAtLeast 1) :=
  DeterminedTrue.intro steadyOpen trivial rfl fun h _ h0 =>
    AtLeast.of_sub (Dur.Icc (le_refl 0) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 4))
      (fun t h1 h2 ht => by
        obtain ⟨v, hv⟩ := Hist.visits_exists h.hist (le_of_lt h1) (le_of_lt h2)
        have hb := maintenance (ρ := 2) h (startLevel_iff.1 h0) hv
        exact ⟨v, hv, show (8 : ℝ) ≤ v.level by linarith [hb.1, ht.2]⟩)
      (by norm_num)

/-- **One more reading determines it**: with the span floor reading "every level read during `[0, 4]` is at least
`8`" (the Dynamics13 `floorThroughout`, a span all-read in Dynamics14 terms), the time is the whole span. -/
theorem floor_determines_three :
    DeterminedTrue BM (fun h => endsAndLog h ∧ floorThroughout 4 8 h) (aboveAtLeast 3) :=
  DeterminedTrue.intro steadyOpen trivial ⟨⟨steadyOpen_endpoints, rfl⟩, steadyOpen_floor⟩ fun h _ ho =>
    (Dur.full (S := h.hist.timesAny (Above 8)) (by norm_num : (0 : ℝ) ≤ 4) fun t h1 h2 => by
      obtain ⟨v, hv⟩ := Hist.visits_exists h.hist (le_of_lt h1) (le_of_lt h2)
      exact ⟨v, hv, ho.2 t v (le_of_lt h1) (le_of_lt h2) hv⟩).atLeast_iff.2 (by norm_num)

end

end ASIInterp.Dynamics16.Basin
