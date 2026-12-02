import ASIDyn.Dynamics01.Interp.ThermalWitness

/-!
# ASIDyn.Dynamics01.Interp.ThermalScope — what the Dynamics01 thermal witnesses do NOT show

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics01 interpretation.  Added after the separated review (REVIEW_DYN01_A, findings 3, 4, 11): these scope checks
and their proofs are the reviewer's probes `ThermalChecks.lean` and `Generic.lean`, adopted.

The separations of `ThermalWitness` (`idle_interleaving_fails`, `no_idle_route_at_instant`,
`passive_step_not_instant_run`) are at ONE INSTANT and for the supplied history.  In the declared model:

* `idle_positive_span_route`: the SAME two event presents are joined by a positive-span run of the inherited
  idle-partner `pairDyn`, with no passive event: lower the hot-side reference to `0`, install the branch there (the
  supplied value is `0` before and after, so the passive present may be held), raise the reference again.  So the
  shared event is not needed for reachability of the after-present; it is needed for the supplied history
  (`ThermalWitness.supplied_history_not_idle`).
* `jump_inside_segment`: the segment law has no continuity condition; a jump of the hot-side reference inside ONE
  joint segment re-forms the passive junction `6/5 → 4/5` on its kept bearer with no event.
* `passDyn_run_across_event`: one segment of the passive dynamics over `[0, 2]` joins the passive start and end of
  the witnessed history.
* `split_invisible_to_formation`: formation of a junction does not distinguish the splits `(1, 3)` and `(2, 2)` at
  any reference; the operative difference shown in `ThermalWitness` is the derived readout `Junction.flows`.
* `xX_fine_key_ne`: the blocked start does not have the fine joint key of the witnessed start (no clash with
  `thermal_opFitAt`).

Consequence for reading the witnesses.  In this model an event is forced by the INITIATOR's installed change (a
segment cannot change a bearer); the passive change at the instant is of a kind the passive segment law already
admits.  A model in which the passive change itself forces an event needs a regularity law on segments (for example
the accepted `RBoundLaw`); that is not built here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal.ThermalScope

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIInterp.Dynamics.Thermal

noncomputable section

/-- The blocked start does not have the fine joint key of the witnessed start. -/
theorem xX_fine_key_ne : thermal.conn.key xX ≠ thermal.conn.key (pA₁ 1) := by
  rw [pA₁_one]
  intro h
  have h1 : (5 : ℝ) = 0 := congrArg (fun k : JKey × JKey => k.2.lo) h
  norm_num at h1

/-- **The same two presents ARE joined by a positive-span run of the inherited idle-partner `pairDyn`.** -/
theorem idle_positive_span_route :
    Run thermal.conn.pair 1 3 (solve βi 12, solve βA 6) (solve (βi.add 1) 12, solve βA 4) := by
  -- segment on [1,2]: hot-side reference 12·(2 − t)
  have adm1 : thermal.conn.pair.L.Adm 1 2 (pairSeg βi βA (fun t => 12 * (2 - t))) :=
    pairSeg_adm βi_inst βA_inst _
      (fun t h1 h2 => by
        show (0 : ℝ) ≤ 12 * (2 - t) ∧ 12 * (2 - t) ≤ 100
        constructor <;> nlinarith)
      (fun t h1 h2 => by
        show (0 : ℝ) ≤ (solve βi (12 * (2 - t))).T ∧ (solve βi (12 * (2 - t))).T ≤ 100
        rw [Ti]
        constructor <;> nlinarith)
  have s1 : pairSeg βi βA (fun t => 12 * (2 - t)) 1 = (solve βi 12, solve βA 6) := by
    show (solve βi (12 * (2 - 1)), solve βA (solve βi (12 * (2 - 1))).T) = _
    have e : (12 : ℝ) * (2 - 1) = 12 := by norm_num
    rw [e, Ti]
    norm_num
  have e1 : pairSeg βi βA (fun t => 12 * (2 - t)) 2 = (solve βi 0, solve βA 0) := by
    show (solve βi (12 * (2 - 2)), solve βA (solve βi (12 * (2 - 2))).T) = _
    have e : (12 : ℝ) * (2 - 2) = 0 := by norm_num
    rw [e, Ti]
    norm_num
  have r1 : Run thermal.conn.pair 1 2 (solve βi 12, solve βA 6) (solve βi 0, solve βA 0) := by
    have := Run.seg (D := thermal.conn.pair) (by norm_num : (1 : ℝ) ≤ 2) adm1
    rwa [s1, e1] at this
  -- the idle-partner event at reference 0: the initiator installs the branch, the passive present is HELD
  have fx : thermal.conn.Φ (solve βi 0, solve βA 0) :=
    pair_formed βi_inst βA_inst (by show (0 : ℝ) ≤ 0; norm_num) (by show (0 : ℝ) ≤ 100; norm_num)
      (by show (0 : ℝ) ≤ 0; norm_num) (by show (0 : ℝ) ≤ 100; norm_num) (by rw [Ti]; norm_num)
  have fy : thermal.conn.Φ (solve (βi.add 1) 0, solve βA 0) :=
    pair_formed βi'_inst βA_inst (by show (0 : ℝ) ≤ 0; norm_num) (by show (0 : ℝ) ≤ 100; norm_num)
      (by show (0 : ℝ) ≤ 0; norm_num) (by show (0 : ℝ) ≤ 100; norm_num) (by rw [Ti']; norm_num)
  have hop : OpRel op (solve βi 0) (solve (βi.add 1) 0) := op_intro one_pos ((thermal_Φ_iff _).1 fx).1
  have ev : thermal.conn.pair.E (solve βi 0, solve βA 0) (solve (βi.add 1) 0, solve βA 0) :=
    ⟨Or.inl ⟨⟨op, hop⟩, rfl⟩, fx, fy⟩
  -- segment on [2,3]: hot-side reference 12·(t − 2)
  have adm2 : thermal.conn.pair.L.Adm 2 3 (pairSeg (βi.add 1) βA (fun t => 12 * (t - 2))) :=
    pairSeg_adm βi'_inst βA_inst _
      (fun t h1 h2 => by
        show (0 : ℝ) ≤ 12 * (t - 2) ∧ 12 * (t - 2) ≤ 100
        constructor <;> nlinarith)
      (fun t h1 h2 => by
        show (0 : ℝ) ≤ (solve (βi.add 1) (12 * (t - 2))).T ∧ (solve (βi.add 1) (12 * (t - 2))).T ≤ 100
        rw [Ti']
        constructor <;> nlinarith)
  have s2 : pairSeg (βi.add 1) βA (fun t => 12 * (t - 2)) 2 = (solve (βi.add 1) 0, solve βA 0) := by
    show (solve (βi.add 1) (12 * (2 - 2)), solve βA (solve (βi.add 1) (12 * (2 - 2))).T) = _
    have e : (12 : ℝ) * (2 - 2) = 0 := by norm_num
    rw [e, Ti']
    norm_num
  have e2 : pairSeg (βi.add 1) βA (fun t => 12 * (t - 2)) 3 = (solve (βi.add 1) 12, solve βA 4) := by
    show (solve (βi.add 1) (12 * (3 - 2)), solve βA (solve (βi.add 1) (12 * (3 - 2))).T) = _
    have e : (12 : ℝ) * (3 - 2) = 12 := by norm_num
    rw [e, Ti']
    norm_num
  have r2 : Run thermal.conn.pair 2 3 (solve (βi.add 1) 0, solve βA 0) (solve (βi.add 1) 12, solve βA 4) := by
    have := Run.seg (D := thermal.conn.pair) (by norm_num : (2 : ℝ) ≤ 3) adm2
    rwa [s2, e2] at this
  exact Run.seq (Run.seq r1 (Run.ev ev)) r2

/-- **A jump inside a segment.**  With hot-side reference `12` up to `t = 1` and `8` after, one joint segment over
`[0, 2]` takes the passive junction from `solve βA 6` to `solve βA 4` on its kept bearer, with no event. -/
theorem jump_inside_segment :
    thermal.conn.dyn.L.Adm 0 2 (pairSeg βi βA (fun t => if t ≤ 1 then 12 else 8)) ∧
      (pairSeg βi βA (fun t => if t ≤ 1 then 12 else 8) 1).2 = solve βA 6 ∧
      (pairSeg βi βA (fun t => if t ≤ 1 then 12 else 8) 2).2 = solve βA 4 := by
  refine ⟨pairSeg_adm βi_inst βA_inst _ (fun t h1 h2 => ?_) (fun t h1 h2 => ?_), ?_, ?_⟩
  · show (0 : ℝ) ≤ (if t ≤ 1 then (12 : ℝ) else 8) ∧ (if t ≤ 1 then (12 : ℝ) else 8) ≤ 100
    split <;> constructor <;> norm_num
  · show (0 : ℝ) ≤ (solve βi (if t ≤ 1 then (12 : ℝ) else 8)).T ∧
      (solve βi (if t ≤ 1 then (12 : ℝ) else 8)).T ≤ 100
    rw [Ti]
    split <;> constructor <;> norm_num
  · show solve βA (solve βi (if (1 : ℝ) ≤ 1 then (12 : ℝ) else 8)).T = solve βA 6
    rw [Ti]
    norm_num
  · show solve βA (solve βi (if (2 : ℝ) ≤ 1 then (12 : ℝ) else 8)).T = solve βA 4
    rw [Ti]
    norm_num

/-- **One passive segment across the event.**  The passive dynamics joins the passive start and end of the witnessed
history by a single segment over `[0, 2]` (its reference jumps at `t = 1`). -/
theorem passDyn_run_across_event : Run passDyn 0 2 (pA₁ 0).2 (pA₂ 2).2 := by
  let r : ℝ → ℝ := fun t => if t < 1 then (solve βi (h₁ t)).T else (solve (βi.add 1) (h₂ t)).T
  have adm : passDyn.L.Adm 0 2 (fun t => solve βA (r t)) :=
    quasi_adm βA_inst r (fun t h1 h2 => by
      show (0 : ℝ) ≤ (if t < 1 then (solve βi (h₁ t)).T else (solve (βi.add 1) (h₂ t)).T) ∧
        (if t < 1 then (solve βi (h₁ t)).T else (solve (βi.add 1) (h₂ t)).T) ≤ 100
      rw [Ti, Ti']
      have e1 : h₁ t = 6 + 6 * t := rfl
      have e2 : h₂ t = 9 + 3 * t := rfl
      rw [e1, e2]
      split <;> constructor <;> linarith)
  have s : solve βA (r 0) = (pA₁ 0).2 := by
    show solve βA (if (0 : ℝ) < 1 then (solve βi (h₁ 0)).T else (solve (βi.add 1) (h₂ 0)).T) =
      solve βA (solve βi (h₁ 0)).T
    rw [if_pos (one_pos : (0 : ℝ) < 1)]
  have e : solve βA (r 2) = (pA₂ 2).2 := by
    show solve βA (if (2 : ℝ) < 1 then (solve βi (h₁ 2)).T else (solve (βi.add 1) (h₂ 2)).T) =
      solve βA (solve (βi.add 1) (h₂ 2)).T
    rw [if_neg (by norm_num)]
  have := Run.seg (D := passDyn) (by norm_num : (0 : ℝ) ≤ 2) adm
  rwa [s, e] at this

/-- **The split is invisible to formation**: the same reference and temperature form a junction on the split
`(1, 3)` exactly when they do on `(2, 2)`. -/
theorem split_invisible_to_formation (r T : ℝ) :
    (⟨βA, r, T⟩ : Junction).Formed ↔ (⟨βB, r, T⟩ : Junction).Formed := by
  constructor
  · intro h
    exact Junction.Formed.transport (z := ⟨βA, r, T⟩) h βB_inst sameSum_BA
  · intro h
    exact Junction.Formed.transport (z := ⟨βB, r, T⟩) h βA_inst sameSum_BA.symm

end

end ASIInterp.Dynamics.Thermal.ThermalScope
