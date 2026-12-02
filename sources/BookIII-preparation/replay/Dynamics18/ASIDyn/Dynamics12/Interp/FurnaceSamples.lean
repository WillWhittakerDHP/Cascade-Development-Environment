import ASIDyn.Dynamics12.Interp.FurnaceRecord

/-!
# ASIDyn.Dynamics12.Interp.FurnaceSamples — sampled burner readings carry their sample times only

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics12 interpretation.  Model, witnesses and questions of `FurnaceModel`, `FurnaceWitness` and
`FurnaceRecord`, unchanged.  This leaf can be dropped without touching the others.

A sample of the burner at a time `t` records whether some reading at `t` has the burner firing.

## One schedule (the commissioned missed-sample control)

* `positive_sample_settles`: one firing reading at any time gives `EverFired`, in any word.
* `sample_miss_conflates`: burner samples at minutes 0, 1, 5, 10, 15 are all negative in both commissioned
  histories, so that sampled record conflates them.  `negative_samples_no_absence`: for that schedule,
  negative samples give no absence.
* `hit_separates`: a sample at minute 3 separates the pair.

## Every finite schedule

(Adopted from the separated review, `REVIEW_DYN12_A`, probe `P06`, and its delta check, probe `Q06`.)

* `wSpan a b`: idle to `a`; `attempt` and `ignite` at `a`; firing on `[a, b]`; `shutdown` at `b`; lockout to 15.
  `span_off`, `span_insp`, `span_on_iff`: a burner-off-start history with the common inspection record that has
  a firing reading exactly at the times of `[a, b]`.
* `gap`: a finite list of times misses some closed interval with nonempty interior inside any `[l, u]`, `l < u`.
* `span_firedSpan_iff`: `wSpan a b` fired over a positive span, in the every-side sense of
  `FurnaceRecord.FiredSpan`, exactly when `a < b`.  (`a = b` is the flash.)
* `every_schedule_misses`, `every_schedule_conflates`, `every_schedule_conflates_span`,
  `no_schedule_gives_absence`: for EVERY finite list of sample times there is such a history with `a < b` that
  is negative at every sample.  So no finite schedule of burner samples, even added to the inspection record,
  determines whether the burner fired (some side) or fired over a positive span, and no finite schedule of
  negative samples gives absence.

A sampled record carries its sample times only.  The ignition log of `FurnaceRecord` reaches every time
because it is a record of operations and law S says nothing changes between operations.

Scope.  One declared model.  The general result uses that the model lets the firing interval be placed
anywhere in `[0, 15]`; nothing is compelled (see `FurnaceModel`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Furnace

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.RecordBridge ASIMath.Dynamics.Readings
  ASIMath.Dynamics.ActualHistory
open Cascade.Determination (Determines Conflates not_determines_of_conflates)

noncomputable section

/-! ## One schedule -/

/-- The burner samples at the listed times: for each, whether some reading there has the burner firing. -/
def sample (S : List ℝ) (w : Word) : List Prop := S.map (fun t => SomeAt On w t)

/-- Sample times that miss the firing interval `[2, 4]`. -/
def missTimes : List ℝ := [0, 1, 5, 10, 15]

/-- **A witnessed firing reading establishes that the burner fired**, in any word. -/
theorem positive_sample_settles {w : Word} {t : ℝ} (h : SomeAt On w t) : EverFired w := ⟨t, h⟩

theorem sample_miss_eq : sample missTimes wFire = sample missTimes wFail := by
  have e : ∀ t : ℝ, ¬ (2 ≤ t ∧ t ≤ 4) → SomeAt On wFire t = SomeAt On wFail t := fun t ht =>
    propext ⟨fun h => absurd (fire_on_iff.1 h) ht, fun h => absurd (sometime_of_someAt h) fail_never⟩
  show [SomeAt On wFire 0, SomeAt On wFire 1, SomeAt On wFire 5, SomeAt On wFire 10, SomeAt On wFire 15] =
    [SomeAt On wFail 0, SomeAt On wFail 1, SomeAt On wFail 5, SomeAt On wFail 10, SomeAt On wFail 15]
  rw [e 0 (by norm_num), e 1 (by norm_num), e 5 (by norm_num), e 10 (by norm_num), e 15 (by norm_num)]

/-- **Missed-sample control.**  Five negative burner samples do not separate the pair. -/
theorem sample_miss_conflates :
    Conflates (fun p : {w : Word // OffStart w} => p.1) (sample missTimes) EverFired :=
  ⟨⟨wFire, fire_off⟩, ⟨wFail, fail_off⟩, fun h => fail_never (Eq.mp h fire_ever), sample_miss_eq⟩

/-- In `wFire` every listed sample is negative. -/
theorem fire_missed {t : ℝ} (ht : t ∈ missTimes) : ¬ SomeAt On wFire t := by
  intro hs
  obtain ⟨h1, h2⟩ := fire_on_iff.1 hs
  have hm : t = 0 ∨ t = 1 ∨ t = 5 ∨ t = 10 ∨ t = 15 := by
    simpa [missTimes] using ht
  rcases hm with e | e | e | e | e <;> linarith

/-- For this schedule, negative samples give no absence. -/
theorem negative_samples_no_absence :
    ¬ ∀ w : Word, OffStart w → (∀ t ∈ missTimes, ¬ SomeAt On w t) → ¬ EverFired w :=
  fun h => h wFire fire_off (fun _ ht => fire_missed ht) fire_ever

/-- A sample inside the firing interval separates the pair. -/
theorem hit_separates : sample [3] wFire ≠ sample [3] wFail := by
  intro h
  have h' : [SomeAt On wFire 3] = [SomeAt On wFail 3] := h
  have e : SomeAt On wFire 3 = SomeAt On wFail 3 := (List.cons.inj h').1
  exact fail_never ⟨3, Eq.mp e (fire_on_iff.2 ⟨by norm_num, by norm_num⟩)⟩

/-! ## Every finite schedule -/

/-- Idle to `a`; attempt and ignite at `a`; fire on `[a, b]`; shut down at `b`; lockout to 15. -/
def wSpan (a b : ℝ) : Word :=
  [OpPiece.seg 0 a (fun _ => s0), OpPiece.evt a Op.attempt s0 s1, OpPiece.evt a Op.ignite s1 sR,
    OpPiece.seg a b (fun _ => sR), OpPiece.evt b Op.shutdown sR sL, OpPiece.seg b 15 (fun _ => sL)]

theorem span_off {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 15) : OffStart (wSpan a b) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, s0, sL, rfl,
    real_rest s0_formed h0 (real_evt ev_attempt (real_evt ev_ignite (real_rest sR_formed hab
      (real_evt ev_shutdown (real_rest sL_formed hb (real_nil sL_formed))))))⟩

theorem reads_span {a b t : ℝ} {k : Pres} : Reads (wSpan a b) t k ↔
    (0 ≤ t ∧ t ≤ a ∧ s0 = k) ∨ (t = a ∧ (k = s0 ∨ k = s1)) ∨ (t = a ∧ (k = s1 ∨ k = sR)) ∨
      (a ≤ t ∧ t ≤ b ∧ sR = k) ∨ (t = b ∧ (k = sR ∨ k = sL)) ∨ (b ≤ t ∧ t ≤ 15 ∧ sL = k) ∨ False := Iff.rfl

/-- Every reading of `wSpan a b` is `s0`, `s1` or `sL`, or it is `sR` at a time of `[a, b]`. -/
theorem span_states {a b t : ℝ} {k : Pres} (hab : a ≤ b) (h : Reads (wSpan a b) t k) :
    (k = s0 ∨ k = s1 ∨ k = sL) ∨ (k = sR ∧ a ≤ t ∧ t ≤ b) := by
  rcases reads_span.1 h with ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨ht, e | e⟩ | ⟨h1, h2, e⟩ | ⟨ht, e | e⟩ |
    ⟨-, -, e⟩ | h
  · exact Or.inl (Or.inl e.symm)
  · exact Or.inl (Or.inl e)
  · exact Or.inl (Or.inr (Or.inl e))
  · exact Or.inl (Or.inr (Or.inl e))
  · exact Or.inr ⟨e, ht.ge, ht.le.trans hab⟩
  · exact Or.inr ⟨e.symm, h1, h2⟩
  · exact Or.inr ⟨e, hab.trans ht.ge, ht.le⟩
  · exact Or.inl (Or.inr (Or.inr e))
  · exact Or.inl (Or.inr (Or.inr e.symm))
  · exact h.elim

theorem span_on_iff {a b t : ℝ} (hab : a ≤ b) : SomeAt On (wSpan a b) t ↔ a ≤ t ∧ t ≤ b := by
  constructor
  · intro h
    obtain ⟨k, hr, hk⟩ := h
    rcases span_states hab hr with (rfl | rfl | rfl) | ⟨-, h1, h2⟩
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact ⟨h1, h2⟩
  · intro h
    exact ⟨sR, reads_span.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2, rfl⟩)))), rfl⟩

theorem span_fields {a b t : ℝ} {k : Pres} (hab : a ≤ b) (h : Reads (wSpan a b) t k) :
    k.call = true ∧ k.hot = false := by
  rcases span_states hab h with (rfl | rfl | rfl) | ⟨rfl, -, -⟩
  all_goals exact ⟨rfl, rfl⟩

theorem span_insp {a b : ℝ} (hab : a ≤ b) : inspRec (wSpan a b) = commonRec :=
  inspRec_iff.2 ⟨fun _ _ _ _ hr => (span_fields hab hr).1, fun _ hr => (span_fields hab hr).2⟩

/-- Strictly inside `(a, b)` the only reading of `wSpan a b` is `sR`. -/
theorem span_interior {a b t : ℝ} {k : Pres} (h1 : a < t) (h2 : t < b) (hr : Reads (wSpan a b) t k) :
    k = sR := by
  rcases reads_span.1 hr with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, e⟩ | ⟨h, -⟩ | ⟨h, -, -⟩ | h
  · linarith
  · linarith
  · linarith
  · exact e.symm
  · linarith
  · linarith
  · exact h.elim

/-- **`wSpan a b` fired over a positive span, every side, exactly when `a < b`.** -/
theorem span_firedSpan_iff {a b : ℝ} (hab : a ≤ b) : FiredSpan (wSpan a b) ↔ a < b := by
  constructor
  · intro h
    obtain ⟨s, t, hst, hu⟩ := h
    have h1 := ((span_on_iff hab).1 (hu s (le_refl s) (le_of_lt hst)).2).1
    have h2 := ((span_on_iff hab).1 (hu t (le_of_lt hst) (le_refl t)).2).2
    linarith
  · intro h
    refine ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, fun u h1 h2 => ?_⟩
    refine ⟨fun k hr => ?_, (span_on_iff hab).2 ⟨by linarith, by linarith⟩⟩
    rw [span_interior (by linarith) (by linarith) hr]
    exact (rfl : sR.burner = true)

/-- **A finite list of times misses a closed interval with nonempty interior inside any `[l, u]`, `l < u`.** -/
theorem gap : ∀ (S : List ℝ) (l u : ℝ), l < u →
    ∃ a b : ℝ, l ≤ a ∧ a < b ∧ b ≤ u ∧ ∀ t ∈ S, ¬ (a ≤ t ∧ t ≤ b)
  | [], l, u, h => ⟨l, u, le_refl l, h, le_refl u, fun _ ht => by cases ht⟩
  | s :: S, l, u, h => by
    obtain ⟨a, b, hla, hab, hbu, hS⟩ := gap S l u h
    by_cases hs : s < (a + b) / 2
    · refine ⟨(a + b) / 2, b, by linarith, by linarith, hbu, fun t ht => ?_⟩
      rcases List.mem_cons.1 ht with e | ht'
      · intro h12
        rw [e] at h12
        linarith [h12.1]
      · intro h12
        exact hS t ht' ⟨by linarith [h12.1], h12.2⟩
    · refine ⟨a, (a + (a + b) / 2) / 2, hla, by linarith, by linarith, fun t ht => ?_⟩
      rcases List.mem_cons.1 ht with e | ht'
      · intro h12
        rw [e] at h12
        linarith [h12.2]
      · intro h12
        exact hS t ht' ⟨h12.1, by linarith [h12.2]⟩

/-- **Every finite schedule is missed by a lawful firing on an interval `[a, b]`, `a < b`, with the common
inspection record.**  (That it is a positive span in the every-side sense is `span_firedSpan_iff`.) -/
theorem every_schedule_misses (S : List ℝ) :
    ∃ a b : ℝ, a < b ∧ OffStart (wSpan a b) ∧ inspRec (wSpan a b) = commonRec ∧
      (∀ u, a ≤ u → u ≤ b → SomeAt On (wSpan a b) u) ∧ (∀ t ∈ S, ¬ SomeAt On (wSpan a b) t) := by
  obtain ⟨a, b, h0, hab, hb, hS⟩ := gap S 0 15 (by norm_num)
  exact ⟨a, b, hab, span_off h0 (le_of_lt hab) hb, span_insp (le_of_lt hab),
    fun u h1 h2 => (span_on_iff (le_of_lt hab)).2 ⟨h1, h2⟩,
    fun t ht h => hS t ht ((span_on_iff (le_of_lt hab)).1 h)⟩

/-- **No finite schedule of burner samples, added to the inspection record, determines whether the burner
fired.** -/
theorem every_schedule_conflates (S : List ℝ) :
    Conflates (fun p : {w : Word // OffStart w} => p.1) (fun w => (inspRec w, sample S w)) EverFired := by
  obtain ⟨a, b, hab, hoff, hrec, hon, hmiss⟩ := every_schedule_misses S
  refine ⟨⟨wSpan a b, hoff⟩, ⟨wFail, fail_off⟩,
    fun h => fail_never (Eq.mp h ⟨a, hon a (le_refl a) (le_of_lt hab)⟩), ?_⟩
  show (inspRec (wSpan a b), sample S (wSpan a b)) = (inspRec wFail, sample S wFail)
  have e : sample S (wSpan a b) = sample S wFail := by
    show S.map _ = S.map _
    apply List.map_congr_left
    intro t ht
    exact propext ⟨fun h => absurd h (hmiss t ht), fun h => absurd (sometime_of_someAt h) fail_never⟩
  rw [e, hrec, insp_fail]

/-- **The same for "fired over a positive span".** -/
theorem every_schedule_conflates_span (S : List ℝ) :
    Conflates (fun p : {w : Word // OffStart w} => p.1) (fun w => (inspRec w, sample S w)) FiredSpan := by
  obtain ⟨a, b, hab, hoff, hrec, -, hmiss⟩ := every_schedule_misses S
  refine ⟨⟨wSpan a b, hoff⟩, ⟨wFail, fail_off⟩,
    fun h => fail_not_span (Eq.mp h ((span_firedSpan_iff (le_of_lt hab)).2 hab)), ?_⟩
  show (inspRec (wSpan a b), sample S (wSpan a b)) = (inspRec wFail, sample S wFail)
  have e : sample S (wSpan a b) = sample S wFail := by
    show S.map _ = S.map _
    apply List.map_congr_left
    intro t ht
    exact propext ⟨fun h => absurd h (hmiss t ht), fun h => absurd (sometime_of_someAt h) fail_never⟩
  rw [e, hrec, insp_fail]

/-- **For every finite schedule, negative samples give no absence.** -/
theorem no_schedule_gives_absence (S : List ℝ) :
    ¬ ∀ w : Word, OffStart w → (∀ t ∈ S, ¬ SomeAt On w t) → ¬ EverFired w := by
  obtain ⟨a, b, hab, hoff, -, hon, hmiss⟩ := every_schedule_misses S
  exact fun h => h _ hoff hmiss ⟨a, hon a (le_refl a) (le_of_lt hab)⟩

end

end ASIInterp.Dynamics.Furnace
