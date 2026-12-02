import ASIDyn.Dynamics13.Math.History
import ASIMath.Context
import ASIMath.RealRate

/-!
# ASIDyn.Dynamics13.Interp.Furnace — a call for heat, a cool reading, and "did the burner ever fire?"

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 interpretation.  A declared model; nothing here describes an installed appliance.

## Declared model (time `ℝ`, read as minutes)

A present `Pres` has three channels: `call` (the thermostat call, a Boolean), `phase` (`idle`, `trial`, `burning`,
`lockout`) and `temp` (the supply-air temperature, a real number).

* **Operations** `FOp` with typed steps `FEv`:

  | operation | needs | leaves |
  |---|---|---|
  | `attempt` | call on, phase `idle` | phase `trial` |
  | `fire` | phase `trial` | phase `burning` |
  | `fail` | phase `trial` | phase `lockout` |
  | `shutdown` | phase `burning` | phase `lockout` |
  | `release` (the thermostat stops calling) | call on, any phase | call off, phase `idle` |

  Every step keeps `temp`, and every step other than `release` keeps `call` (`fEv_keeps`).  No step turns the call
  on (`fEv_call_off`).  `FOp.target` tabulates the phase a step leaves (`fEv_target`).
* **Segment law** `segLaw`, one law for every history of the file: `call` and `phase` are constant on a segment
  (inherited `ConstOn`); `temp` changes by at most `10` per minute (inherited `RBoundLaw`); and the drift law
  `driftLaw`: the phase is constant on the segment, and `temp` is nondecreasing in time if that phase is `burning`
  and nonincreasing otherwise.  Phase constancy is repeated inside `driftLaw` so that it glues on its own.
* **Formation**: every present is formed.  **Events** of the dynamics: `fun x y => ∃ o, FEv o x y`.
* `furnace : Dyn ℝ Pres` is built by the inherited `Dyn.ofFormation`.

What the declared laws do NOT say.  There is no minimum heating rate: a burning segment whose temperature does not
rise is admissible (`burning_may_stay_level`).  There is no ambient floor: the cooling profile `cool` is admissible
on every interval (`cool_adm`), so the temperature may fall without bound.  There is no ignition timing: nothing
says when, or whether, a `trial` ends, and nothing limits the number of operations at one instant.  No operation
turns the call back on, and `lockout` is left only by `release`.  A `release` from `burning` ends the burning with
no `shutdown` operation.  The numbers `10`, `20`, `30`, `50`, `3` are declared, not measured.

What the temperature laws are used for.  The rate bound is used only to constrain witnesses: it appears in the
admissibility proofs of the profiles (`const_rate`, `heat_rate`, `cool_rate`) and in no conclusion.  The drift law
is used, beyond admissibility of witnesses, in exactly one finding: the not-cool finding `warm_determinedTrue`
(with its record-free form `warm_alone_determinedTrue`), through `seg_temp_not_rising`.

## Same entry points as every case

| | |
|---|---|
| cases | `FCase := HistCase furnace FEv 0 15`: actual labelled histories over `[0, 15]` |
| model | `M := histModelFrom furnace FEv 0 15 (· = x₀)`, declared start `x₀ = ⟨true, idle, 20⟩` |
| observations | `callThroughout` (call at every present visited in `[0, 15]`); `coolAt15` (probe `supplyAir`: subject "supply air", stamp `15`, resolution "cool iff below 30", report `true`); `record₀` is both |
| changed input | `flameAt τ`, `noFlameAt τ` (a sample of the phase at the instant `τ`, resolution `burning ↦ true`, every other phase `↦ false`); `HistCase.log` (a complete log); `noRelease` (interface `HistCase.never`); `supplyAir.reports false` (the other report of the supply-air probe) |
| questions | `everFired`: some timed operation of the history is `fire`.  `callAtStop`: the call is on at the stop present; on admissible cases this is the call entry restated (`callThroughout_iff_callAtStop`) |

## Results

| record | question | finding | controlling declaration |
|---|---|---|---|
| `record₀` | `everFired` | mixed (`record_mixed`) | interface `Mixed.intro`; witnesses `fired`, `failed` |
| no record (`Obs.none`) | `everFired` | mixed (`norecord_mixed`) | interface `Mixed.weaken` on `record_mixed` |
| `record₀` with a missed sample (`Obs.none`) | `everFired` | mixed (`missed_sample_mixed`) | interface `Mixed.weaken` |
| `record₀` and `flameAt 3` | `everFired` | determined true (`flame_determinedTrue`) | interface `DeterminedTrue.intro`, `HistCase.occurs_of_visit` (through `detection_checked`) |
| `flameAt 3` alone | `everFired` | determined true (`flame_alone_determinedTrue`) | the same |
| `record₀` and `noFlameAt 10` | `everFired` | mixed (`noFlame_mixed`) | interface `Mixed.intro`; same two witnesses |
| `noFlameAt 10` alone | `everFired` | mixed (`noFlame_alone_mixed`) | interface `Mixed.drop_left` on `noFlame_mixed` |
| `record₀` and the complete log of `failed` | `everFired` | determined false (`failedLog_determinedFalse`) | interface `determinedFalse_of_and_log` |
| the complete log of `failed` alone | `everFired` | determined false (`failedLog_alone_determinedFalse`) | interface `determinedFalse_of_log` |
| `record₀` and the complete log of `fired` | `everFired` | determined true (`firedLog_determinedTrue`) | interface `determinedTrue_of_and_log` |
| the complete log of `fired` alone | `everFired` | determined true (`firedLog_alone_determinedTrue`) | interface `determinedTrue_of_log` |
| both endpoint presents read exactly | `everFired` | mixed (`endpoints_mixed`) | interface `Mixed.intro`; `fired_endpoints` |
| `callThroughout` and a not-cool report (`supplyAir.reports false`) | `everFired` | determined true (`warm_determinedTrue`) | interface `DeterminedTrue.refine` on the next row |
| a not-cool report alone | `everFired` | determined true (`warm_alone_determinedTrue`) | interface `DeterminedTrue.intro`, `HistCase.occurs_of_visit` with the condition `Cold`; controlling premise: the drift law (`seg_temp_not_rising`), with `fEv_temp` and the start at `20` |
| `record₀` and `flameAt 15` | — | feasible (`burning_at_15_with_cool_reading`) | interface `Feasible.intro`; witness `still` |
| `callThroughout` and not `coolAt15` | — | feasible (`cool_excludes`) | interface `Feasible.intro`; witness `hot` |
| `coolAt15` and not `callThroughout` | — | feasible (`callEntry_excludes`) | interface `Feasible.intro`; witness `released` |
| `coolAt15` alone | `callAtStop` | mixed (`coolOnly_callAtStop_mixed`) | interface `Mixed.intro`; witnesses `failed`, `released` |
| `record₀` | `callAtStop` | determined true (`record_callAtStop`) | the question is the call entry restated (`callThroughout_iff_callAtStop`) |

`negative_sample_not_log`, `missed_sample_not_log`: a case compatible with the negative sample (or with no sample)
has operations other than those of `failed`.  `flame_and_noFlame_at_event`: at the instant of the `fire` step both
sample readings are compatible with `fired`.

## The starting record does not move the verdict on `everFired`

In this declared model the starting record `record₀` changes none of the findings on `everFired` listed in the table
below as "alone" rows.  The model alone is mixed
(`norecord_mixed`), and each changed-input finding holds with the starting record removed: the flame sample alone
determines the question true, the no-flame sample alone leaves it mixed, and each complete log alone determines it
(the four "alone" rows of the table).  The same holds for the not-cool report: `warm_alone_determinedTrue` does
not use the call entry.  One finding does change: the not-cool report alone determines the question true, and
together with the starting record, which contains the cool report of the same probe, it is an impossible record
(`warm_with_record_impossible`).  What the two entries of the record do exclude is shown separately:
`callEntry_excludes` and `cool_excludes`.

## The call entry: what it excludes, and what it amounts to

`released` is an admissible history with a `release` at minute 7.  It reads "cool" at minute 15 and is not
compatible with `callThroughout` (`released_not_callThroughout`, `callEntry_excludes`).  On admissible cases the
call entry is exactly the absence of a `release` (`callThroughout_iff_noRelease`): a case with no `release` has the
call on at every visited present (`callThroughout_of_noRelease`, interface `HistCase.occurs_of_visit`), and a
`release` step reaches a present with the call off that is visited at the step's time
(`noRelease_of_callThroughout`, interface `Hist.steps_visits`).

On admissible cases the call entry is also exactly one reading of the call at minute 15
(`callThroughout_iff_callAtStop`).  No declared operation turns the call back on (`fEv_call_off`), so a history
that contains a `release` stops with the call off (`release_stop_off`).  Here "call on throughout `[0, 15]`" has
the content of the endpoint reading "call on at minute 15" and no more.  `record_callAtStop` is therefore the
entry restated; it is not independent evidence that the interval entry carries weight.  A model with an operation
that restores the call would separate the interval entry from the endpoint reading.  This model has no such
operation.

## The four things kept apart

* the **call**: the channel `call`; on throughout `failed`, `fired`, `still` and `hot`, off from minute 7 in
  `released`;
* the **attempt**: the operation `attempt`; it occurred in `failed` and in `fired` (`failed_attempted`,
  `fired_attempted`);
* the **burner**: the phase `burning`; never visited in `failed` (`failed_never_burning`), visited at every instant of
  `[2, 5]` in `fired` (`fired_burning_span`), entered by the actual step `fired_step_fire` and left by
  `fired_step_shutdown`;
* the **observed response**: the supply-air report at minute 15.  It is tied to the burner in one direction only.
  A not-cool report implies that a `fire` occurred (`warm_fired`): outside `burning` the temperature does not rise
  (the drift law), steps keep the temperature, and the start is at `20`.  A cool report implies nothing about the
  burner: it is compatible with no `fire` (`failed_cool`), with a `fire` followed by a `shutdown` (`fired_cool`),
  and with the burner burning at minute 15 (`still`, `burning_at_15_with_cool_reading`), because the declared laws
  set no minimum heating rate.  The cool entry does exclude an admissible case (`hot`, `cool_excludes`).

## Dynamics07

`failed_attainable`, `fired_attainable`: the retained words of both witnesses are in Dynamics07's
`attain furnace FEv id 0 15 (fun _ => True) x₀`.  `attain_eq_answer_start`: at the full key that set is Dynamics07's
`answer`.  `attain_conflates_everFired`: the attainable set of the start is one record value for both witnesses and
they answer `everFired` differently.  The attainable set contains both futures; the question is about the actual
history.

## Unresolved application

`noFire_pending` holds the surviving case `failed` and names the missing premise of the determined-false rule at
`record₀`.  `noFire_pending_refuted`: that premise is false here (`fired`), so the rule cannot fire at `record₀`
(`record_not_determinedFalse`).  `noFire_pending_log`, `noFire_pending_log_supplied`, `noFire_log_settled`: with the
complete log added, the premise is proved and the application closes.

Scope.  Every statement is about the declared family `M` and the declared resolution maps.  The detection premises
(`detection_checked` for the flame sample, `warm_fired` for the not-cool report) are theorems about the declared
laws; that an installed flame sensor reports flame only while a burner burns, and that an installed supply-air
sensor has the declared threshold, are the declared resolution maps, not results.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics13.Furnace

open ASIMath ASIMath.Dynamics ASIMath.Inquiry

noncomputable section

/-! ## Presents, operations, typed steps -/

/-- The phase of the burner sequence. -/
inductive Phase : Type
  | idle
  | trial
  | burning
  | lockout
  deriving DecidableEq

/-- A present: the thermostat call, the phase, and the supply-air temperature. -/
structure Pres where
  call : Bool
  phase : Phase
  temp : ℝ

/-- The labelled operations. -/
inductive FOp : Type
  | attempt
  | fire
  | fail
  | shutdown
  | release
  deriving DecidableEq

/-- The phase an operation leaves. -/
def FOp.target : FOp → Phase
  | FOp.attempt => Phase.trial
  | FOp.fire => Phase.burning
  | FOp.fail => Phase.lockout
  | FOp.shutdown => Phase.lockout
  | FOp.release => Phase.idle

/-- **The typed steps.**  `attempt`, `fire`, `fail`, `shutdown` change the phase only; `attempt` also needs the
call.  `release` needs the call, from any phase, and leaves the call off and the phase `idle`. -/
def FEv : FOp → Pres → Pres → Prop
  | FOp.attempt, x, y => x.call = true ∧ x.phase = Phase.idle ∧ y = { x with phase := Phase.trial }
  | FOp.fire, x, y => x.phase = Phase.trial ∧ y = { x with phase := Phase.burning }
  | FOp.fail, x, y => x.phase = Phase.trial ∧ y = { x with phase := Phase.lockout }
  | FOp.shutdown, x, y => x.phase = Phase.burning ∧ y = { x with phase := Phase.lockout }
  | FOp.release, x, y => x.call = true ∧ y = { x with call := false, phase := Phase.idle }

theorem fEv_attempt {x y : Pres} :
    FEv FOp.attempt x y ↔ x.call = true ∧ x.phase = Phase.idle ∧ y = { x with phase := Phase.trial } :=
  Iff.rfl

theorem fEv_fire {x y : Pres} :
    FEv FOp.fire x y ↔ x.phase = Phase.trial ∧ y = { x with phase := Phase.burning } :=
  Iff.rfl

theorem fEv_fail {x y : Pres} :
    FEv FOp.fail x y ↔ x.phase = Phase.trial ∧ y = { x with phase := Phase.lockout } :=
  Iff.rfl

theorem fEv_shutdown {x y : Pres} :
    FEv FOp.shutdown x y ↔ x.phase = Phase.burning ∧ y = { x with phase := Phase.lockout } :=
  Iff.rfl

theorem fEv_release {x y : Pres} :
    FEv FOp.release x y ↔ x.call = true ∧ y = { x with call := false, phase := Phase.idle } :=
  Iff.rfl

/-- A step ends in the target phase of its operation. -/
theorem fEv_target {o : FOp} {x y : Pres} (h : FEv o x y) : y.phase = o.target := by
  cases o
  · exact congrArg Pres.phase (fEv_attempt.1 h).2.2
  · exact congrArg Pres.phase (fEv_fire.1 h).2
  · exact congrArg Pres.phase (fEv_fail.1 h).2
  · exact congrArg Pres.phase (fEv_shutdown.1 h).2
  · exact congrArg Pres.phase (fEv_release.1 h).2

/-- Every step keeps the temperature. -/
theorem fEv_temp {o : FOp} {x y : Pres} (h : FEv o x y) : y.temp = x.temp := by
  cases o
  · exact (congrArg Pres.temp (fEv_attempt.1 h).2.2 : y.temp = _)
  · exact (congrArg Pres.temp (fEv_fire.1 h).2 : y.temp = _)
  · exact (congrArg Pres.temp (fEv_fail.1 h).2 : y.temp = _)
  · exact (congrArg Pres.temp (fEv_shutdown.1 h).2 : y.temp = _)
  · exact (congrArg Pres.temp (fEv_release.1 h).2 : y.temp = _)

/-- Every step other than `release` keeps the call. -/
theorem fEv_call {o : FOp} {x y : Pres} (h : FEv o x y) (ho : o ≠ FOp.release) : y.call = x.call := by
  cases o
  · exact (congrArg Pres.call (fEv_attempt.1 h).2.2 : y.call = _)
  · exact (congrArg Pres.call (fEv_fire.1 h).2 : y.call = _)
  · exact (congrArg Pres.call (fEv_fail.1 h).2 : y.call = _)
  · exact (congrArg Pres.call (fEv_shutdown.1 h).2 : y.call = _)
  · exact absurd rfl ho

/-- **Every step keeps the temperature, and every step other than `release` keeps the call.** -/
theorem fEv_keeps {o : FOp} {x y : Pres} (h : FEv o x y) :
    y.temp = x.temp ∧ (o ≠ FOp.release → y.call = x.call) :=
  ⟨fEv_temp h, fEv_call h⟩

/-- An `attempt` step needs the call. -/
theorem fEv_attempt_call {x y : Pres} (h : FEv FOp.attempt x y) : x.call = true :=
  (fEv_attempt.1 h).1

/-- A `release` step needs the call. -/
theorem fEv_release_call {x y : Pres} (h : FEv FOp.release x y) : x.call = true :=
  (fEv_release.1 h).1

/-- A `release` step leaves the call off. -/
theorem fEv_release_off {x y : Pres} (h : FEv FOp.release x y) : y.call = false :=
  (congrArg Pres.call (fEv_release.1 h).2 : y.call = _)

/-- A step other than `release` from a present with the call on leaves the call on. -/
theorem fEv_call_on {o : FOp} {x z : Pres} (h : FEv o x z) (ho : o ≠ FOp.release) (hx : x.call = true) :
    z.call = true :=
  (fEv_call h ho).trans hx

/-- **No step turns the call on**: a step from a present with the call off leaves the call off.  (`attempt` and
`release` need the call, so they have no step from such a present.) -/
theorem fEv_call_off {o : FOp} {x z : Pres} (h : FEv o x z) (hx : x.call = false) : z.call = false := by
  cases o
  · exact absurd ((fEv_attempt_call h).symm.trans hx) (by decide)
  · exact (fEv_call h (by decide)).trans hx
  · exact (fEv_call h (by decide)).trans hx
  · exact (fEv_call h (by decide)).trans hx
  · exact absurd ((fEv_release_call h).symm.trans hx) (by decide)

theorem idle_ne_burning : Phase.idle ≠ Phase.burning := by decide

theorem trial_ne_burning : Phase.trial ≠ Phase.burning := by decide

theorem lockout_ne_burning : Phase.lockout ≠ Phase.burning := by decide

/-- Only `fire` has target `burning`. -/
theorem target_burning_iff (o : FOp) : o.target = Phase.burning ↔ o = FOp.fire := by
  cases o <;> decide

/-- A step of an operation other than `fire` does not end in `burning`. -/
theorem fEv_not_burning {o : FOp} {x z : Pres} (h : FEv o x z) (ho : o ≠ FOp.fire) :
    z.phase ≠ Phase.burning :=
  fun hb => ho ((target_burning_iff o).1 ((fEv_target h).symm.trans hb))

/-! ## The segment law -/

/-- **The drift condition on `[a, b]`**: `temp` is nondecreasing in time if the phase at the start of the segment
is `burning`, and nonincreasing otherwise. -/
def TempDrift (a b : ℝ) (p : ℝ → Pres) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → t ≤ b →
    ((p a).phase = Phase.burning → (p s).temp ≤ (p t).temp) ∧
      ((p a).phase ≠ Phase.burning → (p t).temp ≤ (p s).temp)

/-- The phase is constant on `[a, b]`. -/
def PhaseConst (a b : ℝ) (p : ℝ → Pres) : Prop :=
  ∀ t, a ≤ t → t ≤ b → (p t).phase = (p a).phase

/-- **The drift law on `[a, b]`**: constant phase, and the drift condition for that phase. -/
def DriftAdm (a b : ℝ) (p : ℝ → Pres) : Prop := PhaseConst a b p ∧ TempDrift a b p

theorem phaseConst_ext {a b : ℝ} {p q : ℝ → Pres} (h : ∀ t, a ≤ t → t ≤ b → p t = q t)
    (hp : PhaseConst a b p) : PhaseConst a b q := by
  intro t h1 h2
  rw [← h t h1 h2, ← h a le_rfl (h1.trans h2)]
  exact hp t h1 h2

theorem tempDrift_ext {a b : ℝ} {p q : ℝ → Pres} (h : ∀ t, a ≤ t → t ≤ b → p t = q t)
    (hp : TempDrift a b p) : TempDrift a b q := by
  intro s t hs hst ht
  rw [← h s hs (hst.trans ht), ← h t (hs.trans hst) ht, ← h a le_rfl (hs.trans (hst.trans ht))]
  exact hp s t hs hst ht

theorem phaseConst_mono {a b a' b' : ℝ} {p : ℝ → Pres} (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b)
    (hp : PhaseConst a b p) : PhaseConst a' b' p :=
  fun t ht1 ht2 => (hp t (h1.trans ht1) (ht2.trans h3)).trans (hp a' h1 (h2.trans h3)).symm

/-- The drift condition restricts to a subinterval that starts in the same phase. -/
theorem tempDrift_mono {a b a' b' : ℝ} {p : ℝ → Pres} (h1 : a ≤ a') (h3 : b' ≤ b)
    (ha' : (p a').phase = (p a).phase) (hp : TempDrift a b p) : TempDrift a' b' p := by
  intro s t hs hst ht
  have key := hp s t (h1.trans hs) hst (ht.trans h3)
  rw [← ha'] at key
  exact key

theorem phaseConst_glue {a b c : ℝ} {p : ℝ → Pres} (hab : a ≤ b) (h₁ : PhaseConst a b p)
    (h₂ : PhaseConst b c p) : PhaseConst a c p := by
  intro t h1 h2
  rcases le_total t b with h | h
  · exact h₁ t h1 h
  · exact (h₂ t h h2).trans (h₁ b hab le_rfl)

/-- The drift condition across a shared instant `b`, for two instants on opposite sides of it. -/
theorem tempDrift_across {a b c : ℝ} {p : ℝ → Pres} (hb : (p b).phase = (p a).phase)
    (h₁ : TempDrift a b p) (h₂ : TempDrift b c p) {s t : ℝ} (hs : a ≤ s) (hsb : s ≤ b) (hbt : b ≤ t)
    (ht : t ≤ c) :
    ((p a).phase = Phase.burning → (p s).temp ≤ (p t).temp) ∧
      ((p a).phase ≠ Phase.burning → (p t).temp ≤ (p s).temp) := by
  have x₁ := h₁ s b hs hsb le_rfl
  have x₂ := h₂ b t le_rfl hbt ht
  rw [hb] at x₂
  exact ⟨fun hB => (x₁.1 hB).trans (x₂.1 hB), fun hB => (x₂.2 hB).trans (x₁.2 hB)⟩

/-- The drift condition glues at a shared instant where the phase is the phase of the first start. -/
theorem tempDrift_glue {a b c : ℝ} {p : ℝ → Pres} (hb : (p b).phase = (p a).phase)
    (h₁ : TempDrift a b p) (h₂ : TempDrift b c p) : TempDrift a c p := by
  intro s t hs hst ht
  rcases le_total t b with htb | hbt
  · exact h₁ s t hs hst htb
  · rcases le_total b s with hbs | hsb
    · have key := h₂ s t hbs hst ht
      rw [hb] at key
      exact key
    · exact tempDrift_across hb h₁ h₂ hs hsb hbt ht

theorem driftAdm_ext {a b : ℝ} {p q : ℝ → Pres} (h : ∀ t, a ≤ t → t ≤ b → p t = q t)
    (hp : DriftAdm a b p) : DriftAdm a b q :=
  ⟨phaseConst_ext h hp.1, tempDrift_ext h hp.2⟩

theorem driftAdm_glue {a b c : ℝ} {p : ℝ → Pres} (hab : a ≤ b) (h₁ : DriftAdm a b p)
    (h₂ : DriftAdm b c p) : DriftAdm a c p :=
  ⟨phaseConst_glue hab h₁.1 h₂.1, tempDrift_glue (h₁.1 b hab le_rfl) h₁.2 h₂.2⟩

theorem driftAdm_mono {a b a' b' : ℝ} {p : ℝ → Pres} (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b)
    (hp : DriftAdm a b p) : DriftAdm a' b' p :=
  ⟨phaseConst_mono h1 h2 h3 hp.1, tempDrift_mono h1 h3 (hp.1 a' h1 (h2.trans h3)) hp.2⟩

/-- **The drift law**, as an interval law. -/
def driftLaw : ILaw ℝ Pres where
  Adm := DriftAdm
  ext := fun h hp => driftAdm_ext h hp
  glue := fun hab _ h₁ h₂ => driftAdm_glue hab h₁ h₂
  mono := fun h1 h2 h3 hp => driftAdm_mono h1 h2 h3 hp

/-- **The declared segment law**: constant call, constant phase, rate bound `10` on `temp`, and the drift law. -/
def segLaw : ILaw ℝ Pres :=
  ILaw.inf (ILaw.inf (ConstOn fun v : Pres => v.call) (ConstOn fun v : Pres => v.phase))
    (ILaw.inf (RBoundLaw (fun v : Pres => v.temp) (10 : ℝ)) driftLaw)

/-- The segment law, written out. -/
theorem segLaw_iff {a b : ℝ} {p : ℝ → Pres} :
    segLaw.Adm a b p ↔
      (∀ t, a ≤ t → t ≤ b → (p t).call = (p a).call) ∧ PhaseConst a b p ∧
        (RBoundLaw (fun v : Pres => v.temp) (10 : ℝ)).Adm a b p ∧ DriftAdm a b p :=
  ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

/-- A constant behaviour satisfies the rate bound on every interval. -/
theorem const_rate (a b : ℝ) (x : Pres) :
    (RBoundLaw (fun v : Pres => v.temp) (10 : ℝ)).Adm a b (fun _ => x) := by
  intro s t _ hst _
  show x.temp - x.temp ≤ 10 * (t - s) ∧ x.temp - x.temp ≤ 10 * (t - s)
  constructor <;> linarith

/-- A constant behaviour satisfies the drift law on every interval, in every phase. -/
theorem const_drift (a b : ℝ) (x : Pres) : DriftAdm a b (fun _ => x) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩

/-- A constant behaviour satisfies the segment law on every interval. -/
theorem const_segLaw (a b : ℝ) (x : Pres) : segLaw.Adm a b (fun _ => x) :=
  segLaw_iff.2 ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, const_rate a b x, const_drift a b x⟩

/-! ## The dynamics -/

/-- **The declared dynamics.**  Every present is formed; segments satisfy `segLaw`; an event is a typed step of some
operation. -/
def furnace : Dyn ℝ Pres :=
  Dyn.ofFormation (fun _ => True) segLaw (fun x y => ∃ o, FEv o x y)
    (fun a x _ => const_segLaw a a x) (fun _ => ⟨trivial, trivial⟩)

/-- Every present is formed. -/
theorem formed (x : Pres) : furnace.Φ x := trivial

/-- Every typed step is an event of the dynamics. -/
theorem fEv_event : ∀ o x y, FEv o x y → furnace.E x y := fun o _ _ h => ⟨o, h⟩

/-- An admissible segment of the dynamics is a behaviour satisfying the segment law. -/
theorem adm_iff {a b : ℝ} {p : ℝ → Pres} : furnace.L.Adm a b p ↔ segLaw.Adm a b p :=
  ⟨fun h => h.2, fun h => ⟨fun _ _ _ => trivial, h⟩⟩

/-- A segment keeps the call. -/
theorem seg_call {a b : ℝ} {p : ℝ → Pres} (hp : furnace.L.Adm a b p) (t : ℝ) (h1 : a ≤ t) (h2 : t ≤ b) :
    (p t).call = (p a).call :=
  (segLaw_iff.1 (adm_iff.1 hp)).1 t h1 h2

/-- A segment keeps the phase. -/
theorem seg_phase {a b : ℝ} {p : ℝ → Pres} (hp : furnace.L.Adm a b p) (t : ℝ) (h1 : a ≤ t) (h2 : t ≤ b) :
    (p t).phase = (p a).phase :=
  (segLaw_iff.1 (adm_iff.1 hp)).2.1 t h1 h2

/-- A segment that does not start in `burning` is never in `burning`. -/
theorem seg_not_burning {a b : ℝ} {p : ℝ → Pres} (hp : furnace.L.Adm a b p)
    (h0 : (p a).phase ≠ Phase.burning) (t : ℝ) (h1 : a ≤ t) (h2 : t ≤ b) : (p t).phase ≠ Phase.burning :=
  fun hb => h0 ((seg_phase hp t h1 h2).symm.trans hb)

/-- A segment that starts with the call on has the call on throughout. -/
theorem seg_call_on {a b : ℝ} {p : ℝ → Pres} (hp : furnace.L.Adm a b p) (h0 : (p a).call = true) (t : ℝ)
    (h1 : a ≤ t) (h2 : t ≤ b) : (p t).call = true :=
  (seg_call hp t h1 h2).trans h0

/-- **The drift law, outside `burning`**: on a segment that does not start in `burning`, the temperature at every
instant is at most the temperature at the start of the segment. -/
theorem seg_temp_not_rising {a b : ℝ} {p : ℝ → Pres} (hp : furnace.L.Adm a b p)
    (h0 : (p a).phase ≠ Phase.burning) (t : ℝ) (h1 : a ≤ t) (h2 : t ≤ b) : (p t).temp ≤ (p a).temp :=
  ((segLaw_iff.1 (adm_iff.1 hp)).2.2.2.2 a t le_rfl h1 h2).2 h0

/-- A constant behaviour is an admissible segment on every interval. -/
theorem const_adm (a b : ℝ) (x : Pres) : furnace.L.Adm a b (fun _ => x) :=
  adm_iff.2 (const_segLaw a b x)

/-! ## The two profiles of the firing witness -/

/-- The heating profile: burning, `20` at minute 2, rising `10` per minute. -/
def heat (t : ℝ) : Pres := ⟨true, Phase.burning, 20 + 10 * (t - 2)⟩

/-- The cooling profile: locked out, `50` at minute 5, falling `3` per minute. -/
def cool (t : ℝ) : Pres := ⟨true, Phase.lockout, 50 - 3 * (t - 5)⟩

theorem heat_rate (a b : ℝ) : (RBoundLaw (fun v : Pres => v.temp) (10 : ℝ)).Adm a b heat := by
  intro s t _ hst _
  show (20 + 10 * (t - 2)) - (20 + 10 * (s - 2)) ≤ 10 * (t - s) ∧
    (20 + 10 * (s - 2)) - (20 + 10 * (t - 2)) ≤ 10 * (t - s)
  constructor <;> linarith

theorem heat_drift (a b : ℝ) : DriftAdm a b heat := by
  refine ⟨fun _ _ _ => rfl, fun s t _ hst _ => ⟨fun _ => ?_, fun hne => absurd rfl hne⟩⟩
  show (20 : ℝ) + 10 * (s - 2) ≤ 20 + 10 * (t - 2)
  linarith

/-- The heating profile is an admissible segment on every interval. -/
theorem heat_adm (a b : ℝ) : furnace.L.Adm a b heat :=
  adm_iff.2 (segLaw_iff.2 ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, heat_rate a b, heat_drift a b⟩)

theorem cool_rate (a b : ℝ) : (RBoundLaw (fun v : Pres => v.temp) (10 : ℝ)).Adm a b cool := by
  intro s t _ hst _
  show (50 - 3 * (t - 5)) - (50 - 3 * (s - 5)) ≤ 10 * (t - s) ∧
    (50 - 3 * (s - 5)) - (50 - 3 * (t - 5)) ≤ 10 * (t - s)
  constructor <;> linarith

theorem cool_drift (a b : ℝ) : DriftAdm a b cool := by
  refine ⟨fun _ _ _ => rfl, fun s t _ hst _ => ⟨fun hb => ?_, fun _ => ?_⟩⟩
  · exact absurd hb lockout_ne_burning
  · show (50 : ℝ) - 3 * (t - 5) ≤ 50 - 3 * (s - 5)
    linarith

/-- The cooling profile is an admissible segment on every interval: the declared laws put no floor under the
temperature. -/
theorem cool_adm (a b : ℝ) : furnace.L.Adm a b cool :=
  adm_iff.2 (segLaw_iff.2 ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, cool_rate a b, cool_drift a b⟩)

/-! ## Junction presents and the actual steps -/

/-- The declared start: call on, idle, supply air at `20`. -/
def x₀ : Pres := ⟨true, Phase.idle, 20⟩

/-- In trial at `20`. -/
def xTrial : Pres := ⟨true, Phase.trial, 20⟩

/-- Burning at `20`: the present just after the `fire` step. -/
def xBurn : Pres := ⟨true, Phase.burning, 20⟩

/-- Burning at `50`: the present just before the `shutdown` step. -/
def xHot : Pres := ⟨true, Phase.burning, 50⟩

/-- Locked out at `50`: the present just after the `shutdown` step. -/
def xOff : Pres := ⟨true, Phase.lockout, 50⟩

/-- Locked out at `20`. -/
def xLock : Pres := ⟨true, Phase.lockout, 20⟩

theorem heat_two : heat 2 = xBurn :=
  show (⟨true, Phase.burning, 20 + 10 * (2 - 2)⟩ : Pres) = ⟨true, Phase.burning, 20⟩ from
    congrArg (Pres.mk true Phase.burning) (by norm_num)

theorem heat_five : heat 5 = xHot :=
  show (⟨true, Phase.burning, 20 + 10 * (5 - 2)⟩ : Pres) = ⟨true, Phase.burning, 50⟩ from
    congrArg (Pres.mk true Phase.burning) (by norm_num)

theorem cool_five : cool 5 = xOff :=
  show (⟨true, Phase.lockout, 50 - 3 * (5 - 5)⟩ : Pres) = ⟨true, Phase.lockout, 50⟩ from
    congrArg (Pres.mk true Phase.lockout) (by norm_num)

theorem cool_fifteen : cool 15 = xLock :=
  show (⟨true, Phase.lockout, 50 - 3 * (15 - 5)⟩ : Pres) = ⟨true, Phase.lockout, 20⟩ from
    congrArg (Pres.mk true Phase.lockout) (by norm_num)

/-- The attempt step at the start present. -/
theorem attempt_step : FEv FOp.attempt x₀ xTrial := fEv_attempt.2 ⟨rfl, rfl, rfl⟩

/-- The failing step. -/
theorem fail_step : FEv FOp.fail xTrial xLock := fEv_fail.2 ⟨rfl, rfl⟩

/-- The firing step. -/
theorem fire_step : FEv FOp.fire xTrial xBurn := fEv_fire.2 ⟨rfl, rfl⟩

/-- The shutdown step, from the end of the heating profile. -/
theorem shutdown_step : FEv FOp.shutdown (heat 5) xOff :=
  fEv_shutdown.2 ⟨rfl,
    show (⟨true, Phase.lockout, 50⟩ : Pres) = ⟨true, Phase.lockout, 20 + 10 * (5 - 2)⟩ from
      congrArg (Pres.mk true Phase.lockout) (by norm_num)⟩

/-- Call off, idle, at `20`: the present just after a `release` from the start. -/
def xQuiet : Pres := ⟨false, Phase.idle, 20⟩

/-- A release step at the start present. -/
theorem release_step : FEv FOp.release x₀ xQuiet := fEv_release.2 ⟨rfl, rfl⟩

/-! ## The failed witness: attempt at 1, fail at 2, lockout to 15, supply air at 20 throughout -/

/-- Locked out at `20` on `[2, 15]`. -/
def lockTail : Hist furnace FEv 2 15 xLock xLock :=
  Hist.seg (fun _ => xLock) (by norm_num) (const_adm 2 15 xLock) rfl (Hist.done 15 xLock (formed xLock))

/-- In trial on `[1, 2]`, the `fail` step at 2, then `lockTail`. -/
def failTrialTail : Hist furnace FEv 1 15 xTrial xLock :=
  Hist.seg (fun _ => xTrial) (by norm_num) (const_adm 1 2 xTrial) rfl (Hist.evt FOp.fail fail_step lockTail)

/-- Idle on `[0, 1]`, the `attempt` step at 1, then `failTrialTail`. -/
def failHist : Hist furnace FEv 0 15 x₀ xLock :=
  Hist.seg (fun _ => x₀) (by norm_num) (const_adm 0 1 x₀) rfl
    (Hist.evt FOp.attempt attempt_step failTrialTail)

/-! ## The fired witness: attempt at 1, fire at 2, burning on `[2, 5]`, shutdown at 5, lockout on `[5, 15]` -/

/-- Locked out and cooling on `[5, 15]`. -/
def coolTail : Hist furnace FEv 5 15 xOff (cool 15) :=
  Hist.seg cool (by norm_num) (cool_adm 5 15) cool_five (Hist.done 15 (cool 15) (formed (cool 15)))

/-- Burning and heating on `[2, 5]`, the `shutdown` step at 5, then `coolTail`. -/
def burnTail : Hist furnace FEv 2 15 xBurn (cool 15) :=
  Hist.seg heat (by norm_num) (heat_adm 2 5) heat_two (Hist.evt FOp.shutdown shutdown_step coolTail)

/-- In trial on `[1, 2]`, the `fire` step at 2, then `burnTail`. -/
def fireTrialTail : Hist furnace FEv 1 15 xTrial (cool 15) :=
  Hist.seg (fun _ => xTrial) (by norm_num) (const_adm 1 2 xTrial) rfl (Hist.evt FOp.fire fire_step burnTail)

/-- Idle on `[0, 1]`, the `attempt` step at 1, then `fireTrialTail`. -/
def fireHist : Hist furnace FEv 0 15 x₀ (cool 15) :=
  Hist.seg (fun _ => x₀) (by norm_num) (const_adm 0 1 x₀) rfl
    (Hist.evt FOp.attempt attempt_step fireTrialTail)

/-! ## The released history: idle on `[0, 7]`, release at 7, call off and idle on `[7, 15]` -/

/-- Call off and idle at `20` on `[7, 15]`. -/
def quietTail : Hist furnace FEv 7 15 xQuiet xQuiet :=
  Hist.seg (fun _ => xQuiet) (by norm_num) (const_adm 7 15 xQuiet) rfl (Hist.done 15 xQuiet (formed xQuiet))

/-- Idle with the call on on `[0, 7]`, the `release` step at 7, then `quietTail`. -/
def releaseHist : Hist furnace FEv 0 15 x₀ xQuiet :=
  Hist.seg (fun _ => x₀) (by norm_num) (const_adm 0 7 x₀) rfl (Hist.evt FOp.release release_step quietTail)

/-! ## The level-burning history: attempt at 1, fire at 2, burning at `20` on `[2, 15]`, no shutdown -/

/-- Burning at `20` on `[2, 15]`. -/
def burnLevelTail : Hist furnace FEv 2 15 xBurn xBurn :=
  Hist.seg (fun _ => xBurn) (by norm_num) (const_adm 2 15 xBurn) rfl (Hist.done 15 xBurn (formed xBurn))

/-- In trial on `[1, 2]`, the `fire` step at 2, then `burnLevelTail`. -/
def stillTrialTail : Hist furnace FEv 1 15 xTrial xBurn :=
  Hist.seg (fun _ => xTrial) (by norm_num) (const_adm 1 2 xTrial) rfl
    (Hist.evt FOp.fire fire_step burnLevelTail)

/-- Idle on `[0, 1]`, the `attempt` step at 1, then `stillTrialTail`. -/
def stillHist : Hist furnace FEv 0 15 x₀ xBurn :=
  Hist.seg (fun _ => x₀) (by norm_num) (const_adm 0 1 x₀) rfl
    (Hist.evt FOp.attempt attempt_step stillTrialTail)

/-! ## The hot history: attempt at 1, fire at 2, burning and heating on `[2, 15]`, no shutdown -/

/-- Burning and heating on `[2, 15]`. -/
def hotTail : Hist furnace FEv 2 15 xBurn (heat 15) :=
  Hist.seg heat (by norm_num) (heat_adm 2 15) heat_two (Hist.done 15 (heat 15) (formed (heat 15)))

/-- In trial on `[1, 2]`, the `fire` step at 2, then `hotTail`. -/
def hotTrialTail : Hist furnace FEv 1 15 xTrial (heat 15) :=
  Hist.seg (fun _ => xTrial) (by norm_num) (const_adm 1 2 xTrial) rfl (Hist.evt FOp.fire fire_step hotTail)

/-- Idle on `[0, 1]`, the `attempt` step at 1, then `hotTrialTail`. -/
def hotHist : Hist furnace FEv 0 15 x₀ (heat 15) :=
  Hist.seg (fun _ => x₀) (by norm_num) (const_adm 0 1 x₀) rfl
    (Hist.evt FOp.attempt attempt_step hotTrialTail)

/-! ## Cases, model, record, question -/

/-- The cases: actual labelled histories of the declared dynamics over `[0, 15]`. -/
abbrev FCase : Type := HistCase furnace FEv 0 15

/-- **The model**: the histories that start at the declared start `x₀`. -/
def M : Model FCase := histModelFrom furnace FEv 0 15 (fun x => x = x₀)

theorem M_adm_iff {h : FCase} : M.Adm h ↔ h.start = x₀ := Iff.rfl

/-- **The failed witness** as a case. -/
def failed : FCase := ⟨x₀, xLock, failHist⟩

/-- **The fired witness** as a case. -/
def fired : FCase := ⟨x₀, cool 15, fireHist⟩

/-- **The released history** as a case: the thermostat stops calling at minute 7. -/
def released : FCase := ⟨x₀, xQuiet, releaseHist⟩

/-- **The level-burning history** as a case: fired at minute 2 and still burning at minute 15, supply air at `20`
throughout. -/
def still : FCase := ⟨x₀, xBurn, stillHist⟩

/-- **The hot history** as a case: fired at minute 2 and heating at `10` per minute to minute 15. -/
def hot : FCase := ⟨x₀, heat 15, hotHist⟩

theorem failed_adm : M.Adm failed := rfl

theorem still_adm : M.Adm still := rfl

theorem hot_adm : M.Adm hot := rfl

theorem fired_adm : M.Adm fired := rfl

theorem released_adm : M.Adm released := rfl

/-- Observation: the call is on at every present visited during `[0, 15]`. -/
def callThroughout : Obs FCase := HistCase.throughout 0 15 (fun v => v.call = true)

/-- **The supply-air probe**: subject "supply air", stamped at the stop time `15`, quantity the stop temperature,
resolution "cool" (`true`) exactly below `30`. -/
def supplyAir : Probe FCase String ℝ ℝ Bool :=
  HistCase.stopProbe "supply air" (fun v => v.temp) (fun θ => decide (θ < 30))

/-- The subject and the time stamp of the supply-air probe. -/
theorem supplyAir_labels : supplyAir.subject = "supply air" ∧ supplyAir.stamp = Stamp.at 15 := ⟨rfl, rfl⟩

/-- Observation: the supply-air probe reported "cool" at minute 15. -/
def coolAt15 : Obs FCase := supplyAir.reports true

/-- **The starting record**: continuous call on `[0, 15]` and a cool supply-air report at minute 15. -/
def record₀ : Obs FCase := callThroughout.and coolAt15

/-- **The question**: some timed operation of the history is `fire`. -/
def everFired : FCase → Prop := HistCase.occurs (fun _ o => o = FOp.fire)

theorem everFired_iff {h : FCase} : everFired h ↔ ∃ e, e ∈ h.ops ∧ e.2 = FOp.fire := Iff.rfl

/-- Observation: no `release` operation occurred (interface `HistCase.never`: what a complete monitor of
`release` would report). -/
def noRelease : Obs FCase := HistCase.never (fun _ o => o = FOp.release)

/-- A second question: the call is on at the stop present.  On admissible cases it is equivalent to the call
entry (`callThroughout_iff_callAtStop`). -/
def callAtStop (h : FCase) : Prop := h.stop.call = true

/-- The supply-air report is "cool" exactly when the stop temperature is below `30` (the declared resolution). -/
theorem coolAt15_iff {h : FCase} : coolAt15 h ↔ h.stop.temp < 30 :=
  show decide (h.stop.temp < 30) = true ↔ h.stop.temp < 30 from decide_eq_true_iff

/-- The supply-air probe reports "not cool" exactly when the stop temperature is not below `30`. -/
theorem warmAt15_iff {h : FCase} : supplyAir.reports false h ↔ ¬ h.stop.temp < 30 :=
  show decide (h.stop.temp < 30) = false ↔ ¬ h.stop.temp < 30 from decide_eq_false_iff_not

/-- A case with a not-cool report is not compatible with the cool report. -/
theorem not_cool_of_warm {h : FCase} (hw : supplyAir.reports false h) : ¬ coolAt15 h :=
  fun hc => warmAt15_iff.1 hw (coolAt15_iff.1 hc)

/-! ## What the declared laws carry along every history -/

/-- An admissible case starts with the call on. -/
theorem start_call {h : FCase} (hadm : M.Adm h) : h.start.call = true := by
  rw [M_adm_iff.1 hadm]
  rfl

/-- An admissible case does not start in `burning`. -/
theorem start_not_burning {h : FCase} (hadm : M.Adm h) : h.start.phase ≠ Phase.burning := by
  rw [M_adm_iff.1 hadm]
  exact idle_ne_burning

/-- **A visited present with the call off detects a `release`**, on every admissible case.  Interface
`HistCase.occurs_of_visit` with the condition "call on" and the excepted operation `release`: segments carry the
call (`seg_call_on`) and every other step keeps it (`fEv_call_on`). -/
theorem release_of_call_off {h : FCase} (hadm : M.Adm h) {t : ℝ} {v : Pres} (hv : h.hist.Visits t v)
    (hoff : ¬ v.call = true) : h.occurs fun _ o => o = FOp.release :=
  HistCase.occurs_of_visit (Inv := fun _ v => v.call = true) (P := fun o => o = FOp.release)
    (fun _ hp h0 t h1 h2 => seg_call_on hp h0 t h1 h2) (fun hE hP h0 => fEv_call_on hE hP h0)
    h (start_call hadm) hv hoff

/-- **With no `release`, the call is on throughout**: an admissible case in which no `release` operation occurred
is compatible with the call entry. -/
theorem callThroughout_of_noRelease {h : FCase} (hadm : M.Adm h) (hn : noRelease h) : callThroughout h :=
  fun _ _ _ _ hv => Decidable.byContradiction fun hoff => hn (release_of_call_off hadm hv hoff)

/-- **A `release` breaks the call entry**: on any case compatible with the call entry, no `release` occurred.
The present a `release` step reaches has the call off and is visited at the step's time, inside `[0, 15]`. -/
theorem noRelease_of_callThroughout {h : FCase} (hc : callThroughout h) : noRelease h := by
  rintro ⟨⟨t, o⟩, he, ho⟩
  have ho' : o = FOp.release := ho
  subst ho'
  obtain ⟨u, w, hs⟩ := (Hist.mem_ops_iff h.hist).1 he
  have hw := (Hist.steps_visits h.hist hs).2
  have ht := Hist.visits_time h.hist hw
  have hon : w.call = true := hc t w ht.1 ht.2 hw
  have hoff : w.call = false := fEv_release_off (Hist.steps_ev h.hist hs)
  rw [hoff] at hon
  exact Bool.noConfusion hon

/-- **The call entry is exactly the absence of a `release`**, on admissible cases. -/
theorem callThroughout_iff_noRelease {h : FCase} (hadm : M.Adm h) : callThroughout h ↔ noRelease h :=
  ⟨noRelease_of_callThroughout, callThroughout_of_noRelease hadm⟩

/-- The call entry gives the call at the stop present: the stop present is visited at minute 15 (interface
`Hist.visits_stop`). -/
theorem callAtStop_of_callThroughout {h : FCase} (hc : callThroughout h) : callAtStop h :=
  hc 15 h.stop (by norm_num) le_rfl h.hist.visits_stop

/-- A segment that starts with the call off ends with the call off. -/
theorem seg_call_off {a b : ℝ} {p : ℝ → Pres} (hp : furnace.L.Adm a b p) (h0 : (p a).call = false) (t : ℝ)
    (h1 : a ≤ t) (h2 : t ≤ b) : (p t).call = false :=
  (seg_call hp t h1 h2).trans h0

/-- **Once the call is off it stays off**: a history from a present with the call off stops with the call off.
Interface `Hist.maintains` with the condition "call off" (`seg_call_off`, `fEv_call_off`), read at the stop
present (`Hist.visits_stop`). -/
theorem off_stays {a c : ℝ} {x y : Pres} (h : Hist furnace FEv a c x y) (h0 : x.call = false) :
    y.call = false :=
  Hist.maintains (Inv := fun _ v => v.call = false)
    (fun _ hp h0 t h1 h2 => seg_call_off hp h0 t h1 h2) (fun hE h0 => fEv_call_off hE h0) h h0 c y
    h.visits_stop

/-- **A history that contains a `release` stops with the call off.**  The rest of the history after a `release`
step starts with the call off (`fEv_release_off`) and keeps it off (`off_stays`). -/
theorem release_stop_off : ∀ {a c : ℝ} {x y : Pres} (h : Hist furnace FEv a c x y),
    (∃ e, e ∈ h.ops ∧ e.2 = FOp.release) → y.call = false
  | _, _, _, _, Hist.done _ _ _, ⟨_, he, _⟩ => absurd he List.not_mem_nil
  | _, _, _, _, Hist.seg _ _ _ _ rest, hr => release_stop_off rest hr
  | _, _, _, _, Hist.evt o hE rest, ⟨e, he, hP⟩ => by
      rcases List.mem_cons.1 he with rfl | he'
      · have ho : o = FOp.release := hP
        subst ho
        exact off_stays rest (fEv_release_off hE)
      · exact release_stop_off rest ⟨e, he', hP⟩

/-- A case that stops with the call on contains no `release`. -/
theorem noRelease_of_callAtStop {h : FCase} (hs : callAtStop h) : noRelease h :=
  fun hr => Bool.false_ne_true ((release_stop_off h.hist hr).symm.trans hs)

/-- **On admissible cases, "the call is on throughout `[0, 15]`" is exactly "the call is on at the stop
present".**  No declared operation turns the call back on, so in this model the interval entry has the content of
one reading of the call at minute 15. -/
theorem callThroughout_iff_callAtStop {h : FCase} (hadm : M.Adm h) : callThroughout h ↔ callAtStop h :=
  ⟨callAtStop_of_callThroughout, fun hs => callThroughout_of_noRelease hadm (noRelease_of_callAtStop hs)⟩

/-- **The detection premise**, as a statement about the declared dynamics: on any history from a non-burning
present, a visited burning present implies that a `fire` operation occurred. -/
def DetectionPremise : Prop :=
  ∀ (a c : ℝ) (x y : Pres) (h : Hist furnace FEv a c x y), x.phase ≠ Phase.burning →
    ∀ t v, h.Visits t v → v.phase = Phase.burning → ∃ e, e ∈ h.ops ∧ e.2 = FOp.fire

/-- **The detection premise holds in the declared dynamics.**  Interface `HistCase.occurs_of_visit` with the
condition "not burning" and the excepted operation `fire`: a segment keeps the phase (`seg_not_burning`) and only
`fire` has target `burning` (`fEv_not_burning`; `release` has target `idle`). -/
theorem detection_checked : DetectionPremise := fun a c x y h hx _ _ hv hb =>
  HistCase.occurs_of_visit (Inv := fun _ v => v.phase ≠ Phase.burning) (P := fun o => o = FOp.fire)
    (fun _ hp h0 t h1 h2 => seg_not_burning hp h0 t h1 h2) (fun hE hP _ => fEv_not_burning hE hP)
    (⟨x, y, h⟩ : HistCase furnace FEv a c) hx hv (fun hI => hI hb)

/-- **Cold**: not burning, with the supply air at most at the start temperature `20`. -/
def Cold (v : Pres) : Prop := v.phase ≠ Phase.burning ∧ v.temp ≤ 20

/-- A segment that starts cold is cold throughout: it keeps its phase, and by the drift law its temperature does
not rise. -/
theorem seg_cold {a b : ℝ} {p : ℝ → Pres} (hp : furnace.L.Adm a b p) (h0 : Cold (p a)) (t : ℝ) (h1 : a ≤ t)
    (h2 : t ≤ b) : Cold (p t) :=
  ⟨seg_not_burning hp h0.1 t h1 h2, (seg_temp_not_rising hp h0.1 t h1 h2).trans h0.2⟩

/-- A step other than `fire` from a cold present leaves a cold present: it does not end in `burning` and it keeps
the temperature. -/
theorem fEv_cold {o : FOp} {x z : Pres} (hE : FEv o x z) (ho : o ≠ FOp.fire) (h0 : Cold x) : Cold z :=
  ⟨fEv_not_burning hE ho, (fEv_temp hE).le.trans h0.2⟩

/-- An admissible case starts cold. -/
theorem start_cold {h : FCase} (hadm : M.Adm h) : Cold h.start := by
  rw [M_adm_iff.1 hadm]
  exact ⟨idle_ne_burning, le_refl (20 : ℝ)⟩

/-- **A visited present that is not cold detects a `fire`**, on every admissible case.  Interface
`HistCase.occurs_of_visit` with the condition `Cold` and the excepted operation `fire`. -/
theorem fire_of_not_cold {h : FCase} (hadm : M.Adm h) {t : ℝ} {v : Pres} (hv : h.hist.Visits t v)
    (hn : ¬ Cold v) : everFired h :=
  HistCase.occurs_of_visit (Inv := fun _ v => Cold v) (P := fun o => o = FOp.fire)
    (fun _ hp h0 t h1 h2 => seg_cold hp h0 t h1 h2) (fun hE hP h0 => fEv_cold hE hP h0)
    h (start_cold hadm) hv hn

/-- **A supply-air report that is not "cool" implies a `fire`**, on every admissible case.  The stop present is
visited at minute 15; if it were cold its temperature would be at most `20`, below the threshold `30`.  The
controlling premise is the drift law (`seg_temp_not_rising`), with `fEv_temp` and the start at `20`. -/
theorem warm_fired {h : FCase} (hadm : M.Adm h) (hw : ¬ coolAt15 h) : everFired h :=
  fire_of_not_cold hadm h.hist.visits_stop
    fun hc => hw (coolAt15_iff.2 (lt_of_le_of_lt hc.2 (by norm_num)))

/-! ## The failed witness, read -/

/-- The timed operations of the failed witness. -/
def failedLog : List (ℝ × FOp) := [(1, FOp.attempt), (2, FOp.fail)]

theorem failed_ops : failed.ops = failedLog := rfl

/-- Every entry of the failed log is an `attempt` or a `fail`. -/
theorem failedLog_labels {e : ℝ × FOp} (he : e ∈ failedLog) : e.2 = FOp.attempt ∨ e.2 = FOp.fail := by
  rcases List.mem_cons.1 he with rfl | he
  · exact Or.inl rfl
  rcases List.mem_cons.1 he with rfl | he
  · exact Or.inr rfl
  · exact absurd he List.not_mem_nil

/-- No entry of the failed log is `fire`. -/
theorem failedLog_no_fire : ¬ ∃ e, e ∈ failedLog ∧ e.2 = FOp.fire := by
  rintro ⟨e, he, hP⟩
  rcases failedLog_labels he with h | h <;> rw [h] at hP <;> exact absurd hP (by decide)

/-- No entry of the failed log is `release`. -/
theorem failedLog_no_release : ¬ ∃ e, e ∈ failedLog ∧ e.2 = FOp.release := by
  rintro ⟨e, he, hP⟩
  rcases failedLog_labels he with h | h <;> rw [h] at hP <;> exact absurd hP (by decide)

/-- **Failed: an attempt occurred.** -/
theorem failed_attempted : failed.occurs (fun _ o => o = FOp.attempt) :=
  (HistCase.occurs_iff_of_log failed_ops).2 ⟨(1, FOp.attempt), List.mem_cons_self, rfl⟩

/-- **Failed: no `fire` occurred.** -/
theorem failed_not_everFired : ¬ everFired failed :=
  fun h => failedLog_no_fire ((HistCase.occurs_iff_of_log failed_ops).1 h)

/-- Failed: no `release` occurred. -/
theorem failed_noRelease : noRelease failed :=
  fun h => failedLog_no_release ((HistCase.occurs_iff_of_log failed_ops).1 h)

/-- **Failed: no visited present is burning.**  From the checked detection premise and the absence of `fire`. -/
theorem failed_never_burning : ∀ t v, failed.hist.Visits t v → v.phase ≠ Phase.burning :=
  fun t v hv hb =>
    failed_not_everFired
      (detection_checked 0 15 x₀ xLock failed.hist (start_not_burning failed_adm) t v hv hb)

/-- **Failed: the supply-air report at minute 15 is "cool".** -/
theorem failed_cool : coolAt15 failed :=
  coolAt15_iff.2 (show (20 : ℝ) < 30 by norm_num)

/-- **Failed: the call is on at every visited present.** -/
theorem failed_call : callThroughout failed :=
  callThroughout_of_noRelease failed_adm failed_noRelease

/-- The failed witness is compatible with the starting record. -/
theorem failed_record : record₀ failed := ⟨failed_call, failed_cool⟩

/-- The actual attempt step of the failed witness, with its junction presents. -/
theorem failed_step_attempt :
    failed.hist.Steps 1 FOp.attempt ⟨true, Phase.idle, 20⟩ ⟨true, Phase.trial, 20⟩ :=
  Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

theorem failTrialTail_step_fail : failTrialTail.Steps 2 FOp.fail xTrial xLock :=
  Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

/-- The actual failing step of the failed witness, with its junction presents. -/
theorem failed_step_fail :
    failed.hist.Steps 2 FOp.fail ⟨true, Phase.trial, 20⟩ ⟨true, Phase.lockout, 20⟩ :=
  Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inr failTrialTail_step_fail))

theorem lockTail_visits {t : ℝ} (h2 : 2 ≤ t) (h15 : t ≤ 15) : lockTail.Visits t xLock :=
  Hist.visits_seg_iff.2 (Or.inl ⟨h2, h15, rfl⟩)

theorem failTrialTail_of_lockTail {t : ℝ} {v : Pres} (h : lockTail.Visits t v) : failTrialTail.Visits t v :=
  Hist.visits_seg_iff.2 (Or.inr (Hist.visits_evt_iff.2 (Or.inr h)))

theorem failHist_of_failTrialTail {t : ℝ} {v : Pres} (h : failTrialTail.Visits t v) : failHist.Visits t v :=
  Hist.visits_seg_iff.2 (Or.inr (Hist.visits_evt_iff.2 (Or.inr h)))

/-- Failed: at every instant of `[2, 15]` the locked-out present at `20` is visited. -/
theorem failed_visits_lock {t : ℝ} (h2 : 2 ≤ t) (h15 : t ≤ 15) : failed.hist.Visits t xLock :=
  failHist_of_failTrialTail (failTrialTail_of_lockTail (lockTail_visits h2 h15))

/-! ## The fired witness, read -/

/-- The timed operations of the fired witness. -/
def firedLog : List (ℝ × FOp) := [(1, FOp.attempt), (2, FOp.fire), (5, FOp.shutdown)]

theorem fired_ops : fired.ops = firedLog := rfl

/-- Every entry of the fired log is an `attempt`, a `fire` or a `shutdown`. -/
theorem firedLog_labels {e : ℝ × FOp} (he : e ∈ firedLog) :
    e.2 = FOp.attempt ∨ e.2 = FOp.fire ∨ e.2 = FOp.shutdown := by
  rcases List.mem_cons.1 he with rfl | he
  · exact Or.inl rfl
  rcases List.mem_cons.1 he with rfl | he
  · exact Or.inr (Or.inl rfl)
  rcases List.mem_cons.1 he with rfl | he
  · exact Or.inr (Or.inr rfl)
  · exact absurd he List.not_mem_nil

/-- The fired log has a `fire` entry. -/
theorem firedLog_fire : ∃ e, e ∈ firedLog ∧ e.2 = FOp.fire :=
  ⟨(2, FOp.fire), List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-- No entry of the fired log is `release`. -/
theorem firedLog_no_release : ¬ ∃ e, e ∈ firedLog ∧ e.2 = FOp.release := by
  rintro ⟨e, he, hP⟩
  rcases firedLog_labels he with h | h | h <;> rw [h] at hP <;> exact absurd hP (by decide)

/-- **Fired: an attempt occurred.** -/
theorem fired_attempted : fired.occurs (fun _ o => o = FOp.attempt) :=
  (HistCase.occurs_iff_of_log fired_ops).2 ⟨(1, FOp.attempt), List.mem_cons_self, rfl⟩

/-- **Fired: a `fire` occurred.** -/
theorem fired_everFired : everFired fired :=
  (HistCase.occurs_iff_of_log fired_ops).2 firedLog_fire

/-- Fired: no `release` occurred. -/
theorem fired_noRelease : noRelease fired :=
  fun h => firedLog_no_release ((HistCase.occurs_iff_of_log fired_ops).1 h)

/-- **Fired: the supply-air report at minute 15 is "cool".** -/
theorem fired_cool : coolAt15 fired :=
  coolAt15_iff.2 (show (50 : ℝ) - 3 * (15 - 5) < 30 by norm_num)

/-- **Fired: the call is on at every visited present.** -/
theorem fired_call : callThroughout fired :=
  callThroughout_of_noRelease fired_adm fired_noRelease

/-- The fired witness is compatible with the starting record. -/
theorem fired_record : record₀ fired := ⟨fired_call, fired_cool⟩

/-- The actual attempt step of the fired witness, with its junction presents. -/
theorem fired_step_attempt :
    fired.hist.Steps 1 FOp.attempt ⟨true, Phase.idle, 20⟩ ⟨true, Phase.trial, 20⟩ :=
  Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

theorem fireTrialTail_step_fire : fireTrialTail.Steps 2 FOp.fire xTrial xBurn :=
  Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

theorem fireHist_step_of_fireTrialTail {t : ℝ} {o : FOp} {u w : Pres} (h : fireTrialTail.Steps t o u w) :
    fireHist.Steps t o u w :=
  Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inr h))

/-- **The actual firing step**, at minute 2, with its junction presents. -/
theorem fired_step_fire :
    fired.hist.Steps 2 FOp.fire ⟨true, Phase.trial, 20⟩ ⟨true, Phase.burning, 20⟩ :=
  fireHist_step_of_fireTrialTail fireTrialTail_step_fire

theorem burnTail_step_shutdown : burnTail.Steps 5 FOp.shutdown (heat 5) xOff :=
  Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

theorem fireTrialTail_step_of_burnTail {t : ℝ} {o : FOp} {u w : Pres} (h : burnTail.Steps t o u w) :
    fireTrialTail.Steps t o u w :=
  Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inr h))

/-- **The actual shutdown step**, at minute 5, from burning at `50` to lockout at `50`. -/
theorem fired_step_shutdown :
    fired.hist.Steps 5 FOp.shutdown ⟨true, Phase.burning, 50⟩ ⟨true, Phase.lockout, 50⟩ := by
  have h : fireHist.Steps 5 FOp.shutdown (heat 5) xOff :=
    fireHist_step_of_fireTrialTail (fireTrialTail_step_of_burnTail burnTail_step_shutdown)
  rw [heat_five] at h
  exact h

theorem burnTail_visits_heat {t : ℝ} (h2 : 2 ≤ t) (h5 : t ≤ 5) : burnTail.Visits t (heat t) :=
  Hist.visits_seg_iff.2 (Or.inl ⟨h2, h5, rfl⟩)

theorem coolTail_visits_cool {t : ℝ} (h5 : 5 ≤ t) (h15 : t ≤ 15) : coolTail.Visits t (cool t) :=
  Hist.visits_seg_iff.2 (Or.inl ⟨h5, h15, rfl⟩)

theorem burnTail_of_coolTail {t : ℝ} {v : Pres} (h : coolTail.Visits t v) : burnTail.Visits t v :=
  Hist.visits_seg_iff.2 (Or.inr (Hist.visits_evt_iff.2 (Or.inr h)))

theorem fireTrialTail_visits_trial {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) : fireTrialTail.Visits t xTrial :=
  Hist.visits_seg_iff.2 (Or.inl ⟨h1, h2, rfl⟩)

theorem fireTrialTail_of_burnTail {t : ℝ} {v : Pres} (h : burnTail.Visits t v) : fireTrialTail.Visits t v :=
  Hist.visits_seg_iff.2 (Or.inr (Hist.visits_evt_iff.2 (Or.inr h)))

theorem fireHist_of_fireTrialTail {t : ℝ} {v : Pres} (h : fireTrialTail.Visits t v) : fireHist.Visits t v :=
  Hist.visits_seg_iff.2 (Or.inr (Hist.visits_evt_iff.2 (Or.inr h)))

theorem fireHist_of_burnTail {t : ℝ} {v : Pres} (h : burnTail.Visits t v) : fireHist.Visits t v :=
  fireHist_of_fireTrialTail (fireTrialTail_of_burnTail h)

/-- Fired: at every instant of `[2, 5]` the present of the heating profile is visited. -/
theorem fired_visits_heat {t : ℝ} (h2 : 2 ≤ t) (h5 : t ≤ 5) : fired.hist.Visits t (heat t) :=
  fireHist_of_burnTail (burnTail_visits_heat h2 h5)

/-- Fired: at every instant of `[5, 15]` the present of the cooling profile is visited. -/
theorem fired_visits_cool {t : ℝ} (h5 : 5 ≤ t) (h15 : t ≤ 15) : fired.hist.Visits t (cool t) :=
  fireHist_of_burnTail (burnTail_of_coolTail (coolTail_visits_cool h5 h15))

/-- **Fired: the burner is on over a positive span.**  Every instant of `[2, 5]` has a visited burning present. -/
theorem fired_burning_span (t : ℝ) (h2 : 2 ≤ t) (h5 : t ≤ 5) :
    ∃ v, fired.hist.Visits t v ∧ v.phase = Phase.burning :=
  ⟨heat t, fired_visits_heat h2 h5, rfl⟩

/-- Fired: the supply air is at `50` at minute 5, on both sides of the shutdown step. -/
theorem fired_hot_at_five : (heat 5).temp = 50 ∧ (cool 5).temp = 50 := by
  rw [heat_five, cool_five]
  exact ⟨rfl, rfl⟩

/-! ## The released history, read -/

/-- The timed operations of the released history. -/
def releasedLog : List (ℝ × FOp) := [(7, FOp.release)]

theorem released_ops : released.ops = releasedLog := rfl

/-- Released: a `release` occurred. -/
theorem released_released : released.occurs (fun _ o => o = FOp.release) :=
  (HistCase.occurs_iff_of_log released_ops).2 ⟨(7, FOp.release), List.mem_cons_self, rfl⟩

/-- The actual release step, at minute 7, with its junction presents. -/
theorem released_step_release :
    released.hist.Steps 7 FOp.release ⟨true, Phase.idle, 20⟩ ⟨false, Phase.idle, 20⟩ :=
  Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

/-- Released: the supply-air report at minute 15 is "cool". -/
theorem released_cool : coolAt15 released :=
  coolAt15_iff.2 (show (20 : ℝ) < 30 by norm_num)

/-- Released: the call is off at the stop present. -/
theorem released_not_callAtStop : ¬ callAtStop released := Bool.false_ne_true

/-- **Released: the call entry fails.**  The stop present is visited at minute 15 with the call off. -/
theorem released_not_callThroughout : ¬ callThroughout released :=
  fun hc => released_not_callAtStop (callAtStop_of_callThroughout hc)

/-! ## The level-burning history and the hot history, read -/

/-- The timed operations of the level-burning history and of the hot history: an attempt and a fire, no
shutdown. -/
def fireOnlyLog : List (ℝ × FOp) := [(1, FOp.attempt), (2, FOp.fire)]

theorem still_ops : still.ops = fireOnlyLog := rfl

theorem hot_ops : hot.ops = fireOnlyLog := rfl

/-- Every entry of that log is an `attempt` or a `fire`. -/
theorem fireOnlyLog_labels {e : ℝ × FOp} (he : e ∈ fireOnlyLog) : e.2 = FOp.attempt ∨ e.2 = FOp.fire := by
  rcases List.mem_cons.1 he with rfl | he
  · exact Or.inl rfl
  rcases List.mem_cons.1 he with rfl | he
  · exact Or.inr rfl
  · exact absurd he List.not_mem_nil

/-- No entry of that log is `release`. -/
theorem fireOnlyLog_no_release : ¬ ∃ e, e ∈ fireOnlyLog ∧ e.2 = FOp.release := by
  rintro ⟨e, he, hP⟩
  rcases fireOnlyLog_labels he with h | h <;> rw [h] at hP <;> exact absurd hP (by decide)

/-- Level-burning: no `release` occurred. -/
theorem still_noRelease : noRelease still :=
  fun h => fireOnlyLog_no_release ((HistCase.occurs_iff_of_log still_ops).1 h)

/-- Level-burning: the call is on at every visited present. -/
theorem still_call : callThroughout still := callThroughout_of_noRelease still_adm still_noRelease

/-- Level-burning: the supply-air report at minute 15 is "cool". -/
theorem still_cool : coolAt15 still :=
  coolAt15_iff.2 (show (20 : ℝ) < 30 by norm_num)

/-- The level-burning history is compatible with the starting record. -/
theorem still_record : record₀ still := ⟨still_call, still_cool⟩

/-- Hot: no `release` occurred. -/
theorem hot_noRelease : noRelease hot :=
  fun h => fireOnlyLog_no_release ((HistCase.occurs_iff_of_log hot_ops).1 h)

/-- Hot: the call is on at every visited present. -/
theorem hot_call : callThroughout hot := callThroughout_of_noRelease hot_adm hot_noRelease

/-- Hot: a `fire` occurred. -/
theorem hot_everFired : everFired hot :=
  (HistCase.occurs_iff_of_log hot_ops).2 ⟨(2, FOp.fire), List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-- Hot: the supply-air report at minute 15 is "not cool" (the stop temperature is `20 + 10 * (15 - 2)`). -/
theorem hot_warm : supplyAir.reports false hot :=
  warmAt15_iff.2 (show ¬ ((20 : ℝ) + 10 * (15 - 2) < 30) by norm_num)

/-- Hot: not compatible with the cool report. -/
theorem hot_not_cool : ¬ coolAt15 hot := not_cool_of_warm hot_warm

/-! ## Starting record: mixed, and so is the model with no record -/

/-- **With the continuous call and the cool reading at minute 15, `everFired` is mixed.**  Both witnesses are
histories of the one declared dynamics from the declared start.  The record does not produce this verdict: the
model with no record is mixed as well (`norecord_mixed`). -/
theorem record_mixed : Mixed M record₀ everFired :=
  Mixed.intro fired failed fired_adm fired_record fired_everFired failed_adm failed_record failed_not_everFired

/-- **With no record at all, `everFired` is mixed.**  The mixed finding at `record₀` (`record_mixed`) is therefore a
property of the declared model: the same two witnesses serve with the starting record removed.  The findings the
starting record does and does not change are listed in the header. -/
theorem norecord_mixed : Mixed M Obs.none everFired :=
  record_mixed.weaken fun _ hc _ => ⟨hc, trivial⟩

/-! ## The call entry: what it excludes, and what it amounts to -/

/-- **The call entry excludes an admissible case that the cool reading does not**: some admissible case reads
"cool" at minute 15 and is not compatible with `callThroughout`. -/
theorem callEntry_excludes : Feasible M (coolAt15.and fun h => ¬ callThroughout h) :=
  Feasible.intro released released_adm ⟨released_cool, released_not_callThroughout⟩

/-- **Without the call entry, "the call is on at the stop" is mixed.** -/
theorem coolOnly_callAtStop_mixed : Mixed M coolAt15 callAtStop :=
  Mixed.intro failed released failed_adm failed_cool rfl released_adm released_cool released_not_callAtStop

/-- **With the call entry it is determined true.**  On admissible cases the question `callAtStop` is the call
entry restated (`callThroughout_iff_callAtStop`), so this finding says that the record contains an equivalent of
the question.  It is not independent evidence that the interval entry carries weight. -/
theorem record_callAtStop : DeterminedTrue M record₀ callAtStop :=
  DeterminedTrue.intro failed failed_adm failed_record fun _ _ ho => callAtStop_of_callThroughout ho.1

/-! ## Endpoint readings do not separate the witnesses -/

/-- The fired witness stops at the locked-out present at `20`, as the failed witness does. -/
theorem fired_stop : fired.stop = xLock := cool_fifteen

theorem failed_endpoints : failed.endpoints = (x₀, xLock) := rfl

theorem fired_endpoints : fired.endpoints = (x₀, xLock) :=
  show (x₀, cool 15) = (x₀, xLock) by rw [cool_fifteen]

/-- **Both endpoint presents read exactly leave `everFired` mixed.**  The two witnesses have the same endpoint
pair. -/
theorem endpoints_mixed : Mixed M (Obs.reading HistCase.endpoints (x₀, xLock)) everFired :=
  Mixed.intro fired failed fired_adm fired_endpoints fired_everFired failed_adm failed_endpoints
    failed_not_everFired

/-- On the admissible cases the endpoint pair conflates two histories that answer `everFired` differently. -/
theorem endpoints_conflate : Cascade.Determination.Conflates M.family HistCase.endpoints everFired :=
  endpoints_mixed.conflates

/-! ## Dynamics07: the attainable set against the actual history -/

/-- The retained word of the failed witness, with its end, is attainable from the start (Dynamics07 `attain`, full
key, all words). -/
theorem failed_attainable :
    (failed.hist.word id, failed.stop) ∈ RecordBridge.attain furnace FEv id 0 15 (fun _ => True) x₀ :=
  failed.hist.mem_attain id _ trivial

/-- The retained word of the fired witness, with its end, is attainable from the same start. -/
theorem fired_attainable :
    (fired.hist.word id, fired.stop) ∈ RecordBridge.attain furnace FEv id 0 15 (fun _ => True) x₀ :=
  fired.hist.mem_attain id _ trivial

/-- The two witnesses have different timed operations. -/
theorem ops_differ : failed.ops ≠ fired.ops := by
  rw [failed_ops, fired_ops]
  exact fun e => absurd (congrArg List.length e) (by decide)

/-- The two retained words are different members of the attainable set. -/
theorem words_differ : failed.hist.word (id : Pres → Pres) ≠ fired.hist.word (id : Pres → Pres) := by
  intro e
  have h := congrArg opsOf e
  rw [Hist.opsOf_word, Hist.opsOf_word] at h
  exact ops_differ h

/-- At the full key, the attainable set of the declared start is Dynamics07's `answer` at the start (interface
`attain_eq_answer_id`). -/
theorem attain_eq_answer_start :
    RecordBridge.attain furnace FEv (id : Pres → Pres) 0 15 (fun _ => True) x₀ =
      RecordBridge.answer furnace FEv (id : Pres → Pres) 0 15 (fun _ => True) x₀ :=
  attain_eq_answer_id fEv_event _ (formed x₀)

/-- **The attainable set of the start does not answer `everFired`.**  On the admissible cases the record
"attainable set of the start" has one value, and the two witnesses answer the question differently.  The attainable
set contains both futures; the question is about the actual history. -/
theorem attain_conflates_everFired :
    Cascade.Determination.Conflates M.family
      (fun h : FCase => RecordBridge.attain furnace FEv (id : Pres → Pres) 0 15 (fun _ => True) h.start)
      everFired :=
  attain_conflates (π := (id : Pres → Pres)) (fun _ => True) x₀ record_mixed

/-! ## Changed input, positive: a flame sample -/

/-- **A flame sample at the instant `τ` reading "flame".**  Subject: the phase.  Resolution: `true` for `burning`,
`false` for every other phase.  Compatible with a case when some present visited at `τ` reads `true`. -/
def flameAt (τ : ℝ) : Obs FCase :=
  HistCase.sample τ (fun v => v.phase) (fun ph => decide (ph = Phase.burning)) true

/-- **The same sample reading "no flame".** -/
def noFlameAt (τ : ℝ) : Obs FCase :=
  HistCase.sample τ (fun v => v.phase) (fun ph => decide (ph = Phase.burning)) false

/-- **The instrument premise is the declared resolution map**: the sample reads "flame" exactly when a burning
present is visited at `τ`. -/
theorem flameAt_iff {τ : ℝ} {h : FCase} :
    flameAt τ h ↔ ∃ v, h.hist.Visits τ v ∧ v.phase = Phase.burning :=
  ⟨fun ⟨v, hv, hd⟩ => ⟨v, hv, of_decide_eq_true hd⟩, fun ⟨v, hv, hb⟩ => ⟨v, hv, decide_eq_true hb⟩⟩

/-- The sample reads "no flame" exactly when a present that is not burning is visited at `τ`. -/
theorem noFlameAt_iff {τ : ℝ} {h : FCase} :
    noFlameAt τ h ↔ ∃ v, h.hist.Visits τ v ∧ v.phase ≠ Phase.burning :=
  ⟨fun ⟨v, hv, hd⟩ => ⟨v, hv, of_decide_eq_false hd⟩,
    fun ⟨v, hv, hb⟩ => ⟨v, hv, decide_eq_false hb⟩⟩

/-- **A flame sample at any instant implies a `fire`**, on every admissible case: the resolution map
(`flameAt_iff`) gives a visited burning present and `detection_checked` gives the operation. -/
theorem everFired_of_flame {h : FCase} (hadm : M.Adm h) {τ : ℝ} (hf : flameAt τ h) : everFired h := by
  obtain ⟨v, hv, hb⟩ := flameAt_iff.1 hf
  exact detection_checked 0 15 h.start h.stop h.hist (start_not_burning hadm) τ v hv hb

/-- The fired witness is compatible with a flame sample at every instant of `[2, 5]`. -/
theorem fired_flameAt {τ : ℝ} (h2 : 2 ≤ τ) (h5 : τ ≤ 5) : flameAt τ fired :=
  flameAt_iff.2 (fired_burning_span τ h2 h5)

/-- **Adding a flame sample at minute 3 determines `everFired` true.**  Surviving case: `fired`.  The universal
step is the checked detection premise together with the declared resolution of the sample. -/
theorem flame_determinedTrue : DeterminedTrue M (record₀.and (flameAt 3)) everFired :=
  DeterminedTrue.intro fired fired_adm ⟨fired_record, fired_flameAt (by norm_num) (by norm_num)⟩
    fun _ hadm ho => everFired_of_flame hadm ho.2

/-- **A flame sample at minute 3 alone determines `everFired` true**: the finding `flame_determinedTrue` with
the starting record removed. -/
theorem flame_alone_determinedTrue : DeterminedTrue M (flameAt 3) everFired :=
  DeterminedTrue.intro fired fired_adm (fired_flameAt (by norm_num) (by norm_num))
    fun _ hadm ho => everFired_of_flame hadm ho

/-! ## Changed input, negative: a no-flame sample, a missed sample, a complete log -/

/-- The failed witness is compatible with a no-flame sample at every instant of `[2, 15]`. -/
theorem failed_noFlameAt {τ : ℝ} (h2 : 2 ≤ τ) (h15 : τ ≤ 15) : noFlameAt τ failed :=
  noFlameAt_iff.2 ⟨xLock, failed_visits_lock h2 h15, lockout_ne_burning⟩

/-- The fired witness is compatible with a no-flame sample at every instant of `[5, 15]`. -/
theorem fired_noFlameAt {τ : ℝ} (h5 : 5 ≤ τ) (h15 : τ ≤ 15) : noFlameAt τ fired :=
  noFlameAt_iff.2 ⟨cool τ, fired_visits_cool h5 h15, lockout_ne_burning⟩

/-- **Adding a no-flame sample at minute 10 leaves `everFired` mixed.** -/
theorem noFlame_mixed : Mixed M (record₀.and (noFlameAt 10)) everFired :=
  Mixed.intro fired failed fired_adm ⟨fired_record, fired_noFlameAt (by norm_num) (by norm_num)⟩
    fired_everFired failed_adm ⟨failed_record, failed_noFlameAt (by norm_num) (by norm_num)⟩
    failed_not_everFired

/-- **A no-flame sample at minute 10 alone leaves `everFired` mixed**: the finding `noFlame_mixed` with the
starting record removed. -/
theorem noFlame_alone_mixed : Mixed M (noFlameAt 10) everFired := noFlame_mixed.drop_left

/-- **A missed sample adds the empty observation**, and the finding stays mixed. -/
theorem missed_sample_mixed : Mixed M (record₀.and Obs.none) everFired :=
  record_mixed.weaken fun _ hc ho => ⟨hc, ho, trivial⟩

/-- **At the instant of the `fire` step both sample readings are compatible with the fired witness**: the present
before the step is in trial and the present after it is burning.  A no-flame sample at an instant does not exclude
flame at that instant. -/
theorem flame_and_noFlame_at_event : ((flameAt 2).and (noFlameAt 2)) fired :=
  ⟨fired_flameAt le_rfl (by norm_num),
    noFlameAt_iff.2
      ⟨xTrial, fireHist_of_fireTrialTail (fireTrialTail_visits_trial (by norm_num) le_rfl), trial_ne_burning⟩⟩

/-- **The complete log of the failed witness, added to the starting record, determines `everFired` false**
(interface `determinedFalse_of_and_log`). -/
theorem failedLog_determinedFalse :
    DeterminedFalse M (record₀.and (HistCase.log failed.ops)) everFired := by
  rw [failed_ops]
  exact determinedFalse_of_and_log failed failed_adm failed_record failed_ops failedLog_no_fire

/-- **The complete log of the fired witness, added to the starting record, determines `everFired` true**
(interface `determinedTrue_of_and_log`). -/
theorem firedLog_determinedTrue :
    DeterminedTrue M (record₀.and (HistCase.log fired.ops)) everFired := by
  rw [fired_ops]
  exact determinedTrue_of_and_log fired fired_adm fired_record fired_ops firedLog_fire

/-- **The complete log of the failed witness alone determines `everFired` false** (interface
`determinedFalse_of_log`): the finding `failedLog_determinedFalse` with the starting record removed. -/
theorem failedLog_alone_determinedFalse : DeterminedFalse M (HistCase.log failed.ops) everFired := by
  rw [failed_ops]
  exact determinedFalse_of_log failed failed_adm failed_ops failedLog_no_fire

/-- **The complete log of the fired witness alone determines `everFired` true** (interface
`determinedTrue_of_log`): the finding `firedLog_determinedTrue` with the starting record removed. -/
theorem firedLog_alone_determinedTrue : DeterminedTrue M (HistCase.log fired.ops) everFired := by
  rw [fired_ops]
  exact determinedTrue_of_log fired fired_adm fired_ops firedLog_fire

/-- **A negative sample is not a complete log.**  Some admissible case compatible with the starting record and the
no-flame sample at minute 10 has timed operations different from those of the failed witness. -/
theorem negative_sample_not_log :
    ∃ h : FCase, M.Adm h ∧ (record₀.and (noFlameAt 10)) h ∧ h.ops ≠ failed.ops :=
  ⟨fired, fired_adm, ⟨fired_record, fired_noFlameAt (by norm_num) (by norm_num)⟩, fun e => ops_differ e.symm⟩

/-- **A missed sample is not a complete log.** -/
theorem missed_sample_not_log : ∃ h : FCase, M.Adm h ∧ record₀ h ∧ h.ops ≠ failed.ops := by
  obtain ⟨h, hadm, ho, hne⟩ := negative_sample_not_log
  exact ⟨h, hadm, ho.1, hne⟩

/-! ## The observed response and the burner -/

/-- Level-burning: a flame sample at minute 15 reads "flame" (the stop present is burning). -/
theorem still_flameAt15 : flameAt 15 still :=
  flameAt_iff.2 ⟨xBurn, still.hist.visits_stop, rfl⟩

/-- **A cool reading at minute 15 with a continuous call is compatible with the burner burning at minute 15.**
The declared laws set no minimum heating rate, so the cool report does not bear on the burner. -/
theorem burning_at_15_with_cool_reading : Feasible M (record₀.and (flameAt 15)) :=
  Feasible.intro still still_adm ⟨still_record, still_flameAt15⟩

/-- **The cool entry excludes an admissible case with a continuous call**: some admissible case has the call on
throughout and is not compatible with the cool report. -/
theorem cool_excludes : Feasible M (callThroughout.and fun h => ¬ coolAt15 h) :=
  Feasible.intro hot hot_adm ⟨hot_call, hot_not_cool⟩

/-- **A not-cool report at minute 15 alone determines `everFired` true.**  Surviving case: `hot`.  The universal
step is `warm_fired`, whose controlling premise is the drift law: outside `burning` the temperature does not rise,
steps keep the temperature, and the start is at `20`.  The call entry is not used. -/
theorem warm_alone_determinedTrue : DeterminedTrue M (supplyAir.reports false) everFired :=
  DeterminedTrue.intro hot hot_adm hot_warm fun _ hadm ho => warm_fired hadm (not_cool_of_warm ho)

/-- **A continuous call and a not-cool report at minute 15 determine `everFired` true**: the other report of the
supply-air probe, in place of the cool one in the starting record. -/
theorem warm_determinedTrue :
    DeterminedTrue M (callThroughout.and (supplyAir.reports false)) everFired :=
  warm_alone_determinedTrue.refine (fun _ hc ho => ⟨hc, ho.2⟩) hot hot_adm ⟨hot_call, hot_warm⟩

/-! ## Unresolved application of the determined-false rule -/

/-- **Pending at the starting record.**  The surviving case `failed` is in hand; the premise "no admissible case
compatible with `record₀` fired" is missing. -/
def noFire_pending : Pending (DeterminedFalse M record₀ everFired) :=
  DeterminedFalse.pending failed failed_adm failed_record

/-- The missing premise, written out. -/
theorem noFire_pending_missing :
    noFire_pending.Missing = ∀ c, M.Adm c → record₀ c → ¬ everFired c := rfl

/-- **The missing premise is false in this model**: the fired witness refutes it. -/
theorem noFire_pending_refuted : ¬ noFire_pending.Missing :=
  fun h => h fired fired_adm fired_record fired_everFired

/-- So the determined-false rule cannot fire at the starting record. -/
theorem record_not_determinedFalse : ¬ DeterminedFalse M record₀ everFired :=
  not_determinedFalse_of_counter fired fired_adm fired_record fired_everFired

/-- **Pending with the complete log added**: the same rule, the same surviving case. -/
def noFire_pending_log : Pending (DeterminedFalse M (record₀.and (HistCase.log failed.ops)) everFired) :=
  DeterminedFalse.pending failed failed_adm ⟨failed_record, rfl⟩

/-- With the complete log in the record the missing premise is proved: occurrence is read off the log. -/
theorem noFire_pending_log_supplied : noFire_pending_log.Missing :=
  fun _ _ ho hocc => failedLog_no_fire ((HistCase.occurs_iff_of_log (ho.2.trans failed_ops)).1 hocc)

/-- **Settled**: supplying the premise closes the application (interface `Pending.close`). -/
theorem noFire_log_settled : DeterminedFalse M (record₀.and (HistCase.log failed.ops)) everFired :=
  noFire_pending_log.close noFire_pending_log_supplied

/-! ## What the declared laws do not say -/

/-- **No minimum heating rate.**  A burning segment whose temperature stays at `20` is admissible on every
interval. -/
theorem burning_may_stay_level (a b : ℝ) : furnace.L.Adm a b (fun _ => xBurn) :=
  const_adm a b xBurn

end

/-- **Conflicting readings of the response.**  The starting record contains the cool report of the supply-air
probe; with the not-cool report of the same probe added, no admissible case is compatible (interface
`impossible_of_conflicting_reports`, `Impossible.mono`).  The model has cases (`record_mixed`), so it is the record
that fails.  This is the one finding on `everFired` that the starting record changes: the not-cool report alone
is determined true (`warm_alone_determinedTrue`). -/
theorem warm_with_record_impossible : Impossible M (record₀.and (supplyAir.reports false)) :=
  (impossible_of_conflicting_reports M supplyAir (r := true) (r' := false) (by decide)).mono
    fun _ hc ho => ⟨hc, ho.1.2, ho.2⟩

end ASIInterp.Dynamics13.Furnace
