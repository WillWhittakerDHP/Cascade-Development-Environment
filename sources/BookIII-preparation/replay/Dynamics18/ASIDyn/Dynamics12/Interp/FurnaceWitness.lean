import ASIDyn.Dynamics12.Interp.FurnaceModel

/-!
# ASIDyn.Dynamics12.Interp.FurnaceWitness — lawful fifteen-minute histories from one actual start

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics12 interpretation.  Witnesses in the model of `FurnaceModel` (laws F, S, O unchanged).  Time is in
minutes, the observed interval is `[0, 15]`.

## Presents

| Name | call | controller | burner | blower | air |
|---|---|---|---|---|---|
| `s0` | on | idle | off | on | cool |
| `s1` | on | trial | off | on | cool |
| `sR` | on | run | firing | on | cool |
| `sL` | on | lockout | off | on | cool |
| `sH` | on | run | firing | on | hot |
| `sHotIdle` | on | idle | off | on | hot |
| `sLH` | on | lockout | off | on | hot |

The blower is on in all seven.  The histories below do not operate it.

## Histories (words at the identity key)

| Word | Pieces |
|---|---|
| `wFail` | rest `s0` on `[0,1]`; `attempt` at 1; rest `s1` on `[1,2]`; `failAttempt` at 2; rest `sL` on `[2,15]` |
| `wFire` | as `wFail` to minute 2; `ignite` at 2; rest `sR` on `[2,4]`; `shutdown` at 4; rest `sL` on `[4,15]` |
| `wLate` | as `wFail` to minute 2; `ignite` at 2; rest `sR` on `[2,15]` |
| `wThrough` | rest `sR` on `[0,15]` |
| `wHot` | as `wFire` to minute 2; rest `sR` on `[2,3]`; `reach` at 3; rest `sH` on `[3,15]` |
| `wFlash` | as `wFail` to minute 2; `ignite` at 2; `shutdown` at 2; rest `sL` on `[2,15]` |
| `wHotIdle` | rest `sHotIdle` on `[0,15]` |
| `wIdle` | rest `s0` on `[0,15]` |
| `wHotFell` | as `wHot` to minute 3; `sH` on `[3,4]`; `shutdown` at 4; `sLH` on `[4,10]`; `fall` at 10; `sL` to 15 |

`wFail` and `wFire` are the commissioned pair: **the same actual start `s0`, the same actual end `sL`**, the call
active throughout, the air cool at minute 15.  They are identical up to minute 2.  `wFail` has a failed attempt
and no firing.  `wFire` fires on `[2, 4]` and shuts down eleven minutes before the final observation.
`wLate`, `wThrough`, `wHot`, `wFlash`, `wHotIdle`, `wIdle` and `wHotFell` are controls used in `FurnaceRecord`.

That the pair has the same actual END rests on one coincidence of the declared effects: `shutdown` and
`failAttempt` both leave the controller in `lockout`.  The same actual START and the equal inspection records
do not depend on it.

## Results, per word

* `*_real`: the labelled realization at the identity key (actual shared junctions: every event's two readouts
  are the actual presents on either side).
* `*_chain`: the pieces are chained in time from 0 to 15.
* `fail_run`, `fire_run`: the timed `Run fur 0 15 s0 sL`, by the inherited erasure and time chain
  (`opRealizes_run`).  They are one proposition: a `Run` relates two ends and does not carry the history.
* `fail_ops`, `fire_ops`: the typed-operation skeletons.
* `reads_*`: every reading of the word, written out.  `*_start`, `*_end`: the readings at minutes 0 and 15.
* `fail_real_ends`, `fire_real_ends`: every realization of the word starts at `s0` and ends at `sL`.  At the
  identity key the word fixes its actual start and end.  `fail_fire_readings_differ`: the two words present
  different histories.

Scope.  Nine words in one declared model.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Furnace

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.RecordBridge ASIMath.Dynamics.Readings
  ASIMath.Dynamics.ActualHistory

/-! ## Presents -/

/-- Call on, controller idle, burner off, blower on, air cool. -/
def s0 : Pres := ⟨true, Ctrl.idle, false, true, false⟩

/-- An ignition attempt in progress. -/
def s1 : Pres := ⟨true, Ctrl.trial, false, true, false⟩

/-- Burner firing, air still cool. -/
def sR : Pres := ⟨true, Ctrl.run, true, true, false⟩

/-- Lockout: call on, burner off, air cool. -/
def sL : Pres := ⟨true, Ctrl.lockout, false, true, false⟩

/-- Burner firing, air hot. -/
def sH : Pres := ⟨true, Ctrl.run, true, true, true⟩

theorem s0_formed : Formed s0 := by decide
theorem s1_formed : Formed s1 := by decide
theorem sR_formed : Formed sR := by decide
theorem sL_formed : Formed sL := by decide
theorem sH_formed : Formed sH := by decide

/-! ## The typed steps between them -/

theorem ev_attempt : Ev Op.attempt s0 s1 := ⟨s0_formed, ⟨rfl, rfl⟩, rfl⟩
theorem ev_ignite : Ev Op.ignite s1 sR := ⟨s1_formed, rfl, rfl⟩
theorem ev_fail : Ev Op.failAttempt s1 sL := ⟨s1_formed, rfl, rfl⟩
theorem ev_shutdown : Ev Op.shutdown sR sL := ⟨sR_formed, rfl, rfl⟩
theorem ev_reach : Ev Op.reach sR sH := ⟨sR_formed, ⟨rfl, rfl⟩, rfl⟩

noncomputable section

/-! ## The five words -/

/-- **Failed attempt, no firing.** -/
def wFail : Word :=
  [OpPiece.seg 0 1 (fun _ => s0), OpPiece.evt 1 Op.attempt s0 s1, OpPiece.seg 1 2 (fun _ => s1),
    OpPiece.evt 2 Op.failAttempt s1 sL, OpPiece.seg 2 15 (fun _ => sL)]

/-- **Fired on `[2, 4]`, shut down, then lockout to minute 15.** -/
def wFire : Word :=
  [OpPiece.seg 0 1 (fun _ => s0), OpPiece.evt 1 Op.attempt s0 s1, OpPiece.seg 1 2 (fun _ => s1),
    OpPiece.evt 2 Op.ignite s1 sR, OpPiece.seg 2 4 (fun _ => sR), OpPiece.evt 4 Op.shutdown sR sL,
    OpPiece.seg 4 15 (fun _ => sL)]

/-- Fired from minute 2 through minute 15, air still cool. -/
def wLate : Word :=
  [OpPiece.seg 0 1 (fun _ => s0), OpPiece.evt 1 Op.attempt s0 s1, OpPiece.seg 1 2 (fun _ => s1),
    OpPiece.evt 2 Op.ignite s1 sR, OpPiece.seg 2 15 (fun _ => sR)]

/-- Firing for the whole interval, air still cool. -/
def wThrough : Word := [OpPiece.seg 0 15 (fun _ => sR)]

/-- Fired from minute 2, air hot from minute 3. -/
def wHot : Word :=
  [OpPiece.seg 0 1 (fun _ => s0), OpPiece.evt 1 Op.attempt s0 s1, OpPiece.seg 1 2 (fun _ => s1),
    OpPiece.evt 2 Op.ignite s1 sR, OpPiece.seg 2 3 (fun _ => sR), OpPiece.evt 3 Op.reach sR sH,
    OpPiece.seg 3 15 (fun _ => sH)]

/-! ## Realizations, time chains, runs -/

/-- The common first two minutes, followed by any word realized from `s1`. -/
theorem real_prefix {ms : Word} {y : Pres} (h : OpRealizes fur Ev (id : Pres → Pres) ms s1 y) :
    OpRealizes fur Ev (id : Pres → Pres)
      (OpPiece.seg 0 1 (fun _ => s0) :: OpPiece.evt 1 Op.attempt s0 s1 :: ms) s0 y :=
  real_rest s0_formed zero_le_one (real_evt ev_attempt h)

theorem fail_real : OpRealizes fur Ev (id : Pres → Pres) wFail s0 sL :=
  real_prefix (real_rest s1_formed one_le_two (real_evt ev_fail
    (real_rest sL_formed (by norm_num) (real_nil sL_formed))))

theorem fire_real : OpRealizes fur Ev (id : Pres → Pres) wFire s0 sL :=
  real_prefix (real_rest s1_formed one_le_two (real_evt ev_ignite
    (real_rest sR_formed (by norm_num) (real_evt ev_shutdown
      (real_rest sL_formed (by norm_num) (real_nil sL_formed))))))

theorem late_real : OpRealizes fur Ev (id : Pres → Pres) wLate s0 sR :=
  real_prefix (real_rest s1_formed one_le_two (real_evt ev_ignite
    (real_rest sR_formed (by norm_num) (real_nil sR_formed))))

theorem through_real : OpRealizes fur Ev (id : Pres → Pres) wThrough sR sR :=
  real_rest sR_formed (by norm_num) (real_nil sR_formed)

theorem hot_real : OpRealizes fur Ev (id : Pres → Pres) wHot s0 sH :=
  real_prefix (real_rest s1_formed one_le_two (real_evt ev_ignite
    (real_rest sR_formed (by norm_num) (real_evt ev_reach
      (real_rest sH_formed (by norm_num) (real_nil sH_formed))))))

theorem fail_chain : KChain (0 : ℝ) (wFail.map OpPiece.forget) 15 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fire_chain : KChain (0 : ℝ) (wFire.map OpPiece.forget) 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem late_chain : KChain (0 : ℝ) (wLate.map OpPiece.forget) 15 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem through_chain : KChain (0 : ℝ) (wThrough.map OpPiece.forget) 15 := ⟨rfl, rfl⟩

theorem hot_chain : KChain (0 : ℝ) (wHot.map OpPiece.forget) 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The realization of `wFail` yields `Run fur 0 15 s0 sL`, by the inherited erasure and time chain. -/
theorem fail_run : Run fur 0 15 s0 sL := opRealizes_run hEv wFail 0 15 s0 sL fail_chain fail_real

/-- The realization of `wFire` yields the SAME proposition `Run fur 0 15 s0 sL`.  `Run` is an endpoint
relation: it records that `sL` is reachable from `s0` over `[0, 15]` and nothing of the history between.  The
two histories are told apart by their words (`fail_fire_readings_differ`), not by their runs. -/
theorem fire_run : Run fur 0 15 s0 sL := opRealizes_run hEv wFire 0 15 s0 sL fire_chain fire_real

theorem fail_lawful : Lawful fur Ev 0 15 wFail := ⟨fail_chain, s0, sL, fail_real⟩
theorem fire_lawful : Lawful fur Ev 0 15 wFire := ⟨fire_chain, s0, sL, fire_real⟩
theorem through_lawful : Lawful fur Ev 0 15 wThrough := ⟨through_chain, sR, sR, through_real⟩

/-! ## The typed-operation skeletons (inherited `opsOf`) -/

/-- **`wFail`: an attempt at minute 1 and its failure at minute 2.  No `ignite`.** -/
theorem fail_ops : opsOf wFail = [((1 : ℝ), Op.attempt), (2, Op.failAttempt)] := rfl

/-- **`wFire`: an attempt at 1, the start of the burner at 2, shutdown at 4.**  The attempt and the operation
that starts the burner are separate pieces of the word. -/
theorem fire_ops : opsOf wFire = [((1 : ℝ), Op.attempt), (2, Op.ignite), (4, Op.shutdown)] := rfl

/-! ## Every reading, written out -/

theorem reads_fail {t : ℝ} {k : Pres} : Reads wFail t k ↔
    (0 ≤ t ∧ t ≤ 1 ∧ s0 = k) ∨ (t = 1 ∧ (k = s0 ∨ k = s1)) ∨ (1 ≤ t ∧ t ≤ 2 ∧ s1 = k) ∨
      (t = 2 ∧ (k = s1 ∨ k = sL)) ∨ (2 ≤ t ∧ t ≤ 15 ∧ sL = k) ∨ False := Iff.rfl

theorem reads_fire {t : ℝ} {k : Pres} : Reads wFire t k ↔
    (0 ≤ t ∧ t ≤ 1 ∧ s0 = k) ∨ (t = 1 ∧ (k = s0 ∨ k = s1)) ∨ (1 ≤ t ∧ t ≤ 2 ∧ s1 = k) ∨
      (t = 2 ∧ (k = s1 ∨ k = sR)) ∨ (2 ≤ t ∧ t ≤ 4 ∧ sR = k) ∨ (t = 4 ∧ (k = sR ∨ k = sL)) ∨
      (4 ≤ t ∧ t ≤ 15 ∧ sL = k) ∨ False := Iff.rfl

theorem reads_late {t : ℝ} {k : Pres} : Reads wLate t k ↔
    (0 ≤ t ∧ t ≤ 1 ∧ s0 = k) ∨ (t = 1 ∧ (k = s0 ∨ k = s1)) ∨ (1 ≤ t ∧ t ≤ 2 ∧ s1 = k) ∨
      (t = 2 ∧ (k = s1 ∨ k = sR)) ∨ (2 ≤ t ∧ t ≤ 15 ∧ sR = k) ∨ False := Iff.rfl

theorem reads_through {t : ℝ} {k : Pres} : Reads wThrough t k ↔ (0 ≤ t ∧ t ≤ 15 ∧ sR = k) ∨ False :=
  Iff.rfl

theorem reads_hot {t : ℝ} {k : Pres} : Reads wHot t k ↔
    (0 ≤ t ∧ t ≤ 1 ∧ s0 = k) ∨ (t = 1 ∧ (k = s0 ∨ k = s1)) ∨ (1 ≤ t ∧ t ≤ 2 ∧ s1 = k) ∨
      (t = 2 ∧ (k = s1 ∨ k = sR)) ∨ (2 ≤ t ∧ t ≤ 3 ∧ sR = k) ∨ (t = 3 ∧ (k = sR ∨ k = sH)) ∨
      (3 ≤ t ∧ t ≤ 15 ∧ sH = k) ∨ False := Iff.rfl

/-! ## `wFail`: which presents, and the two ends -/

/-- Every reading of `wFail` is one of `s0`, `s1`, `sL`. -/
theorem fail_states {t : ℝ} {k : Pres} (h : Reads wFail t k) : k = s0 ∨ k = s1 ∨ k = sL := by
  rcases reads_fail.1 h with ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | h
  · exact Or.inl e.symm
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inl e.symm)
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)
  · exact Or.inr (Or.inr e.symm)
  · exact h.elim

/-- The one reading of `wFail` at minute 0 is `s0`. -/
theorem fail_start {k : Pres} : Reads wFail 0 k ↔ k = s0 := by
  constructor
  · intro h
    rcases reads_fail.1 h with ⟨-, -, e⟩ | ⟨h1, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -⟩ | ⟨h1, -, -⟩ | h
    · exact e.symm
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact h.elim
  · intro e
    exact reads_fail.2 (Or.inl ⟨le_refl 0, zero_le_one, e.symm⟩)

/-- The one reading of `wFail` at minute 15 is `sL`. -/
theorem fail_end {k : Pres} : Reads wFail 15 k ↔ k = sL := by
  constructor
  · intro h
    rcases reads_fail.1 h with ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, -, e⟩ | h
    · exact absurd h2 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact e.symm
    · exact h.elim
  · intro e
    exact reads_fail.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, le_refl 15, e.symm⟩)))))

/-! ## `wFire`: which presents and when, and the two ends -/

/-- Every reading of `wFire` is `s0`, `s1` or `sL`, or it is `sR` at a time of `[2, 4]`. -/
theorem fire_states {t : ℝ} {k : Pres} (h : Reads wFire t k) :
    (k = s0 ∨ k = s1 ∨ k = sL) ∨ (k = sR ∧ 2 ≤ t ∧ t ≤ 4) := by
  rcases reads_fire.1 h with ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | ⟨ht, e | e⟩ | ⟨h1, h2, e⟩ |
    ⟨ht, e | e⟩ | ⟨-, -, e⟩ | h
  · exact Or.inl (Or.inl e.symm)
  · exact Or.inl (Or.inl e)
  · exact Or.inl (Or.inr (Or.inl e))
  · exact Or.inl (Or.inr (Or.inl e.symm))
  · exact Or.inl (Or.inr (Or.inl e))
  · exact Or.inr ⟨e, ht.ge, ht.le.trans (by norm_num)⟩
  · exact Or.inr ⟨e.symm, h1, h2⟩
  · exact Or.inr ⟨e, le_trans (by norm_num) ht.ge, ht.le⟩
  · exact Or.inl (Or.inr (Or.inr e))
  · exact Or.inl (Or.inr (Or.inr e.symm))
  · exact h.elim

/-- `sR` is read at every time of the closed interval `[2, 4]`. -/
theorem fire_reads_sR {t : ℝ} (h1 : 2 ≤ t) (h2 : t ≤ 4) : Reads wFire t sR :=
  reads_fire.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))

/-- **On the open interval `(2, 4)` the only reading is `sR`.** -/
theorem fire_interior {t : ℝ} {k : Pres} (hlo : 2 < t) (hhi : t < 4) (h : Reads wFire t k) : k = sR := by
  rcases reads_fire.1 h with ⟨-, h2, -⟩ | ⟨ht, -⟩ | ⟨-, h2, -⟩ | ⟨ht, -⟩ | ⟨-, -, e⟩ | ⟨ht, -⟩ |
    ⟨h1, -, -⟩ | h
  · linarith
  · linarith
  · linarith
  · linarith
  · exact e.symm
  · linarith
  · linarith
  · exact h.elim

/-- The one reading of `wFire` at minute 0 is `s0`. -/
theorem fire_start {k : Pres} : Reads wFire 0 k ↔ k = s0 := by
  constructor
  · intro h
    rcases reads_fire.1 h with ⟨-, -, e⟩ | ⟨h1, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -⟩ |
      ⟨h1, -, -⟩ | h
    · exact e.symm
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact h.elim
  · intro e
    exact reads_fire.2 (Or.inl ⟨le_refl 0, zero_le_one, e.symm⟩)

/-- The one reading of `wFire` at minute 15 is `sL`. -/
theorem fire_end {k : Pres} : Reads wFire 15 k ↔ k = sL := by
  constructor
  · intro h
    rcases reads_fire.1 h with ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ |
      ⟨-, -, e⟩ | h
    · exact absurd h2 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact e.symm
    · exact h.elim
  · intro e
    exact reads_fire.2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, le_refl 15, e.symm⟩)))))))

/-- **The two readings at the ignition instant**: before (`s1`, burner off) and after (`sR`, firing). -/
theorem fire_junction_ignite : Reads wFire 2 s1 ∧ Reads wFire 2 sR :=
  ⟨reads_fire.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))),
    reads_fire.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))⟩

/-- **The two readings at the shutdown instant**: before (`sR`, firing) and after (`sL`, burner off). -/
theorem fire_junction_shutdown : Reads wFire 4 sR ∧ Reads wFire 4 sL :=
  ⟨reads_fire.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))))),
    reads_fire.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))))⟩

/-! ## `wLate`, `wThrough`, `wHot` -/

theorem late_states {t : ℝ} {k : Pres} (h : Reads wLate t k) : k = s0 ∨ k = s1 ∨ k = sR := by
  rcases reads_late.1 h with ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | h
  · exact Or.inl e.symm
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inl e.symm)
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)
  · exact Or.inr (Or.inr e.symm)
  · exact h.elim

/-- The one reading of `wLate` at minute 15 is `sR`: firing, air cool. -/
theorem late_end {k : Pres} : Reads wLate 15 k ↔ k = sR := by
  constructor
  · intro h
    rcases reads_late.1 h with ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, -, e⟩ | h
    · exact absurd h2 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact absurd h2 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact e.symm
    · exact h.elim
  · intro e
    exact reads_late.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, le_refl 15, e.symm⟩)))))

theorem late_start_read : Reads wLate 0 s0 := reads_late.2 (Or.inl ⟨le_refl 0, zero_le_one, rfl⟩)

/-- Every reading of `wThrough` is `sR`. -/
theorem through_states {t : ℝ} {k : Pres} (h : Reads wThrough t k) : k = sR := by
  rcases reads_through.1 h with ⟨-, -, e⟩ | h
  · exact e.symm
  · exact h.elim

theorem through_reads {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 15) : Reads wThrough t sR :=
  reads_through.2 (Or.inl ⟨h1, h2, rfl⟩)

/-- `wHot` reads the hot present at minute 15. -/
theorem hot_end_read : Reads wHot 15 sH :=
  reads_hot.2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, le_refl 15, rfl⟩)))))))

/-! ## At the identity key the word fixes its actual start and end -/

/-- **Every realization of `wFail` starts at `s0` and ends at `sL`** (generic `start_unique`, `end_unique`). -/
theorem fail_real_ends {x y : Pres} (h : OpRealizes fur Ev (id : Pres → Pres) wFail x y) :
    x = s0 ∧ y = sL :=
  ⟨start_unique (List.cons_ne_nil _ _) h fail_real, end_unique (List.cons_ne_nil _ _) h fail_real⟩

/-- **Every realization of `wFire` starts at `s0` and ends at `sL`**: the same two presents as `wFail`. -/
theorem fire_real_ends {x y : Pres} (h : OpRealizes fur Ev (id : Pres → Pres) wFire x y) :
    x = s0 ∧ y = sL :=
  ⟨start_unique (List.cons_ne_nil _ _) h fire_real, end_unique (List.cons_ne_nil _ _) h fire_real⟩

/-- **The two words present different histories**: at minute 3 `wFire` reads the firing present and `wFail`
does not.  (Different words can present one history; a difference of readings cannot.) -/
theorem fail_fire_readings_differ : Reads wFire 3 sR ∧ ¬ Reads wFail 3 sR := by
  refine ⟨fire_reads_sR (by norm_num) (by norm_num), fun h => ?_⟩
  rcases fail_states h with e | e | e
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact absurd e (by decide)

/-! ## Further control histories

`wFlash`, `wHotIdle` and `wHotFell` are adopted from the separated review (`REVIEW_DYN12_A`, probes `P03`,
`P05`, `P11`). -/

/-- Call on, idle, burner off, blower on, air HOT. -/
def sHotIdle : Pres := ⟨true, Ctrl.idle, false, true, true⟩

/-- Lockout with the air still hot. -/
def sLH : Pres := ⟨true, Ctrl.lockout, false, true, true⟩

theorem sHotIdle_formed : Formed sHotIdle := by decide
theorem sLH_formed : Formed sLH := by decide

/-- **Zero-duration firing.**  Ignite at minute 2 and shut down at the same instant.  No segment in `run`. -/
def wFlash : Word :=
  [OpPiece.seg 0 1 (fun _ => s0), OpPiece.evt 1 Op.attempt s0 s1, OpPiece.seg 1 2 (fun _ => s1),
    OpPiece.evt 2 Op.ignite s1 sR, OpPiece.evt 2 Op.shutdown sR sL, OpPiece.seg 2 15 (fun _ => sL)]

/-- Idle for fifteen minutes with the air hot from the start. -/
def wHotIdle : Word := [OpPiece.seg 0 15 (fun _ => sHotIdle)]

/-- Fired from 2, air hot from 3, shut down at 4, air cool again from 10. -/
def wHotFell : Word :=
  [OpPiece.seg 0 1 (fun _ => s0), OpPiece.evt 1 Op.attempt s0 s1, OpPiece.seg 1 2 (fun _ => s1),
    OpPiece.evt 2 Op.ignite s1 sR, OpPiece.seg 2 3 (fun _ => sR), OpPiece.evt 3 Op.reach sR sH,
    OpPiece.seg 3 4 (fun _ => sH), OpPiece.evt 4 Op.shutdown sH sLH, OpPiece.seg 4 10 (fun _ => sLH),
    OpPiece.evt 10 Op.fall sLH sL, OpPiece.seg 10 15 (fun _ => sL)]

theorem flash_real : OpRealizes fur Ev (id : Pres → Pres) wFlash s0 sL :=
  real_prefix (real_rest s1_formed one_le_two (real_evt ev_ignite (real_evt ev_shutdown
    (real_rest sL_formed (by norm_num) (real_nil sL_formed)))))

theorem flash_chain : KChain (0 : ℝ) (wFlash.map OpPiece.forget) 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hotIdle_real : OpRealizes fur Ev (id : Pres → Pres) wHotIdle sHotIdle sHotIdle :=
  real_rest sHotIdle_formed (by norm_num) (real_nil sHotIdle_formed)

theorem hotIdle_chain : KChain (0 : ℝ) (wHotIdle.map OpPiece.forget) 15 := ⟨rfl, rfl⟩

theorem ev_shutdown_hot : Ev Op.shutdown sH sLH := ⟨sH_formed, rfl, rfl⟩
theorem ev_fall : Ev Op.fall sLH sL := ⟨sLH_formed, ⟨rfl, rfl⟩, rfl⟩

theorem hotFell_real : OpRealizes fur Ev (id : Pres → Pres) wHotFell s0 sL :=
  real_prefix (real_rest s1_formed one_le_two (real_evt ev_ignite
    (real_rest sR_formed (by norm_num) (real_evt ev_reach
      (real_rest sH_formed (by norm_num) (real_evt ev_shutdown_hot
        (real_rest sLH_formed (by norm_num) (real_evt ev_fall
          (real_rest sL_formed (by norm_num) (real_nil sL_formed))))))))))

theorem hotFell_chain : KChain (0 : ℝ) (wHotFell.map OpPiece.forget) 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem reads_flash {t : ℝ} {k : Pres} : Reads wFlash t k ↔
    (0 ≤ t ∧ t ≤ 1 ∧ s0 = k) ∨ (t = 1 ∧ (k = s0 ∨ k = s1)) ∨ (1 ≤ t ∧ t ≤ 2 ∧ s1 = k) ∨
      (t = 2 ∧ (k = s1 ∨ k = sR)) ∨ (t = 2 ∧ (k = sR ∨ k = sL)) ∨ (2 ≤ t ∧ t ≤ 15 ∧ sL = k) ∨ False :=
  Iff.rfl

theorem reads_hotIdle {t : ℝ} {k : Pres} : Reads wHotIdle t k ↔ (0 ≤ t ∧ t ≤ 15 ∧ sHotIdle = k) ∨ False :=
  Iff.rfl

theorem reads_hotFell {t : ℝ} {k : Pres} : Reads wHotFell t k ↔
    (0 ≤ t ∧ t ≤ 1 ∧ s0 = k) ∨ (t = 1 ∧ (k = s0 ∨ k = s1)) ∨ (1 ≤ t ∧ t ≤ 2 ∧ s1 = k) ∨
      (t = 2 ∧ (k = s1 ∨ k = sR)) ∨ (2 ≤ t ∧ t ≤ 3 ∧ sR = k) ∨ (t = 3 ∧ (k = sR ∨ k = sH)) ∨
      (3 ≤ t ∧ t ≤ 4 ∧ sH = k) ∨ (t = 4 ∧ (k = sH ∨ k = sLH)) ∨ (4 ≤ t ∧ t ≤ 10 ∧ sLH = k) ∨
      (t = 10 ∧ (k = sLH ∨ k = sL)) ∨ (10 ≤ t ∧ t ≤ 15 ∧ sL = k) ∨ False := Iff.rfl

/-- Every reading of `wFlash` is `s0`, `s1` or `sL`, or it is `sR` at the instant 2. -/
theorem flash_states {t : ℝ} {k : Pres} (h : Reads wFlash t k) :
    (k = s0 ∨ k = s1 ∨ k = sL) ∨ (k = sR ∧ t = 2) := by
  rcases reads_flash.1 h with ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | ⟨ht, e | e⟩ | ⟨ht, e | e⟩ |
    ⟨-, -, e⟩ | h
  · exact Or.inl (Or.inl e.symm)
  · exact Or.inl (Or.inl e)
  · exact Or.inl (Or.inr (Or.inl e))
  · exact Or.inl (Or.inr (Or.inl e.symm))
  · exact Or.inl (Or.inr (Or.inl e))
  · exact Or.inr ⟨e, ht⟩
  · exact Or.inr ⟨e, ht⟩
  · exact Or.inl (Or.inr (Or.inr e))
  · exact Or.inl (Or.inr (Or.inr e.symm))
  · exact h.elim

/-- The firing-side reading of `wFlash` at the instant 2 (the after-readout of `ignite`). -/
theorem flash_reads_sR : Reads wFlash 2 sR :=
  reads_flash.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))

/-- A burner-off reading of `wFlash` at the same instant. -/
theorem flash_reads_s1 : Reads wFlash 2 s1 :=
  reads_flash.2 (Or.inr (Or.inr (Or.inl ⟨one_le_two, le_refl 2, rfl⟩)))

/-- The one reading of `wFlash` at minute 15 is `sL`. -/
theorem flash_end_read : Reads wFlash 15 sL :=
  reads_flash.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, le_refl 15, rfl⟩))))))

/-- After minute 2 the only reading of `wLate` is `sR`. -/
theorem late_interior {t : ℝ} {k : Pres} (hlo : 2 < t) (h : Reads wLate t k) : k = sR := by
  rcases reads_late.1 h with ⟨-, h2, -⟩ | ⟨ht, -⟩ | ⟨-, h2, -⟩ | ⟨ht, -⟩ | ⟨-, -, e⟩ | h
  · linarith
  · linarith
  · linarith
  · linarith
  · exact e.symm
  · exact h.elim

theorem late_reads_sR {t : ℝ} (h1 : 2 ≤ t) (h2 : t ≤ 15) : Reads wLate t sR :=
  reads_late.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))

/-- Call on and idle for the whole interval: nothing happens. -/
def wIdle : Word := [OpPiece.seg 0 15 (fun _ => s0)]

theorem idle_real : OpRealizes fur Ev (id : Pres → Pres) wIdle s0 s0 :=
  real_rest s0_formed (by norm_num) (real_nil s0_formed)

theorem idle_chain : KChain (0 : ℝ) (wIdle.map OpPiece.forget) 15 := ⟨rfl, rfl⟩

theorem reads_idle {t : ℝ} {k : Pres} : Reads wIdle t k ↔ (0 ≤ t ∧ t ≤ 15 ∧ s0 = k) ∨ False := Iff.rfl

/-- Every reading of `wHotFell` has the call active. -/
theorem hotFell_call_on {t : ℝ} {k : Pres} (h : Reads wHotFell t k) : k.call = true := by
  rcases reads_hotFell.1 h with ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | ⟨-, e | e⟩ |
    ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | ⟨-, e | e⟩ | ⟨-, -, e⟩ | h
  all_goals first | exact h.elim | (subst e; rfl)

/-- The one reading of `wHotFell` at minute 15 is `sL`. -/
theorem hotFell_end {k : Pres} (h : Reads wHotFell 15 k) : k = sL := by
  rcases reads_hotFell.1 h with ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ |
    ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, -, e⟩ | h
  all_goals first | exact h.elim | exact e.symm | (exfalso; linarith)

/-- `wHotFell` reads the hot firing present at minute 3 and the firing present at minute 2. -/
theorem hotFell_reads : Reads wHotFell 3 sH ∧ Reads wHotFell 2 sR :=
  ⟨reads_hotFell.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))))),
    reads_hotFell.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))⟩

end

end ASIInterp.Dynamics.Furnace
