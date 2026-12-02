import ASIDyn.Dynamics07.Math.ConstSegments
import ASIDyn.Dynamics12.Math.ActualHistory

/-!
# ASIDyn.Dynamics12.Interp.FurnaceModel — a small furnace model under declared laws

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics12 interpretation.  A declared model for "the furnace was on for :15 and it never got hot".  It is not
a model of any appliance.  No heat-transfer equation is used and nothing is inferred about an actual furnace.

## Subjects and roles

A present (`Pres`) has five named parts.

| Field | Subject | Role |
|---|---|---|
| `call` | thermostat | the call for heat is active |
| `ctrl` | controller | phase: `idle`, `trial` (an ignition attempt is in progress), `run`, `lockout` |
| `burner` | burner | the burner is firing |
| `blower` | blower | the blower is operating |
| `hot` | supply air | the indication at the declared location is at or above the declared threshold |

"Cool" means `hot = false`.  The location and the threshold are declared and fixed; the model does not say
what they are.

## Declared laws

**F (formation, at every instant).**  `Formed`: the burner fires exactly in the `run` phase, and the controller
is out of `idle` only under a call.  The blower and the air indication are not read by formation.

**S (segments).**  `fur` is `Dyn.ofFormation Formed (ConstOn id) …`: on a segment the present is formed
throughout and does not change.  Every change is a typed operation at an instant.  In particular the air
indication does not drift on a segment, whether or not the burner fires.

**O (typed operations).**  `Pre o x` is the guard and `post o x` the result.

| Operation | Guard | Effect |
|---|---|---|
| `callOn` | no call | call |
| `callOff` | call | no call; controller to `idle`; burner off |
| `attempt` | call, `idle` | controller to `trial` |
| `ignite` | `trial` | controller to `run`; burner on |
| `failAttempt` | `trial` | controller to `lockout` |
| `shutdown` | `run` | controller to `lockout`; burner off |
| `blowerOn`, `blowerOff` | blower off, on | blower on, off |
| `reach` | burner firing, air cool | air hot |
| `fall` | burner off, air hot | air cool |

The **attempt** (`attempt`) and the operation that **starts the burner** (`ignite`) are different operations:
`attempt_keeps_burner`, `ignite_starts`.  After an attempt both `ignite` and `failAttempt` are permitted
(`both_permitted_after_attempt`); the model does not say which happens.

**The law that permits a cool endpoint in both commissioned histories** is S together with the guard of
`reach`: a formed present may persist over any interval (`persist`), firing or not, with the indication
unchanged, and `reach` is permitted while firing and never compelled.  So the burner may fire for a positive
time with the air still cool.  A law that bounded the warm-up time would be a further supplied law; none is
declared here.  That is not the only route to a cool endpoint after firing: `reach` followed by `fall` gives
one in which the air did get hot (`FurnaceRecord.cool_end_not_never_hot`).  So a warm-up bound alone would not
make the endpoint reading informative.

**Nothing is compelled.**  Every formed present may persist (`persist`), so "call on, idle for fifteen minutes"
is lawful and has the common inspection record (`FurnaceRecord.idle_common`).  "The furnace was on" is
represented by the call alone.  **Lockout is absorbing under a call** (`lockout_absorbing`): a step from
`lockout` is `callOff` or stays there, so the model has no retry while the call stays on.  Both are limits of the
declared model, not claims about a furnace.

**The blower carries no law.**  Formation does not read it (`blower_not_read`), no other operation reads or
writes it (`ev_blower_indep`), and its own two operations are always permitted (`blower_ops_free`).

## Results

* `post_formed`: every operation takes formed presents to formed presents.
* `burner_on_only_by_ignite`, `post_burner_off`: the burner goes from off to on by `ignite` and by nothing else.
* `hot_only_by_reach`, `post_hot_off`: the indication goes from cool to hot by `reach` and by nothing else, and
  `reach` needs the burner firing.
* `blower_not_read`, `ev_blower_indep`, `blower_ops_free`: the blower is decoupled from everything else.
* `fail_keeps_off`: a failed attempt leaves the burner off.
* `fur_segFit`: segments fit at every key (inherited `segFit_ofFormation_const`).
* `real_nil`, `real_rest`, `real_evt`: building a labelled realization at the identity key piece by piece.
  `real_seg_inv`, `real_evt_inv`: reading one back.  `reads_formed`: every reading of a realized word is a
  formed present.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Furnace

universe uK

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.RecordBridge ASIMath.Dynamics.Readings
  ASIMath.Dynamics.ActualHistory

/-! ## Presents and operations -/

/-- Controller phase. -/
inductive Ctrl where
  | idle
  | trial
  | run
  | lockout
  deriving DecidableEq

/-- Typed operations. -/
inductive Op where
  | callOn
  | callOff
  | attempt
  | ignite
  | failAttempt
  | shutdown
  | blowerOn
  | blowerOff
  | reach
  | fall
  deriving DecidableEq

/-- A present of the furnace model. -/
structure Pres where
  call : Bool
  ctrl : Ctrl
  burner : Bool
  blower : Bool
  hot : Bool
  deriving DecidableEq

/-- **Law F.**  The burner fires exactly in the `run` phase; the controller is out of `idle` only under a call. -/
def Formed (x : Pres) : Prop :=
  (x.burner = true ↔ x.ctrl = Ctrl.run) ∧ (x.ctrl ≠ Ctrl.idle → x.call = true)

instance : DecidablePred Formed := fun x => by
  unfold Formed
  infer_instance

/-- **Law O, guards.** -/
def Pre : Op → Pres → Prop
  | Op.callOn, x => x.call = false
  | Op.callOff, x => x.call = true
  | Op.attempt, x => x.call = true ∧ x.ctrl = Ctrl.idle
  | Op.ignite, x => x.ctrl = Ctrl.trial
  | Op.failAttempt, x => x.ctrl = Ctrl.trial
  | Op.shutdown, x => x.ctrl = Ctrl.run
  | Op.blowerOn, x => x.blower = false
  | Op.blowerOff, x => x.blower = true
  | Op.reach, x => x.burner = true ∧ x.hot = false
  | Op.fall, x => x.burner = false ∧ x.hot = true

/-- **Law O, effects.** -/
def post : Op → Pres → Pres
  | Op.callOn, x => { x with call := true }
  | Op.callOff, x => { x with call := false, ctrl := Ctrl.idle, burner := false }
  | Op.attempt, x => { x with ctrl := Ctrl.trial }
  | Op.ignite, x => { x with ctrl := Ctrl.run, burner := true }
  | Op.failAttempt, x => { x with ctrl := Ctrl.lockout }
  | Op.shutdown, x => { x with ctrl := Ctrl.lockout, burner := false }
  | Op.blowerOn, x => { x with blower := true }
  | Op.blowerOff, x => { x with blower := false }
  | Op.reach, x => { x with hot := true }
  | Op.fall, x => { x with hot := false }

/-- **A step of the typed operation `o`**: from a formed present that meets the guard, to the result. -/
def Ev (o : Op) (x y : Pres) : Prop := Formed x ∧ Pre o x ∧ y = post o x

/-- The burner is firing. -/
def On (x : Pres) : Prop := x.burner = true

instance : DecidablePred On := fun x => by
  unfold On
  infer_instance

/-! ## The laws agree with each other -/

theorem bool_clash {b : Bool} (h₁ : b = false) (h₂ : b = true) : False :=
  Bool.false_ne_true (h₁.symm.trans h₂)

/-- **Every operation keeps formation.** -/
theorem post_formed {o : Op} {x : Pres} (hx : Formed x) (hp : Pre o x) : Formed (post o x) := by
  cases o
  case callOn => exact ⟨hx.1, fun _ => rfl⟩
  case callOff =>
    exact ⟨⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (by decide : Ctrl.idle ≠ Ctrl.run)⟩,
      fun h => absurd rfl h⟩
  case attempt =>
    have hi : x.ctrl = Ctrl.idle := hp.2
    exact ⟨⟨fun hb => absurd (hi.symm.trans (hx.1.1 hb)) (by decide : Ctrl.idle ≠ Ctrl.run),
      fun h => absurd h (by decide : Ctrl.trial ≠ Ctrl.run)⟩, fun _ => hp.1⟩
  case ignite =>
    have ht : x.ctrl = Ctrl.trial := hp
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩,
      fun _ => hx.2 (fun h => absurd (ht.symm.trans h) (by decide : Ctrl.trial ≠ Ctrl.idle))⟩
  case failAttempt =>
    have ht : x.ctrl = Ctrl.trial := hp
    exact ⟨⟨fun hb => absurd (ht.symm.trans (hx.1.1 hb)) (by decide : Ctrl.trial ≠ Ctrl.run),
      fun h => absurd h (by decide : Ctrl.lockout ≠ Ctrl.run)⟩,
      fun _ => hx.2 (fun h => absurd (ht.symm.trans h) (by decide : Ctrl.trial ≠ Ctrl.idle))⟩
  case shutdown =>
    have hr : x.ctrl = Ctrl.run := hp
    exact ⟨⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (by decide : Ctrl.lockout ≠ Ctrl.run)⟩,
      fun _ => hx.2 (fun h => absurd (hr.symm.trans h) (by decide : Ctrl.run ≠ Ctrl.idle))⟩
  case blowerOn => exact hx
  case blowerOff => exact hx
  case reach => exact hx
  case fall => exact hx

/-- Both ends of a typed step are formed. -/
theorem ev_formed {o : Op} {x y : Pres} (h : Ev o x y) : Formed x ∧ Formed y := by
  obtain ⟨hx, hp, e⟩ := h
  rw [e]
  exact ⟨hx, post_formed hx hp⟩

/-- **No operation other than `ignite` turns the burner on.** -/
theorem post_burner_off {o : Op} {x : Pres} (ho : o ≠ Op.ignite) (hx : x.burner = false) :
    (post o x).burner = false := by
  cases o
  case ignite => exact absurd rfl ho
  all_goals first | exact hx | rfl

/-- **The burner goes from off to on by `ignite` only.** -/
theorem burner_on_only_by_ignite {o : Op} {x y : Pres} (h : Ev o x y) (hx : x.burner = false)
    (hy : y.burner = true) : o = Op.ignite := by
  apply Classical.byContradiction
  intro ho
  have e : y.burner = false := by
    rw [h.2.2]
    exact post_burner_off ho hx
  exact bool_clash e hy

/-- **The operation that starts the burner**: before it the burner is off, after it the burner fires. -/
theorem ignite_starts {x y : Pres} (h : Ev Op.ignite x y) : x.burner = false ∧ y.burner = true := by
  obtain ⟨hx, hp, e⟩ := h
  have ht : x.ctrl = Ctrl.trial := hp
  refine ⟨?_, ?_⟩
  · cases hb : x.burner
    · rfl
    · exact absurd (ht.symm.trans (hx.1.1 hb)) (by decide : Ctrl.trial ≠ Ctrl.run)
  · rw [e]
    rfl

/-- **The attempt is not the start of the burner**: it changes the controller phase only. -/
theorem attempt_keeps_burner {x y : Pres} (h : Ev Op.attempt x y) :
    y.burner = x.burner ∧ y.ctrl = Ctrl.trial := by
  rw [h.2.2]
  exact ⟨rfl, rfl⟩

/-- A failed attempt leaves the burner off. -/
theorem fail_keeps_off {x y : Pres} (h : Ev Op.failAttempt x y) : x.burner = false ∧ y.burner = false := by
  obtain ⟨hx, hp, e⟩ := h
  have ht : x.ctrl = Ctrl.trial := hp
  have hb : x.burner = false := by
    cases hb : x.burner
    · rfl
    · exact absurd (ht.symm.trans (hx.1.1 hb)) (by decide : Ctrl.trial ≠ Ctrl.run)
  rw [e]
  exact ⟨hb, hb⟩

/-- **After an attempt both ignition and failure are permitted.**  The model does not choose. -/
theorem both_permitted_after_attempt {x y : Pres} (h : Ev Op.attempt x y) :
    (∃ z, Ev Op.ignite y z) ∧ (∃ z, Ev Op.failAttempt y z) := by
  have hy : Formed y := (ev_formed h).2
  have ht : y.ctrl = Ctrl.trial := (attempt_keeps_burner h).2
  exact ⟨⟨post Op.ignite y, hy, ht, rfl⟩, ⟨post Op.failAttempt y, hy, ht, rfl⟩⟩

/-- No operation other than `reach` makes the indication hot. -/
theorem post_hot_off {o : Op} {x : Pres} (ho : o ≠ Op.reach) (hx : x.hot = false) :
    (post o x).hot = false := by
  cases o
  case reach => exact absurd rfl ho
  all_goals first | exact hx | rfl

/-- **The indication goes from cool to hot by `reach` only, and `reach` needs the burner firing.** -/
theorem hot_only_by_reach {o : Op} {x y : Pres} (h : Ev o x y) (hx : x.hot = false) (hy : y.hot = true) :
    o = Op.reach ∧ x.burner = true := by
  have ho : o = Op.reach := by
    apply Classical.byContradiction
    intro ho
    have e : y.hot = false := by
      rw [h.2.2]
      exact post_hot_off ho hx
    exact bool_clash e hy
  refine ⟨ho, ?_⟩
  have hp := h.2.1
  rw [ho] at hp
  exact hp.1

/-- **Formation does not read the blower.** -/
theorem blower_not_read {x : Pres} (b : Bool) (hx : Formed x) : Formed { x with blower := b } := hx

/-- **No operation other than the two blower operations reads or writes the blower.**  A step of any other
operation is a step with the blower set either way.  (Adopted from the separated review, `REVIEW_DYN12_A`,
probe `P05`.) -/
theorem ev_blower_indep {o : Op} {x y : Pres} (b : Bool) (h : Ev o x y) (h1 : o ≠ Op.blowerOn)
    (h2 : o ≠ Op.blowerOff) : Ev o { x with blower := b } { y with blower := b } := by
  obtain ⟨hx, hp, e⟩ := h
  rw [e]
  refine ⟨hx, ?_, ?_⟩
  · cases o <;> first | exact hp | exact absurd rfl h1 | exact absurd rfl h2
  · cases o <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- **The blower operations are permitted at every formed present with the matching blower state**, whatever
the call, the controller, the burner and the air; they change nothing else. -/
theorem blower_ops_free {x : Pres} (hx : Formed x) :
    (x.blower = false → Ev Op.blowerOn x { x with blower := true }) ∧
      (x.blower = true → Ev Op.blowerOff x { x with blower := false }) :=
  ⟨fun hb => ⟨hx, hb, rfl⟩, fun hb => ⟨hx, hb, rfl⟩⟩

/-- **Lockout is absorbing under a call.**  A step from `lockout` is `callOff` or stays in `lockout`.  (Adopted
from the delta check of the separated review, `REVIEW_DYN12_A_DELTA`, probe `Q05`.) -/
theorem lockout_absorbing {o : Op} {x y : Pres} (hx : x.ctrl = Ctrl.lockout) (h : Ev o x y) :
    o = Op.callOff ∨ y.ctrl = Ctrl.lockout := by
  obtain ⟨-, hp, e⟩ := h
  rw [e]
  cases o
  case callOff => exact Or.inl rfl
  case callOn => exact Or.inr hx
  case attempt => exact absurd (hx.symm.trans hp.2) (by decide)
  case ignite => exact absurd (hx.symm.trans hp) (by decide)
  case failAttempt => exact absurd (hx.symm.trans hp) (by decide)
  case shutdown => exact absurd (hx.symm.trans hp) (by decide)
  case blowerOn => exact Or.inr hx
  case blowerOff => exact Or.inr hx
  case reach => exact Or.inr hx
  case fall => exact Or.inr hx

/-! ## The dynamics -/

noncomputable section

/-- **The furnace dynamics** (laws F, S, O).  Segments are formed throughout and constant; events are the typed
steps. -/
def fur : Dyn ℝ Pres :=
  Dyn.ofFormation Formed (ConstOn (fun x : Pres => x)) (fun x y => ∃ o, Ev o x y)
    (fun a x _ => constOn_unit _ a x) (fun h => by
      obtain ⟨o, ho⟩ := h
      exact ev_formed ho)

/-- Erasure premise: every typed step is an event of `fur`. -/
theorem hEv : ∀ (o : Op) (x y : Pres), Ev o x y → fur.E x y := fun o _ _ h => ⟨o, h⟩

/-- **Law S, permission.**  A formed present may persist over any interval, whatever its burner and air
indication.  This is the supplied law that permits a cool reading at the end of an interval in which the burner
fired. -/
theorem persist {x : Pres} (hx : Formed x) (a b : ℝ) : fur.L.Adm a b (fun _ => x) :=
  ⟨fun _ _ _ => hx, fun _ _ _ => rfl⟩

/-- **Law S, constraint.**  On a segment the present does not change. -/
theorem seg_const {a b : ℝ} {p : ℝ → Pres} (h : fur.L.Adm a b p) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) :
    p t = p a :=
  h.2 t h1 h2

/-- Segments fit at every key (inherited constant-segment lemma). -/
theorem fur_segFit {K : Type uK} (π : Pres → K) : SegFit fur π :=
  segFit_ofFormation_const Formed (fun x y => ∃ o, Ev o x y) (fun a x _ => constOn_unit _ a x)
    (fun h => by
      obtain ⟨o, ho⟩ := h
      exact ev_formed ho) π

/-! ## Labelled realizations at the identity key, piece by piece -/

/-- Words at the identity key: the retained values are presents. -/
abbrev Word : Type := List (OpPiece ℝ Pres Op)

theorem real_nil {x : Pres} (hx : Formed x) : OpRealizes fur Ev (id : Pres → Pres) ([] : Word) x x :=
  ⟨rfl, hx⟩

/-- Rest at `x` over `[a, b]`, then the remaining word from `x`. -/
theorem real_rest {x y : Pres} {ms : Word} {a b : ℝ} (hx : Formed x) (hab : a ≤ b)
    (h : OpRealizes fur Ev (id : Pres → Pres) ms x y) :
    OpRealizes fur Ev (id : Pres → Pres) (OpPiece.seg a b (fun _ => x) :: ms) x y :=
  ⟨fun _ => x, hab, persist hx a b, rfl, fun _ _ _ => rfl, h⟩

/-- The typed step `x → z` at `a`, then the remaining word from `z`. -/
theorem real_evt {o : Op} {x z y : Pres} {ms : Word} {a : ℝ} (he : Ev o x z)
    (h : OpRealizes fur Ev (id : Pres → Pres) ms z y) :
    OpRealizes fur Ev (id : Pres → Pres) (OpPiece.evt a o x z :: ms) x y :=
  ⟨z, he, rfl, rfl, h⟩

/-- **Reading back a segment piece.**  The start is formed, the supplied profile is the start on the whole
interval, and the remaining word is realized from the same present. -/
theorem real_seg_inv {a b : ℝ} {q : ℝ → Pres} {ms : Word} {x y : Pres}
    (h : OpRealizes fur Ev (id : Pres → Pres) (OpPiece.seg a b q :: ms) x y) :
    a ≤ b ∧ Formed x ∧ (∀ t, a ≤ t → t ≤ b → q t = x) ∧ OpRealizes fur Ev (id : Pres → Pres) ms x y := by
  obtain ⟨p, hab, hp, hpa, hag, hr⟩ := h
  have hc : ∀ t, a ≤ t → t ≤ b → p t = x := fun t h1 h2 => (seg_const hp h1 h2).trans hpa
  have hb : p b = x := hc b hab (le_refl b)
  have hfx : Formed x := by
    have hf : Formed (p a) := fur.formed hp a (le_refl a) hab
    rw [hpa] at hf
    exact hf
  rw [hb] at hr
  exact ⟨hab, hfx, fun t h1 h2 => (hag t h1 h2).symm.trans (hc t h1 h2), hr⟩

/-- **Reading back an event piece.**  The first readout is the actual start, the step is the recorded
operation, and the remaining word is realized from the second readout. -/
theorem real_evt_inv {a : ℝ} {o : Op} {k l : Pres} {ms : Word} {x y : Pres}
    (h : OpRealizes fur Ev (id : Pres → Pres) (OpPiece.evt a o k l :: ms) x y) :
    k = x ∧ Ev o x l ∧ OpRealizes fur Ev (id : Pres → Pres) ms l y := by
  obtain ⟨z, hE, hk, hl, hr⟩ := h
  have hk' : x = k := hk
  have hl' : z = l := hl
  rw [hl'] at hE hr
  exact ⟨hk'.symm, hE, hr⟩

/-- **Every reading of a realized word at the identity key is a formed present.**  The readings of an actual
history are actual presents, and law F holds of each. -/
theorem reads_formed : ∀ (w : Word) (x y : Pres), OpRealizes fur Ev (id : Pres → Pres) w x y →
    ∀ (t : ℝ) (k : Pres), Reads w t k → Formed k
  | [], _, _, _ => fun _ _ h => h.elim
  | OpPiece.seg a b q :: ms, x, y, h => by
    intro t k hr
    obtain ⟨-, hfx, hq, h'⟩ := real_seg_inv h
    rcases hr with ⟨h1, h2, e⟩ | hr
    · rw [← e, hq t h1 h2]
      exact hfx
    · exact reads_formed ms x y h' t k hr
  | OpPiece.evt a o k₁ l₁ :: ms, x, y, h => by
    intro t k hr
    obtain ⟨hk, hE, h'⟩ := real_evt_inv h
    rcases hr with ⟨-, e | e⟩ | hr
    · rw [e, hk]
      exact hE.1
    · rw [e]
      exact (ev_formed hE).2
    · exact reads_formed ms l₁ y h' t k hr

end

end ASIInterp.Dynamics.Furnace
