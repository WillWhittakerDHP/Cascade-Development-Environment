import Pinned.BookIIIPreparation.BookIII.Source.HistDuration
import Pinned.BookIIIPreparation.ASIMath.Context
import Mathlib.Tactic.NormNum

/-!
# BookIII.Source.Furnace — the declared furnace model of the Dynamics sources, verbatim

Historical source, not new mathematics: byte-for-byte excerpts of
`ASIDyn/Dynamics12/Interp/FurnaceModel.lean` (presents, formation, guards, effects, typed steps, the dynamics
`fur`), `ASIDyn/Dynamics12/Interp/FurnaceWitness.lean` and `ASIDyn/Dynamics14/Interp/Furnace.lean` (named
presents and steps, `hold`), and `ASIDyn/Dynamics16/Interp/Furnace.lean` (step laws of the channels, the two
histories at clock `4`).  A declared model: nothing here describes an appliance.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Furnace

open ASIMath

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: Ctrl  (source lines 96-102)
/-- Controller phase. -/
inductive Ctrl where
  | idle
  | trial
  | run
  | lockout
  deriving DecidableEq
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: Op  (source lines 104-116)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: Pres  (source lines 118-125)
/-- A present of the furnace model. -/
structure Pres where
  call : Bool
  ctrl : Ctrl
  burner : Bool
  blower : Bool
  hot : Bool
  deriving DecidableEq
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: Formed  (source lines 127-129)
/-- **Law F.**  The burner fires exactly in the `run` phase; the controller is out of `idle` only under a call. -/
def Formed (x : Pres) : Prop :=
  (x.burner = true ↔ x.ctrl = Ctrl.run) ∧ (x.ctrl ≠ Ctrl.idle → x.call = true)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: instance : DecidablePred Formed := fun x => by  (source lines 131-133)
instance : DecidablePred Formed := fun x => by
  unfold Formed
  infer_instance
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: Pre  (source lines 135-146)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: post  (source lines 148-159)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: Ev  (source lines 161-162)
/-- **A step of the typed operation `o`**: from a formed present that meets the guard, to the result. -/
def Ev (o : Op) (x y : Pres) : Prop := Formed x ∧ Pre o x ∧ y = post o x
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: On  (source lines 164-165)
/-- The burner is firing. -/
def On (x : Pres) : Prop := x.burner = true
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: bool_clash  (source lines 173-174)
theorem bool_clash {b : Bool} (h₁ : b = false) (h₂ : b = true) : False :=
  Bool.false_ne_true (h₁.symm.trans h₂)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: post_formed  (source lines 176-203)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: ev_formed  (source lines 205-209)
/-- Both ends of a typed step are formed. -/
theorem ev_formed {o : Op} {x y : Pres} (h : Ev o x y) : Formed x ∧ Formed y := by
  obtain ⟨hx, hp, e⟩ := h
  rw [e]
  exact ⟨hx, post_formed hx hp⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: post_burner_off  (source lines 211-216)
/-- **No operation other than `ignite` turns the burner on.** -/
theorem post_burner_off {o : Op} {x : Pres} (ho : o ≠ Op.ignite) (hx : x.burner = false) :
    (post o x).burner = false := by
  cases o
  case ignite => exact absurd rfl ho
  all_goals first | exact hx | rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: burner_on_only_by_ignite  (source lines 218-226)
/-- **The burner goes from off to on by `ignite` only.** -/
theorem burner_on_only_by_ignite {o : Op} {x y : Pres} (h : Ev o x y) (hx : x.burner = false)
    (hy : y.burner = true) : o = Op.ignite := by
  apply Classical.byContradiction
  intro ho
  have e : y.burner = false := by
    rw [h.2.2]
    exact post_burner_off ho hx
  exact bool_clash e hy
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: ignite_starts  (source lines 228-237)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: attempt_keeps_burner  (source lines 239-243)
/-- **The attempt is not the start of the burner**: it changes the controller phase only. -/
theorem attempt_keeps_burner {x y : Pres} (h : Ev Op.attempt x y) :
    y.burner = x.burner ∧ y.ctrl = Ctrl.trial := by
  rw [h.2.2]
  exact ⟨rfl, rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: fail_keeps_off  (source lines 245-254)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: both_permitted_after_attempt  (source lines 256-261)
/-- **After an attempt both ignition and failure are permitted.**  The model does not choose. -/
theorem both_permitted_after_attempt {x y : Pres} (h : Ev Op.attempt x y) :
    (∃ z, Ev Op.ignite y z) ∧ (∃ z, Ev Op.failAttempt y z) := by
  have hy : Formed y := (ev_formed h).2
  have ht : y.ctrl = Ctrl.trial := (attempt_keeps_burner h).2
  exact ⟨⟨post Op.ignite y, hy, ht, rfl⟩, ⟨post Op.failAttempt y, hy, ht, rfl⟩⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: post_hot_off  (source lines 263-268)
/-- No operation other than `reach` makes the indication hot. -/
theorem post_hot_off {o : Op} {x : Pres} (ho : o ≠ Op.reach) (hx : x.hot = false) :
    (post o x).hot = false := by
  cases o
  case reach => exact absurd rfl ho
  all_goals first | exact hx | rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: hot_only_by_reach  (source lines 270-283)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: blower_not_read  (source lines 285-286)
/-- **Formation does not read the blower.** -/
theorem blower_not_read {x : Pres} (b : Bool) (hx : Formed x) : Formed { x with blower := b } := hx
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: ev_blower_indep  (source lines 288-297)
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
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: blower_ops_free  (source lines 299-304)
/-- **The blower operations are permitted at every formed present with the matching blower state**, whatever
the call, the controller, the burner and the air; they change nothing else. -/
theorem blower_ops_free {x : Pres} (hx : Formed x) :
    (x.blower = false → Ev Op.blowerOn x { x with blower := true }) ∧
      (x.blower = true → Ev Op.blowerOff x { x with blower := false }) :=
  ⟨fun hb => ⟨hx, hb, rfl⟩, fun hb => ⟨hx, hb, rfl⟩⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: lockout_absorbing  (source lines 306-322)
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
-- END EXCERPT

noncomputable section

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: fur  (source lines 328-334)
/-- **The furnace dynamics** (laws F, S, O).  Segments are formed throughout and constant; events are the typed
steps. -/
def fur : Dyn ℝ Pres :=
  Dyn.ofFormation Formed (ConstOn (fun x : Pres => x)) (fun x y => ∃ o, Ev o x y)
    (fun a x _ => constOn_unit _ a x) (fun h => by
      obtain ⟨o, ho⟩ := h
      exact ev_formed ho)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: hEv  (source lines 336-337)
/-- Erasure premise: every typed step is an event of `fur`. -/
theorem hEv : ∀ (o : Op) (x y : Pres), Ev o x y → fur.E x y := fun o _ _ h => ⟨o, h⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: persist  (source lines 339-343)
/-- **Law S, permission.**  A formed present may persist over any interval, whatever its burner and air
indication.  This is the supplied law that permits a cool reading at the end of an interval in which the burner
fired. -/
theorem persist {x : Pres} (hx : Formed x) (a b : ℝ) : fur.L.Adm a b (fun _ => x) :=
  ⟨fun _ _ _ => hx, fun _ _ _ => rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceModel.lean :: seg_const  (source lines 345-348)
/-- **Law S, constraint.**  On a segment the present does not change. -/
theorem seg_const {a b : ℝ} {p : ℝ → Pres} (h : fur.L.Adm a b p) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) :
    p t = p a :=
  h.2 t h1 h2
-- END EXCERPT

end

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: s0  (source lines 73-74)
/-- Call on, controller idle, burner off, blower on, air cool. -/
def s0 : Pres := ⟨true, Ctrl.idle, false, true, false⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: s1  (source lines 76-77)
/-- An ignition attempt in progress. -/
def s1 : Pres := ⟨true, Ctrl.trial, false, true, false⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: sR  (source lines 79-80)
/-- Burner firing, air still cool. -/
def sR : Pres := ⟨true, Ctrl.run, true, true, false⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: sL  (source lines 82-83)
/-- Lockout: call on, burner off, air cool. -/
def sL : Pres := ⟨true, Ctrl.lockout, false, true, false⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: s0_formed  (source lines 88-88)
theorem s0_formed : Formed s0 := by decide
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: s1_formed  (source lines 89-89)
theorem s1_formed : Formed s1 := by decide
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: sR_formed  (source lines 90-90)
theorem sR_formed : Formed sR := by decide
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: sL_formed  (source lines 91-91)
theorem sL_formed : Formed sL := by decide
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: ev_attempt  (source lines 96-96)
theorem ev_attempt : Ev Op.attempt s0 s1 := ⟨s0_formed, ⟨rfl, rfl⟩, rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: ev_ignite  (source lines 97-97)
theorem ev_ignite : Ev Op.ignite s1 sR := ⟨s1_formed, rfl, rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics12/Interp/FurnaceWitness.lean :: ev_shutdown  (source lines 99-99)
theorem ev_shutdown : Ev Op.shutdown sR sL := ⟨sR_formed, rfl, rfl⟩
-- END EXCERPT

end ASIInterp.Dynamics.Furnace

namespace ASIInterp.Dynamics14.Furnace

open ASIMath ASIMath.Inquiry ASIInterp.Dynamics.Furnace

noncomputable section

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Interp/Furnace.lean :: RCase  (source lines 160-161)
/-- The cases: actual histories of the Dynamics12 dynamics over `[0, 15]`. -/
abbrev RCase : Type := HistCase fur Ev (0 : ℝ) 15
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Interp/Furnace.lean :: sQ  (source lines 232-233)
/-- Call off, idle, burner off: the present after a release. -/
def sQ : Pres := ⟨false, Ctrl.idle, false, true, false⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Interp/Furnace.lean :: sQ_formed  (source lines 235-235)
theorem sQ_formed : Formed sQ := by decide
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Interp/Furnace.lean :: ev_release_run  (source lines 237-238)
/-- Release while the burner fires: the burner goes off with the call. -/
theorem ev_release_run : Ev Op.callOff sR sQ := ⟨sR_formed, rfl, rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Interp/Furnace.lean :: ev_release_idle  (source lines 240-241)
/-- Release while idle. -/
theorem ev_release_idle : Ev Op.callOff s0 sQ := ⟨s0_formed, rfl, rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Interp/Furnace.lean :: ev_restart  (source lines 243-244)
/-- Restart: the thermostat calls again. -/
theorem ev_restart : Ev Op.callOn sQ s0 := ⟨sQ_formed, rfl, rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics14/Interp/Furnace.lean :: hold  (source lines 246-248)
/-- Hold a formed present over `[a, b]`, then continue. -/
def hold {a b c : ℝ} {x y : Pres} (hx : Formed x) (hab : a ≤ b) (tail : Hist fur Ev b c x y) : Hist fur Ev a c x y :=
  Hist.seg (fun _ => x) hab (persist hx a b) rfl tail
-- END EXCERPT

end

end ASIInterp.Dynamics14.Furnace

namespace ASIInterp.Dynamics16.Furnace

open ASIMath ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace

noncomputable section

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: Demand  (source lines 76-77)
/-- The thermostat calls. -/
abbrev Demand (x : Pres) : Prop := x.call = true
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: Firing  (source lines 78-79)
/-- The burner fires. -/
abbrev Firing (x : Pres) : Prop := x.burner = true
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: Hot  (source lines 80-81)
/-- The air indication is hot. -/
abbrev Hot (x : Pres) : Prop := x.hot = true
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: burnerStep  (source lines 83-88)
/-- **Burner step law.**  `ignite` turns it on; `shutdown` and `callOff` turn it off; nothing else touches it. -/
def burnerStep : Op → Bool → Bool
  | Op.ignite, _ => true
  | Op.shutdown, _ => false
  | Op.callOff, _ => false
  | _, b => b
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: callStep  (source lines 90-94)
/-- Demand step law. -/
def callStep : Op → Bool → Bool
  | Op.callOn, _ => true
  | Op.callOff, _ => false
  | _, b => b
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: hotStep  (source lines 96-100)
/-- Air indication step law. -/
def hotStep : Op → Bool → Bool
  | Op.reach, _ => true
  | Op.fall, _ => false
  | _, b => b
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: burner_law  (source lines 102-105)
theorem burner_law : ∀ o u w, Ev o u w → w.burner = burnerStep o u.burner := by
  intro o u w h
  obtain ⟨-, -, rfl⟩ := h
  cases o <;> rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: call_law  (source lines 107-110)
theorem call_law : ∀ o u w, Ev o u w → w.call = callStep o u.call := by
  intro o u w h
  obtain ⟨-, -, rfl⟩ := h
  cases o <;> rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: hot_law  (source lines 112-115)
theorem hot_law : ∀ o u w, Ev o u w → w.hot = hotStep o u.hot := by
  intro o u w h
  obtain ⟨-, -, rfl⟩ := h
  cases o <;> rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: segConstB_fur  (source lines 117-122)
/-- **Law S, read on any two-valued field**: every channel is constant on every closed segment of `fur`. -/
theorem segConstB_fur (q : Pres → Bool) :
    ∀ {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y), h.SegConstB q
  | _, _, _, _, Hist.done _ _ _ => trivial
  | _, _, _, _, Hist.seg _ _ hp _ rest => ⟨fun _ h1 h2 => congrArg q (seg_const hp h1 h2), segConstB_fur q rest⟩
  | _, _, _, _, Hist.evt _ _ rest => segConstB_fur q rest
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: firing_of_log  (source lines 126-129)
/-- **Firing time from the exact typed log** and the start burner condition. -/
theorem firing_of_log {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {l : List (ℝ × Op)} (hl : h.ops = l) :
    h.TimeIn Firing a c (Hist.logScan burnerStep x.burner a c l) :=
  Hist.timeIn_of_log (fun v : Pres => v.burner) burnerStep burner_law h (segConstB_fur _ h) rfl hl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: demand_of_log  (source lines 131-133)
theorem demand_of_log {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {l : List (ℝ × Op)} (hl : h.ops = l) :
    h.TimeIn Demand a c (Hist.logScan callStep x.call a c l) :=
  Hist.timeIn_of_log (fun v : Pres => v.call) callStep call_law h (segConstB_fur _ h) rfl hl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: burnerOp  (source lines 147-153)
/-- The operations a burner monitor records. -/
def burnerOp (o : Op) : Bool :=
  match o with
  | Op.ignite => true
  | Op.shutdown => true
  | Op.callOff => true
  | _ => false
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: monitor_scan  (source lines 155-158)
/-- **A reduced monitor**: the exact log filtered to `ignite`, `shutdown`, `callOff`, in order, gives the same scan. -/
theorem monitor_scan (β : Bool) (t c : ℝ) (l : List (ℝ × Op)) :
    Hist.logScan burnerStep β t c (l.filter fun e => burnerOp e.2) = Hist.logScan burnerStep β t c l :=
  logScan_filter burnerStep burnerOp (fun o ho β => by cases o <;> first | rfl | exact absurd ho (by decide)) β t c l
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: relThenFireHist  (source lines 392-396)
/-- At time `4`: release and restore the call, then attempt and ignite; firing from `4` to `15`. -/
def relThenFireHist : Hist fur Ev 0 15 s0 sR :=
  hold (b := 4) s0_formed (by norm_num) (Hist.evt Op.callOff ev_release_idle (Hist.evt Op.callOn ev_restart
    (Hist.evt Op.attempt ev_attempt (Hist.evt Op.ignite ev_ignite
      (hold (b := 15) sR_formed (by norm_num) (Hist.done 15 sR sR_formed))))))
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: fireThenRelHist  (source lines 398-402)
/-- At time `4`: attempt and ignite, then release and restore the call; never firing for positive time. -/
def fireThenRelHist : Hist fur Ev 0 15 s0 s0 :=
  hold (b := 4) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt (Hist.evt Op.ignite ev_ignite
    (Hist.evt Op.callOff ev_release_run (Hist.evt Op.callOn ev_restart
      (hold (b := 15) s0_formed (by norm_num) (Hist.done 15 s0 s0_formed))))))
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: relThenFire  (source lines 404-404)
def relThenFire : RCase := ⟨s0, sR, relThenFireHist⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: fireThenRel  (source lines 405-405)
def fireThenRel : RCase := ⟨s0, s0, fireThenRelHist⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: relThenFire_ops  (source lines 410-411)
theorem relThenFire_ops :
    relThenFire.ops = [(4, Op.callOff), (4, Op.callOn), (4, Op.attempt), (4, Op.ignite)] := rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: fireThenRel_ops  (source lines 412-413)
theorem fireThenRel_ops :
    fireThenRel.ops = [(4, Op.attempt), (4, Op.ignite), (4, Op.callOff), (4, Op.callOn)] := rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: relThenFire_firing  (source lines 415-416)
theorem relThenFire_firing : relThenFire.hist.TimeIn Firing 0 15 11 :=
  (firing_of_log relThenFire.hist relThenFire_ops).of_eq (by norm_num [Hist.logScan, burnerStep, relThenFire, s0])
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Furnace.lean :: fireThenRel_firing  (source lines 418-419)
theorem fireThenRel_firing : fireThenRel.hist.TimeIn Firing 0 15 0 :=
  (firing_of_log fireThenRel.hist fireThenRel_ops).of_eq (by norm_num [Hist.logScan, burnerStep, fireThenRel, s0])
-- END EXCERPT

end

end ASIInterp.Dynamics16.Furnace
