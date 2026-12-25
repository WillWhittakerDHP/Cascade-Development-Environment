import CascadeMemory.Histories.Time.LoggedValues
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.DeriveFintype

/-!
# A furnace whose log does not order the operations of one instant

A furnace has a call for heat, a control phase, a burner, a blower and an indication of hot air; ten operations change
them, each under a guard, and nothing else does (`furnaceLaw`).  From a call with the burner off, the operations
"release the call, restore it, attempt, ignite" can be done, each once, in two of their 24 orders, with different ends
(`run_perm_iff`, `ops_of_perm`).  So the log of an instant without its order leaves open how long the burner then
fires (`unordered_log_leaves_firing`), and the ordered log settles it, reduced to the three operations that reach the
burner (`firing_of_log`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Examples.FurnaceOrders

open Dynamics (Runs.Run)

/-- The control phases. -/
inductive Phase | idle | trial | run | lockout
  deriving DecidableEq

instance : Fintype Phase := ⟨{.idle, .trial, .run, .lockout}, fun x => by cases x <;> decide⟩

/-- The operations; `reach` and `fall` change the indication of hot air. -/
inductive Op | callOn | callOff | attempt | ignite | failAttempt | shutdown | blowerOn | blowerOff | reach | fall
  deriving DecidableEq

instance : Fintype Op where
  elems := {.callOn, .callOff, .attempt, .ignite, .failAttempt, .shutdown, .blowerOn, .blowerOff, .reach, .fall}
  complete x := by cases x <;> decide

/-- A state of the furnace. -/
structure Furnace where
  call : Bool
  phase : Phase
  burner : Bool
  blower : Bool
  hot : Bool
  deriving DecidableEq, Fintype

/-- The burner fires exactly in the phase `run`, and the control is out of `idle` only under a call. -/
def Formed (x : Furnace) : Prop := (x.burner = true ↔ x.phase = .run) ∧ (x.phase ≠ .idle → x.call = true)

instance : DecidablePred Formed := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The guard of an operation. -/
def Pre : Op → Furnace → Prop
  | .callOn, x => x.call = false
  | .callOff, x => x.call = true
  | .attempt, x => x.call = true ∧ x.phase = .idle
  | .ignite, x => x.phase = .trial
  | .failAttempt, x => x.phase = .trial
  | .shutdown, x => x.phase = .run
  | .blowerOn, x => x.blower = false
  | .blowerOff, x => x.blower = true
  | .reach, x => x.burner = true ∧ x.hot = false
  | .fall, x => x.burner = false ∧ x.hot = true

instance (o : Op) (x : Furnace) : Decidable (Pre o x) := by cases o <;> unfold Pre <;> infer_instance

/-- The effect of an operation. -/
def post : Op → Furnace → Furnace
  | .callOn, x => { x with call := true }
  | .callOff, x => { x with call := false, phase := .idle, burner := false }
  | .attempt, x => { x with phase := .trial }
  | .ignite, x => { x with phase := .run, burner := true }
  | .failAttempt, x => { x with phase := .lockout }
  | .shutdown, x => { x with phase := .lockout, burner := false }
  | .blowerOn, x => { x with blower := true }
  | .blowerOff, x => { x with blower := false }
  | .reach, x => { x with hot := true }
  | .fall, x => { x with hot := false }

/-- The operation `o`, done at a formed state that meets its guard, takes `x` to `y`. -/
def Ev (o : Op) (x y : Furnace) : Prop := Formed x ∧ Pre o x ∧ y = post o x

instance (o : Op) (x y : Furnace) : Decidable (Ev o x y) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem post_formed : ∀ o x, Formed x → Pre o x → Formed (post o x) := by decide +kernel

theorem ignite_of_burner_on {o : Op} {x y : Furnace} (h : Ev o x y) :
    x.burner = false → y.burner = true → o = .ignite := by
  obtain ⟨-, -, rfl⟩ := h
  revert o x
  decide +kernel

theorem reach_of_hot {o : Op} {x y : Furnace} (h : Ev o x y) :
    x.hot = false → y.hot = true → o = .reach ∧ x.burner = true := by
  obtain ⟨h, hp, rfl⟩ := h
  revert o x
  decide +kernel

theorem callOff_of_leaves_lockout {o : Op} {x y : Furnace} (h : Ev o x y) :
    x.phase = .lockout → y.phase ≠ .lockout → o = .callOff := by
  obtain ⟨h, hp, rfl⟩ := h
  revert o x
  decide +kernel

theorem attempt_leaves_outcome {x y : Furnace} (h : Ev .attempt x y) :
    Ev .ignite y (post .ignite y) ∧ Ev .failAttempt y (post .failAttempt y) := by
  obtain ⟨h, hp, rfl⟩ := h
  revert x
  decide +kernel

theorem ev_blower_free {o : Op} (h1 : o ≠ .blowerOn) (h2 : o ≠ .blowerOff) (b : Bool) (x y : Furnace)
    (h : Ev o x y) : Ev o { x with blower := b } { y with blower := b } := by
  obtain ⟨h, hp, rfl⟩ := h
  revert o x b
  decide +kernel

/-- States are formed throughout and change at operations alone. -/
noncomputable def furnaceLaw : SegmentLaw ℝ Furnace := .ofFormed Formed (.const id) fun _ _ _ _ _ _ => rfl

theorem furnaceLaw_constant : SegmentsConstant furnaceLaw := fun hp => hp.2

/-! ## The orders of four operations -/

/-- The state that a list of operations leads to, if each can be done in turn. -/
def run : List Op → Furnace → Option Furnace
  | [], x => some x
  | o :: l, x => if Formed x ∧ Pre o x then run l (post o x) else none

theorem run_eq_some_iff {l : List Op} {x y : Furnace} : run l x = some y ↔ Runs.Run ⟨Ev⟩ x l y := by
  induction l generalizing x with
  | nil => rw [Runs.Run.nil_iff, run, Option.some_inj]
  | cons o l ih =>
    rw [Runs.Run.cons_iff, run]
    split_ifs with h
    · exact ih.trans ⟨fun hr => ⟨_, ⟨h.1, h.2, rfl⟩, hr⟩, fun ⟨_, ⟨_, _, e⟩, hr⟩ => e ▸ hr⟩
    · exact iff_of_false (by simp) fun ⟨_, ⟨h1, h2, _⟩, _⟩ => h ⟨h1, h2⟩

/-- A call, the control idle, the burner off, the blower on and the air cool. -/
def waiting : Furnace := ⟨true, .idle, false, true, false⟩

/-- The same with the burner firing. -/
def firing : Furnace := ⟨true, .run, true, true, false⟩

/-- The call is released and restored, then the burner lit. -/
def releaseFirst : List Op := [.callOff, .callOn, .attempt, .ignite]

/-- The burner is lit, then the call released and restored. -/
def fireFirst : List Op := [.attempt, .ignite, .callOff, .callOn]

theorem run_perm_iff {l : List Op} (hl : l.Perm releaseFirst) {y : Furnace} :
    Runs.Run ⟨Ev⟩ waiting l y ↔ (l = releaseFirst ∧ y = firing) ∨ (l = fireFirst ∧ y = waiting) := by
  have all : ∀ l ∈ releaseFirst.permutations',
      run l waiting = if l = releaseFirst then some firing else if l = fireFirst then some waiting else none := by
    decide +kernel
  rw [← run_eq_some_iff, all l (List.mem_permutations'.2 hl)]
  split_ifs with h h'
  · subst h
    simp [show releaseFirst ≠ fireFirst by decide, eq_comm]
  · subst h'
    simp [show fireFirst ≠ releaseFirst by decide, eq_comm]
  · simp [h, h']

theorem ops_of_perm {a c t : ℝ} {y : Furnace} (h : Hist furnaceLaw Ev a c waiting y)
    (hp : h.ops.Perm (releaseFirst.map (t, ·))) :
    (h.ops = releaseFirst.map (t, ·) ∧ y = firing) ∨ (h.ops = fireFirst.map (t, ·) ∧ y = waiting) := by
  have e : h.ops = (h.ops.map Prod.snd).map (t, ·) := by
    rw [List.map_map]
    refine (List.map_id _).symm.trans (List.map_congr_left fun e he => ?_)
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 (hp.subset he)
    rfl
  have hl : (h.ops.map Prod.snd).Perm releaseFirst := by simpa [Function.comp_def] using hp.map Prod.snd
  rw [e]
  exact ((run_perm_iff hl).1 (run_ops furnaceLaw_constant h)).imp (fun h => ⟨by rw [h.1], h.2⟩)
    fun h => ⟨by rw [h.1], h.2⟩

/-! ## The time for which the burner fires -/

/-- What an operation makes of the burner. -/
def burnerStep : Op → Bool → Bool
  | .ignite, _ => true
  | .shutdown, _ | .callOff, _ => false
  | _, b => b

/-- The operations that reach the burner. -/
def reachesBurner : Op → Bool
  | .ignite | .shutdown | .callOff => true
  | _ => false

theorem firing_of_log {a c : ℝ} {x y : Furnace} (h : Hist furnaceLaw Ev a c x y) :
    h.TimeIn (·.burner = true) a c
      (logScan burnerStep (· = true) x.burner a c (h.ops.filter fun e => reachesBurner e.2)) := by
  rw [logScan_filter _ _ _ (by decide)]
  refine timeIn_logScan (q := Furnace.burner) (fun o u w hE => ?_) (· = true) h
    (keptOnSegments_of_constant furnaceLaw_constant _ h)
  rw [hE.2.2]
  cases o <;> rfl

theorem unordered_log_leaves_firing : ∃ (h : Hist furnaceLaw Ev 0 15 waiting firing)
    (h' : Hist furnaceLaw Ev 0 15 waiting waiting), h.ops.Perm h'.ops ∧ h.TimeIn (·.burner = true) 0 15 11 ∧
      h'.TimeIn (·.burner = true) 0 15 0 := by
  have hold {a b c : ℝ} {x y : Furnace} (hx : Formed x) (hab : a ≤ b) (r : Hist furnaceLaw Ev b c x y) :
      ∃ h : Hist furnaceLaw Ev a c x y, h.ops = r.ops :=
    ⟨.seg (fun _ => x) hab ⟨fun _ _ _ => hx, fun _ _ _ => rfl⟩ rfl r, rfl⟩
  obtain ⟨r, hr⟩ := hold (b := 15) (x := firing) (a := 4) (by decide) (by norm_num) (.done 15 _ (by decide : Formed _))
  obtain ⟨r', hr'⟩ := hold (b := 15) (x := waiting) (a := 4) (by decide) (by norm_num)
    (.done 15 _ (by decide : Formed _))
  have ev {o : Op} {x : Furnace} (h : Formed x ∧ Pre o x) : Ev o x (post o x) := ⟨h.1, h.2, rfl⟩
  let k : Hist furnaceLaw Ev 4 15 waiting firing :=
    .evt .callOff (ev (by decide)) <| .evt .callOn (ev (by decide)) <| .evt .attempt (ev (by decide)) <|
      .evt .ignite (ev (by decide)) r
  let k' : Hist furnaceLaw Ev 4 15 waiting waiting :=
    .evt .attempt (ev (by decide)) <| .evt .ignite (ev (by decide)) <| .evt .callOff (ev (by decide)) <|
      .evt .callOn (ev (by decide)) r'
  obtain ⟨h, e⟩ := hold (a := 0) (by decide) (by norm_num) k
  obtain ⟨h', e'⟩ := hold (a := 0) (by decide) (by norm_num) k'
  replace e : h.ops = releaseFirst.map (4, ·) := e.trans (by simp [k, Hist.ops, releaseFirst]; exact hr)
  replace e' : h'.ops = fireFirst.map (4, ·) := e'.trans (by simp [k', Hist.ops, fireFirst]; exact hr')
  refine ⟨h, h', ?_, (firing_of_log h).of_eq ?_, (firing_of_log h').of_eq ?_⟩
  · rw [e, e']
    exact (by decide : releaseFirst.Perm fireFirst).map _
  · rw [e]
    norm_num [releaseFirst, reachesBurner, logScan, burnerStep, waiting]
  · rw [e']
    norm_num [fireFirst, reachesBurner, logScan, burnerStep, waiting]

end Cascade.Histories.Time.Examples.FurnaceOrders
