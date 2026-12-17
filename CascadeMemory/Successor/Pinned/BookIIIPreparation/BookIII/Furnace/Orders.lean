import Pinned.BookIIIPreparation.BookIII.History.Log
import Pinned.BookIIIPreparation.BookIII.Source.Furnace
import Mathlib.Data.List.Permutation

/-!
# BookIII.Furnace.Orders — the four operations at one clock reading: which orders are lawful

The furnace of the Dynamics sources (`BookIII.Source.Furnace`: guards `Pre`, effects `post`, typed step `Ev`,
all verbatim).  From `s0` (call on, idle, burner off) the four operations `callOff`, `callOn`, `attempt`,
`ignite` can be done, each once, in exactly two of their 24 orders.

* `run`: the executable reading of a list of operations; `run_eq_some_iff`: it decides `StepChain Ev`.
* `lawful_orders`: a permutation of the four operations is a chain of typed steps from `s0` exactly when it is
  release-then-fire (ending with the burner on, at `sR`) or fire-then-release (ending at `s0`, burner off).
  The check is exhaustive over the 24 orders and is done by the kernel against the source's own guards and
  effects (`exactly_two_of_24`).
* `ops_of_bucket`: hence a HISTORY of the furnace from `s0`, over any span, whose log is these four entries
  at one stamp in some order has one of the two ordered logs — and its stop present is determined by which.
-/

set_option autoImplicit false

namespace Cascade.History.Furnace

open ASIMath ASIMath.Inquiry ASIInterp.Dynamics.Furnace

/-- The guards are decidable. -/
instance decPre : (o : Op) → (x : Pres) → Decidable (Pre o x)
  | Op.callOn, x => inferInstanceAs (Decidable (x.call = false))
  | Op.callOff, x => inferInstanceAs (Decidable (x.call = true))
  | Op.attempt, x => inferInstanceAs (Decidable (x.call = true ∧ x.ctrl = Ctrl.idle))
  | Op.ignite, x => inferInstanceAs (Decidable (x.ctrl = Ctrl.trial))
  | Op.failAttempt, x => inferInstanceAs (Decidable (x.ctrl = Ctrl.trial))
  | Op.shutdown, x => inferInstanceAs (Decidable (x.ctrl = Ctrl.run))
  | Op.blowerOn, x => inferInstanceAs (Decidable (x.blower = false))
  | Op.blowerOff, x => inferInstanceAs (Decidable (x.blower = true))
  | Op.reach, x => inferInstanceAs (Decidable (x.burner = true ∧ x.hot = false))
  | Op.fall, x => inferInstanceAs (Decidable (x.burner = false ∧ x.hot = true))

/-- **Run a list of operations** from a present: each must find its present formed and its guard met. -/
def run : List Op → Pres → Option Pres
  | [], x => some x
  | o :: l, x => if Formed x ∧ Pre o x then run l (post o x) else none

/-- `run` decides chains of typed steps of the source's `Ev`. -/
theorem run_eq_some_iff : ∀ (l : List Op) (x y : Pres), run l x = some y ↔ StepChain Ev l x y
  | [], x, y => ⟨fun h => Option.some.inj h, fun h => congrArg some h⟩
  | o :: l, x, y => by
    show (if Formed x ∧ Pre o x then run l (post o x) else none) = some y ↔ ∃ z, Ev o x z ∧ StepChain Ev l z y
    by_cases hc : Formed x ∧ Pre o x
    · rw [if_pos hc, run_eq_some_iff l]
      exact ⟨fun h => ⟨_, ⟨hc.1, hc.2, rfl⟩, h⟩, fun ⟨z, ⟨_, _, e⟩, h⟩ => e ▸ h⟩
    · rw [if_neg hc]
      exact ⟨fun h => (by cases h), fun ⟨z, ⟨h1, h2, _⟩, _⟩ => absurd ⟨h1, h2⟩ hc⟩

/-- The four operations recorded at the stamp. -/
def bucketOps : List Op := [Op.callOff, Op.callOn, Op.attempt, Op.ignite]

/-- Release and restore the call, then attempt and ignite. -/
def releaseThenFire : List Op := [Op.callOff, Op.callOn, Op.attempt, Op.ignite]

/-- Attempt and ignite, then release and restore the call. -/
def fireThenRelease : List Op := [Op.attempt, Op.ignite, Op.callOff, Op.callOn]

/-- The exhaustive check over the 24 orders, by kernel evaluation of the source's guards and effects. -/
theorem lawful_orders_check :
    ∀ l ∈ bucketOps.permutations', (run l s0).isSome = true ↔ (l = releaseThenFire ∨ l = fireThenRelease) := by
  decide

/-- **Exactly two of the 24 orders are lawful.** -/
theorem exactly_two_of_24 :
    bucketOps.permutations'.length = 24 ∧
      (bucketOps.permutations'.filter fun l => (run l s0).isSome) = [releaseThenFire, fireThenRelease] := by
  decide

theorem run_releaseThenFire : run releaseThenFire s0 = some sR := by decide
theorem run_fireThenRelease : run fireThenRelease s0 = some s0 := by decide

/-- **Which orders of the four operations are chains of typed steps from `s0`, and where each ends.** -/
theorem lawful_orders {l : List Op} (hl : l.Perm bucketOps) {y : Pres} :
    StepChain Ev l s0 y ↔ (l = releaseThenFire ∧ y = sR) ∨ (l = fireThenRelease ∧ y = s0) := by
  constructor
  · intro hc
    have hr : run l s0 = some y := (run_eq_some_iff l s0 y).2 hc
    have hs : (run l s0).isSome = true := by rw [hr]; rfl
    rcases (lawful_orders_check l (List.mem_permutations'.2 hl)).1 hs with e | e
    · subst e
      rw [run_releaseThenFire] at hr
      exact Or.inl ⟨rfl, (Option.some.inj hr).symm⟩
    · subst e
      rw [run_fireThenRelease] at hr
      exact Or.inr ⟨rfl, (Option.some.inj hr).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (run_eq_some_iff _ _ _).1 run_releaseThenFire
    · exact (run_eq_some_iff _ _ _).1 run_fireThenRelease

/-- The furnace's segments do not move the present (law S of the source). -/
theorem fur_segmentsConstant : SegmentsConstant fur := fun hp _ h1 h2 => seg_const hp h1 h2

/-- The four operations, all stamped `t`. -/
def bucketAt (t : ℝ) : List (ℝ × Op) := bucketOps.map fun o => (t, o)

theorem eq_map_of_stamps {t : ℝ} : ∀ {l : List (ℝ × Op)}, (∀ e ∈ l, e.1 = t) →
    l = (l.map Prod.snd).map fun o => (t, o)
  | [], _ => rfl
  | (s, o) :: l, h => by
    have hs : s = t := h (s, o) List.mem_cons_self
    have ih := eq_map_of_stamps (l := l) fun e he => h e (List.mem_cons_of_mem _ he)
    show (s, o) :: l = (t, o) :: (l.map Prod.snd).map fun o => (t, o)
    rw [hs, ← ih]

/-- **A history whose log is the four entries at one stamp, in some order.**  Whatever its span and its stop
present, its ordered log is one of two, and the stop present goes with the order. -/
theorem ops_of_bucket {a c t : ℝ} {y : Pres} (h : Hist fur Ev a c s0 y) (hp : h.ops.Perm (bucketAt t)) :
    (h.ops = releaseThenFire.map (fun o => (t, o)) ∧ y = sR) ∨
      (h.ops = fireThenRelease.map (fun o => (t, o)) ∧ y = s0) := by
  have hst : ∀ e ∈ h.ops, e.1 = t := fun e he => by
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 (hp.subset he)
    rfl
  have hperm : (h.ops.map Prod.snd).Perm bucketOps := by
    have := hp.map Prod.snd
    simpa [bucketAt, List.map_map, Function.comp_def] using this
  have e := eq_map_of_stamps hst
  rcases (lawful_orders hperm).1 (stepChain_ops fur_segmentsConstant h) with ⟨hl, hy⟩ | ⟨hl, hy⟩
  · exact Or.inl ⟨by rw [e, hl], hy⟩
  · exact Or.inr ⟨by rw [e, hl], hy⟩

end Cascade.History.Furnace
