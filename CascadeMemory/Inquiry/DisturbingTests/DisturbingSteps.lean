import Mathlib
import CascadeMemory.Inquiry.DisturbingTests.ExperimentPlans
import CascadeMemory.Inquiry.DisturbingTests.ClearingReads

open Cascade.Inquiry.DisturbingTests (flow VExp vObs)
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (Model after preset)

/-!
# Disturbing steps: three targets of a disturbed subject

Deterministic tests `e : E` have a reading `r e : X → Y` and an effect `T e : X → X`. A knowledge state is a set
`H ⊆ F × X` of compatible (original, current) pairs. If the originals are states, it starts from the diagonal.
Performing `e` and observing `y` gives
`GroundStep.step (r e) (T e) y H = {(x₀, T e x) | (x₀, x) ∈ H, r e x = y}`.

1. Three targets of one observable `g` (`before`, `now`, `undisturbed U n`), with undisturbed
   dynamics `U`. The target `undisturbed` is determined by `H` iff `g ∘ U^[n]`
   is constant on the original projection of `H` (`undisturbed_determined_iff`). After a run from the diagonal,
   settling the original settles the current state (`now_of_original_after_run`), and not conversely
   (`Examples.Panel`).
2. The valve model of `ExperimentPlans` made sequential: forcing sets the positions and keeps the
   organization; the passive reading has no effect. Passive, then force (open, shut), leaves the original cells
   (organization, passive flow), which are those of the joint record; force (open, shut), then passive, leaves
   cells of the organization only. Any plan that starts with a force leaves the positions unresolved.
3. A destructive test reads `θ` and resets it to `0`: its record settles the original, and without the record no later
   test does (`Damage`).
-/

namespace Cascade.Inquiry.DisturbingTests.DisturbingSteps

section Frame

variable {F E X Y Z : Type*} (r : E → X → Y) (T : E → X → X)

/-- Perform a sequence of tests with their observed readings. -/
def run : List (E × Y) → Set (F × X) → Set (F × X)
  | [], H => H
  | (e, y) :: es, H => run es (GroundStep.step (r e) (T e) y H)

/-- The initial knowledge state: original = current. -/
def diag : Set (X × X) := {p | p.2 = p.1}

/-- The readings a plan produces on a unit in state `x`. -/
abbrev reads (es : List E) (x : X) : List Y := (Model.mk r T).run (preset es) x

theorem reads_length (plan : List E) (x : X) : (reads r T plan x).length = plan.length := by
  induction plan generalizing x with
  | nil => rfl
  | cons e es ih => simp [reads, Model.run, preset, ih]

theorem mem_run_iff (es : List (E × Y)) (H : Set (F × X)) (p : F × X) :
    p ∈ run r T es H ↔ ∃ q ∈ H, q.1 = p.1 ∧ reads r T (es.map Prod.fst) q.2 = es.map Prod.snd ∧
      p.2 = after T (es.map Prod.fst) q.2 := by
  induction es generalizing H p with
  | nil =>
    simp only [run, List.map_nil, reads, Model.run, preset, after, true_and]
    constructor
    · intro h; exact ⟨p, h, rfl, rfl⟩
    · rintro ⟨q, hq, h1, h2⟩
      have : p = q := Prod.ext h1.symm h2
      exact this ▸ hq
  | cons ey es ih =>
    obtain ⟨e, y⟩ := ey
    simp only [run, ih, List.map_cons, reads, Model.run, preset, after, List.cons.injEq]
    constructor
    · rintro ⟨q, ⟨q', hq', hy, rfl⟩, h1, h2, h3⟩
      exact ⟨q', hq', h1, ⟨hy, h2⟩, h3⟩
    · rintro ⟨q', hq', h1, ⟨hy, h2⟩, h3⟩
      exact ⟨(q'.1, T e q'.2), ⟨q', hq', hy, rfl⟩, h1, h2, h3⟩

theorem mem_run_diag_iff (es : List (E × Y)) (x₀ x : X) :
    (x₀, x) ∈ run r T es diag ↔
      reads r T (es.map Prod.fst) x₀ = es.map Prod.snd ∧ x = after T (es.map Prod.fst) x₀ := by
  rw [mem_run_iff]
  constructor
  · rintro ⟨q, hq, h1, h2, h3⟩
    simp only [diag, Set.mem_ofPred_eq] at hq
    simp only at h1 h3
    rw [hq, h1] at h2 h3
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨(x₀, x₀), rfl, rfl, h2, h3⟩

theorem current_eq_eff {es : List (E × Y)} {x₀ x : X} (h : (x₀, x) ∈ run r T es diag) :
    x = after T (es.map Prod.fst) x₀ := ((mem_run_diag_iff r T es x₀ x).1 h).2

theorem fst_image_run_diag (es : List (E × Y)) :
    Prod.fst '' run r T es diag = {x₀ | reads r T (es.map Prod.fst) x₀ = es.map Prod.snd} := by
  ext x₀
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, x⟩, h, rfl⟩; exact ((mem_run_diag_iff r T es a x).1 h).1
  · intro h; exact ⟨(x₀, after T (es.map Prod.fst) x₀), (mem_run_diag_iff r T es _ _).2 ⟨h, rfl⟩, rfl⟩

/-- The cell of original `x₀` under a fixed plan: the originals left compatible after running the
plan on `x₀` and observing its own readings. -/
def cell (plan : List E) (x₀ : X) : Set X :=
  Prod.fst '' run r T (plan.zip (reads r T plan x₀)) diag

theorem cell_eq (plan : List E) (x₀ : X) :
    cell r T plan x₀ = {x' | reads r T plan x' = reads r T plan x₀} := by
  unfold cell
  rw [fst_image_run_diag]
  have hl := reads_length r T plan x₀
  rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)]

/-! ### Settledness and the three targets -/

/-- `H` determines the target `f` of (original, current) pairs. For the relation left by `run` this concerns one fixed
sequence of tests with the readings obtained; choosing later tests by earlier readings is
`AdaptivePlans.Model.adaptive`. -/
def Determined (H : Set (F × X)) (f : F × X → Z) : Prop := ∀ p ∈ H, ∀ q ∈ H, f p = f q

/-- The value before any intervention: `g` of the original. -/
def before (g : F → Z) : F × X → Z := fun p => g p.1
/-- The value now: `g` of the current state. -/
def now (g : X → Z) : F × X → Z := fun p => g p.2

variable (g : F → Z)

/-- The value now had no intervention occurred: `g (U^[n] x₀)`. The law `U` is given, and the effects of the
tests do not include it. -/
def undisturbed (U : F → F) (n : ℕ) : F × X → Z := fun p => g (U^[n] p.1)

theorem undisturbed_determined_iff (U : F → F) (n : ℕ) (H : Set (F × X)) :
    Determined H (undisturbed g U n) ↔
      ∀ a ∈ Prod.fst '' H, ∀ b ∈ Prod.fst '' H, g (U^[n] a) = g (U^[n] b) := by
  constructor
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact h p hp q hq
  · intro h p hp q hq; exact h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩

theorem now_of_original_after_run (g : X → Z) (es : List (E × Y))
    (h : Determined (run r T es diag) (before id)) : Determined (run r T es diag) (now g) := by
  rintro ⟨a, x⟩ hp ⟨b, x'⟩ hq
  have e1 := current_eq_eff r T hp
  have e2 := current_eq_eff r T hq
  have hab : a = b := h _ hp _ hq
  simp only [now]; rw [e1, e2, hab]

theorem twins_persist (plan : List E) {H : Set (F × X)} {x x' : F} {z : X} (hx : (x, z) ∈ H)
    (hx' : (x', z) ∈ H) :
    (x, after T plan z) ∈ run r T (plan.zip (reads r T plan z)) H ∧
      (x', after T plan z) ∈ run r T (plan.zip (reads r T plan z)) H := by
  have hl := reads_length r T plan z
  constructor <;> rw [mem_run_iff, List.map_fst_zip (by omega), List.map_snd_zip (by omega)]
  · exact ⟨(x, z), hx, rfl, rfl, rfl⟩
  · exact ⟨(x', z), hx', rfl, rfl, rfl⟩

end Frame

/-! ## 1. Witnesses: a panel

State `(t, d)`: temperature and draft. Left closed, nothing changes (`U = id`). Opening the panel
lets the draft set the temperature (`t := d`). `feel` opens and reads the draft; `thermo` reads
the temperature, then opens. Target observable: the temperature `Prod.fst`.

After `feel` the current state is determined and the undisturbed temperature open; after `thermo` the undisturbed
temperature is determined and the current one open. The current projection does not decide whether the undisturbed
temperature is determined (`same_current_different_counterfactual`).

Under the law `equil (t, d) = (d, d)` (a closed panel equilibrates with its draft) the undisturbed temperature at
`n ≥ 1` is open at the start (`equil_open_from_diag`) and settled after `feel`, while the earlier temperature stays open
(`feel_equil`). -/

namespace Examples.Panel

abbrev PX := Bool × Bool

inductive PTest | feel | thermo
  deriving DecidableEq

def pr : PTest → PX → Bool
  | .feel, (_, d) => d
  | .thermo, (t, _) => t

def pT : PTest → PX → PX
  | _, (_, d) => (d, d)

theorem feel_state (y : Bool) (x₀ x : PX) :
    (x₀, x) ∈ run pr pT [(.feel, y)] diag ↔ x₀.2 = y ∧ x = (y, y) := by
  rw [mem_run_diag_iff]
  obtain ⟨t, d⟩ := x₀
  simp only [List.map_cons, List.map_nil, reads, Model.run, preset, pr, pT, after, List.cons.injEq, and_true]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem feel_now_determined (y : Bool) :
    Determined (run pr pT [(.feel, y)] diag) (now id) := by
  rintro ⟨a, x⟩ h ⟨b, x'⟩ h'
  rw [feel_state] at h h'
  simp [now, h.2, h'.2]

theorem feel_undisturbed_open (y : Bool) (n : ℕ) :
    ¬ Determined (run pr pT [(.feel, y)] diag) (undisturbed Prod.fst id n) := by
  intro h
  have := h ((true, y), (y, y)) ((feel_state y _ _).2 ⟨rfl, rfl⟩)
    ((false, y), (y, y)) ((feel_state y _ _).2 ⟨rfl, rfl⟩)
  simp [undisturbed] at this

theorem thermo_state (y : Bool) (x₀ x : PX) :
    (x₀, x) ∈ run pr pT [(.thermo, y)] diag ↔ x₀.1 = y ∧ x = (x₀.2, x₀.2) := by
  rw [mem_run_diag_iff]
  obtain ⟨t, d⟩ := x₀
  simp [reads, Model.run, preset, pr, pT, after]

theorem thermo_now_open (y : Bool) :
    ¬ Determined (run pr pT [(.thermo, y)] diag) (now Prod.fst) := by
  intro h
  have := h ((y, true), (true, true)) ((thermo_state y _ _).2 ⟨rfl, rfl⟩)
    ((y, false), (false, false)) ((thermo_state y _ _).2 ⟨rfl, rfl⟩)
  simp [now] at this

theorem thermo_undisturbed_determined (y : Bool) (n : ℕ) :
    Determined (run pr pT [(.thermo, y)] diag) (undisturbed Prod.fst id n) := by
  rintro ⟨a, x⟩ h ⟨b, x'⟩ h'
  rw [thermo_state] at h h'
  simp [undisturbed, h.1, h'.1]

theorem same_current_different_counterfactual :
    Prod.snd '' run pr pT [(.feel, true)] diag =
        Prod.snd '' run pr pT [(.thermo, true), (.feel, true)] diag ∧
      ¬ Determined (run pr pT [(.feel, true)] diag) (undisturbed Prod.fst id 0) ∧
      Determined (run pr pT [(.thermo, true), (.feel, true)] diag) (undisturbed Prod.fst id 0) := by
  refine ⟨?_, feel_undisturbed_open true 0, ?_⟩
  · ext x
    simp only [Set.mem_image, Prod.exists, exists_eq_right, mem_run_diag_iff]
    obtain ⟨t, d⟩ := x
    revert t d; decide
  · rintro ⟨⟨a1, a2⟩, x⟩ h ⟨⟨b1, b2⟩, x'⟩ h'
    rw [mem_run_diag_iff] at h h'
    simp only [undisturbed, Function.iterate_zero, id_eq]
    simp [reads, Model.run, preset, pr, pT] at h h'
    rw [h.1.1, h'.1.1]

/-- Equilibration with the draft. -/
def equil : PX → PX
  | (_, d) => (d, d)

theorem equil_iterate (n : ℕ) (x : PX) : equil^[n + 1] x = (x.2, x.2) := by
  induction n with
  | zero => obtain ⟨t, d⟩ := x; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; rfl

theorem equil_open_from_diag (n : ℕ) :
    ¬ Determined (diag : Set (PX × PX)) (undisturbed Prod.fst equil (n + 1)) := by
  intro h
  have := h ((true, true), (true, true)) rfl ((true, false), (true, false)) rfl
  simp [undisturbed, equil_iterate] at this

theorem feel_equil :
    ¬ Determined (run pr pT [(.feel, true)] diag) (before Prod.fst) ∧
      ∀ n, Determined (run pr pT [(.feel, true)] diag) (undisturbed Prod.fst equil (n + 1)) := by
  refine ⟨fun h => ?_, fun n => ?_⟩
  · have := h ((true, true), (true, true)) ((feel_state _ _ _).2 ⟨rfl, rfl⟩)
      ((false, true), (true, true)) ((feel_state _ _ _).2 ⟨rfl, rfl⟩)
    simp [before] at this
  · rintro ⟨a, x⟩ ha ⟨b, x'⟩ hb
    rw [feel_state] at ha hb
    simp [undisturbed, equil_iterate, ha.1, hb.1]

end Examples.Panel

/-! ## 2. The valve model made sequential

Carrier `Bool × (Bool × Bool)`: organization (`true` = series) and two valve positions, with the experiments `VExp`
(passive reading, or forcing both valves), their readings `vObs` and the `flow` of `ExperimentPlans`. Forcing `(a, b)`
sets the positions to `(a, b)` and keeps the organization; passive has no effect. -/

namespace Examples.Valves

abbrev VX := Bool × (Bool × Bool)

def vEff : VExp → VX → VX
  | .passive, x => x
  | .force a b, (org, _) => (org, (a, b))

/-- Passive flow at the original positions. -/
def pflow (x : VX) : Bool := flow x.1 x.2.1 x.2.2

/-- The cell of the joint record: every reading, each taken on the original unit. -/
def jointCell (x₀ : VX) : Set VX := {x' | ∀ e, vObs e x' = vObs e x₀}

theorem jointCell_eq (x₀ : VX) : jointCell x₀ = {x' | x'.1 = x₀.1 ∧ pflow x' = pflow x₀} := by
  ext ⟨o, a, b⟩
  obtain ⟨o₀, a₀, b₀⟩ := x₀
  simp only [jointCell, Set.mem_ofPred_eq, pflow]
  constructor
  · intro h
    have h1 := h .passive
    have h2 := h (.force true false)
    clear h
    revert h1 h2; simp only [vObs]; revert o a b o₀ a₀ b₀; decide
  · rintro ⟨rfl, h⟩ e
    cases e with
    | passive => exact h
    | force c d => rfl

theorem passive_then_force_cell (x₀ : VX) :
    cell vObs vEff [.passive, .force true false] x₀ = {x' | x'.1 = x₀.1 ∧ pflow x' = pflow x₀} := by
  rw [cell_eq]
  ext ⟨o, a, b⟩
  obtain ⟨o₀, a₀, b₀⟩ := x₀
  simp only [Set.mem_ofPred_eq, pflow]
  revert o a b o₀ a₀ b₀; decide

theorem passive_then_force_eq_joint (x₀ : VX) :
    cell vObs vEff [.passive, .force true false] x₀ = jointCell x₀ := by
  rw [passive_then_force_cell, jointCell_eq]

theorem force_then_passive_cell (x₀ : VX) :
    cell vObs vEff [.force true false, .passive] x₀ = {x' | x'.1 = x₀.1} := by
  rw [cell_eq]
  ext ⟨o, a, b⟩
  obtain ⟨o₀, a₀, b₀⟩ := x₀
  simp only [Set.mem_ofPred_eq]
  revert o a b o₀ a₀ b₀; decide

theorem order_matters (x₀ : VX) :
    cell vObs vEff [.passive, .force true false] x₀ ⊂ cell vObs vEff [.force true false, .passive] x₀ := by
  rw [passive_then_force_cell, force_then_passive_cell]
  -- an original with the same organization and the other passive flow
  have key : ∀ x₀ : VX, ∃ x' : VX, x'.1 = x₀.1 ∧ pflow x' ≠ pflow x₀ := by decide
  refine ⟨fun x h => h.1, fun h => ?_⟩
  obtain ⟨x', h1, h2⟩ := key x₀
  exact h2 (h h1).2

theorem force_first_positions_open (a b : Bool) (rest : List VExp) (x₀ : VX) (st : Bool × Bool) :
    (x₀.1, st) ∈ cell vObs vEff (.force a b :: rest) x₀ := by
  rw [cell_eq]
  obtain ⟨o, p⟩ := x₀
  simp [reads, Model.run, preset, vObs, vEff]

end Examples.Valves

/-! ## 3. A destructive test

`θ : Bool` (`false` = 0). `gentle` reads nothing (constant reading) and has no effect; `strong`
reads `θ` and resets it to `0`. Undisturbed dynamics `U = id`. -/

namespace Damage

inductive DTest | gentle | strong
  deriving DecidableEq

def dr : DTest → Bool → Bool
  | .gentle, _ => false
  | .strong, θ => θ

def dT : DTest → Bool → Bool
  | .gentle, θ => θ
  | .strong, _ => false

theorem strong_state (y θ₀ θ : Bool) :
    (θ₀, θ) ∈ run dr dT [(.strong, y)] diag ↔ θ₀ = y ∧ θ = «false» := by
  rw [mem_run_diag_iff]; simp [reads, Model.run, preset, dr, dT, after]

theorem strong_settles_original (y : Bool) :
    Determined (run dr dT [(.strong, y)] diag) (before id) := by
  rintro ⟨a, x⟩ h ⟨b, x'⟩ h'
  rw [strong_state] at h h'
  simp [before, h.1, h'.1]

theorem strong_current_ne_original : (true, false) ∈ run dr dT [(.strong, true)] diag ∧
    ∀ p ∈ run dr dT [(.strong, true)] diag, p.2 ≠ p.1 := by
  refine ⟨(strong_state _ _ _).2 ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨a, x⟩ h
  rw [strong_state] at h
  simp [h.1, h.2]

/-- The subject after `strong` with the record discarded. -/
def withoutRecord : Set (Bool × Bool) := {p | ∃ y, p ∈ run dr dT [(.strong, y)] diag}

theorem no_continuation_recovers (plan : List DTest) :
    ¬ Determined (run dr dT (plan.zip (reads dr dT plan false)) withoutRecord) (before id) := by
  have h1 : (true, false) ∈ withoutRecord := ⟨true, (strong_state _ _ _).2 ⟨rfl, rfl⟩⟩
  have h0 : (false, false) ∈ withoutRecord := ⟨false, (strong_state _ _ _).2 ⟨rfl, rfl⟩⟩
  obtain ⟨k1, k0⟩ := twins_persist dr dT plan h1 h0
  intro h
  have := h _ k1 _ k0
  simp [before] at this

theorem gentle_open : ¬ Determined (run dr dT [(.gentle, false)] diag) (before id) := by
  intro h
  have := h (true, true) (by rw [mem_run_diag_iff]; simp [reads, Model.run, preset, dr, dT, after])
    (false, false) (by rw [mem_run_diag_iff]; simp [reads, Model.run, preset, dr, dT, after])
  simp [before] at this

end Damage

end Cascade.Inquiry.DisturbingTests.DisturbingSteps
