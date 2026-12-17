import Mathlib

/-!
# Disturbing steps: three targets of a disturbed subject (B044)

The step frame of card tcfe7q6n, restated: deterministic tests `e : E` with reading `r e : X → Y`
and effect `T e : X → X`; a knowledge state is a set `H ⊆ X × X` of compatible
(original, current) pairs, starting from the diagonal; performing `e` and observing `y` gives
`step r T e y H = {(x₀, T e x) | (x₀, x) ∈ H, r e x = y}`. This is `GroundStep.step (r e) (T e) y`
of exp:75654b7b (`Research/DestructiveSettlingCritique.lean`), with `F = X`
(`step_eq_groundStep`, by `rfl` against a verbatim local copy).

1. Three targets of one observable `g` (`before`, `now`, `undisturbed U n`), with undisturbed
   dynamics `U`. The counterfactual "undisturbed now" target is determined by `H` iff `g ∘ U^[n]`
   is constant on the original projection of `H`; it depends only on that projection, not on the
   current one. Witnesses on a panel model.
2. The valve model of wxw37zrd §4 made sequential: forcing sets the positions and keeps the
   organization; passive has no effect. Passive-then-force(open,shut) leaves original cells
   = (organization, passive flow) = the joint-record cells; force(open,shut)-then-passive leaves
   cells = organization only. Any plan that starts with a force leaves positions unresolved.
3. A destructive departure: a strong test reads `θ` and resets it to `0`.
-/

namespace DisturbingSteps

/-- Verbatim copy of `GroundStep.step` (exp:75654b7b, DestructiveSettlingCritique.lean §4). -/
def GroundStep.step {F X Y : Type*} (r : X → Y) (T : X → X) (y : Y) (H : Set (F × X)) :
    Set (F × X) :=
  {p | ∃ q ∈ H, r q.2 = y ∧ p = (q.1, T q.2)}

section Frame

variable {E X Y Z : Type*} (r : E → X → Y) (T : E → X → X)

/-- Perform test `e`, observe `y`. -/
def step (e : E) (y : Y) (H : Set (X × X)) : Set (X × X) :=
  {p | ∃ q ∈ H, r e q.2 = y ∧ p = (q.1, T e q.2)}

theorem step_eq_groundStep (e : E) (y : Y) (H : Set (X × X)) :
    step r T e y H = GroundStep.step (r e) (T e) y H := rfl

/-- Perform a sequence of tests with their observed readings. -/
def run : List (E × Y) → Set (X × X) → Set (X × X)
  | [], H => H
  | (e, y) :: es, H => run es (step r T e y H)

/-- The initial knowledge state: original = current. -/
def diag : Set (X × X) := {p | p.2 = p.1}

/-- Composite effect of a plan. -/
def eff : List E → X → X
  | [], x => x
  | e :: es, x => eff es (T e x)

/-- The readings a plan produces on a unit in state `x`. -/
def reads : List E → X → List Y
  | [], _ => []
  | e :: es, x => r e x :: reads es (T e x)

theorem reads_length (plan : List E) (x : X) : (reads r T plan x).length = plan.length := by
  induction plan generalizing x with
  | nil => rfl
  | cons e es ih => simp [reads, ih]

theorem mem_run_iff (es : List (E × Y)) (H : Set (X × X)) (p : X × X) :
    p ∈ run r T es H ↔ ∃ q ∈ H, q.1 = p.1 ∧ reads r T (es.map Prod.fst) q.2 = es.map Prod.snd ∧
      p.2 = eff T (es.map Prod.fst) q.2 := by
  induction es generalizing H p with
  | nil =>
    simp only [run, List.map_nil, reads, eff, true_and]
    constructor
    · intro h; exact ⟨p, h, rfl, rfl⟩
    · rintro ⟨q, hq, h1, h2⟩
      have : p = q := Prod.ext h1.symm h2
      exact this ▸ hq
  | cons ey es ih =>
    obtain ⟨e, y⟩ := ey
    simp only [run, ih, List.map_cons, reads, eff, List.cons.injEq]
    constructor
    · rintro ⟨q, ⟨q', hq', hy, rfl⟩, h1, h2, h3⟩
      exact ⟨q', hq', h1, ⟨hy, h2⟩, h3⟩
    · rintro ⟨q', hq', h1, ⟨hy, h2⟩, h3⟩
      exact ⟨(q'.1, T e q'.2), ⟨q', hq', hy, rfl⟩, h1, h2, h3⟩

/-- From the diagonal: `(x₀, x)` is compatible iff `x₀` gives the observed readings and `x` is
the composite effect applied to `x₀`. -/
theorem mem_run_diag_iff (es : List (E × Y)) (x₀ x : X) :
    (x₀, x) ∈ run r T es diag ↔
      reads r T (es.map Prod.fst) x₀ = es.map Prod.snd ∧ x = eff T (es.map Prod.fst) x₀ := by
  rw [mem_run_iff]
  constructor
  · rintro ⟨q, hq, h1, h2, h3⟩
    simp only [diag, Set.mem_ofPred_eq] at hq
    simp only at h1 h3
    rw [hq, h1] at h2 h3
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨(x₀, x₀), rfl, rfl, h2, h3⟩

/-- From the diagonal, the current state is a function of the original. -/
theorem current_eq_eff {es : List (E × Y)} {x₀ x : X} (h : (x₀, x) ∈ run r T es diag) :
    x = eff T (es.map Prod.fst) x₀ := ((mem_run_diag_iff r T es x₀ x).1 h).2

/-- The original projection of a state reached from the diagonal. -/
theorem fst_image_run_diag (es : List (E × Y)) :
    Prod.fst '' run r T es diag = {x₀ | reads r T (es.map Prod.fst) x₀ = es.map Prod.snd} := by
  ext x₀
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, x⟩, h, rfl⟩; exact ((mem_run_diag_iff r T es a x).1 h).1
  · intro h; exact ⟨(x₀, eff T (es.map Prod.fst) x₀), (mem_run_diag_iff r T es _ _).2 ⟨h, rfl⟩, rfl⟩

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

/-- `H` determines the target `f` of (original, current) pairs. -/
def Determined (H : Set (X × X)) (f : X × X → Z) : Prop := ∀ p ∈ H, ∀ q ∈ H, f p = f q

variable (g : X → Z)

/-- The value before any intervention: `g` of the original. -/
def before : X × X → Z := fun p => g p.1
/-- The value now: `g` of the current state. -/
def now : X × X → Z := fun p => g p.2
/-- The value now had no intervention occurred: `g (U^[n] x₀)`. -/
def undisturbed (U : X → X) (n : ℕ) : X × X → Z := fun p => g (U^[n] p.1)

/-- **Counterfactual characterization.** For any knowledge state, the undisturbed-now target is
determined iff `g ∘ U^[n]` is constant on the original projection. -/
theorem undisturbed_determined_iff (U : X → X) (n : ℕ) (H : Set (X × X)) :
    Determined H (undisturbed g U n) ↔
      ∀ a ∈ Prod.fst '' H, ∀ b ∈ Prod.fst '' H, g (U^[n] a) = g (U^[n] b) := by
  constructor
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact h p hp q hq
  · intro h p hp q hq; exact h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩

/-- The task's form (`g = id`): settled iff `U^[n]` is constant on the original projection. -/
theorem undisturbed_id_determined_iff (U : X → X) (n : ℕ) (H : Set (X × X)) :
    Determined H (undisturbed id U n) ↔
      ∀ a ∈ Prod.fst '' H, ∀ b ∈ Prod.fst '' H, U^[n] a = U^[n] b :=
  undisturbed_determined_iff id U n H

/-- After any sequence of steps from the diagonal: the counterfactual is settled iff it agrees on
all originals giving the observed readings. -/
theorem undisturbed_determined_after_run_iff (U : X → X) (n : ℕ) (es : List (E × Y)) :
    Determined (run r T es diag) (undisturbed g U n) ↔
      ∀ a b, reads r T (es.map Prod.fst) a = es.map Prod.snd →
        reads r T (es.map Prod.fst) b = es.map Prod.snd → g (U^[n] a) = g (U^[n] b) := by
  rw [undisturbed_determined_iff, fst_image_run_diag]
  exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

/-- The counterfactual depends only on the original projection. -/
theorem undisturbed_determined_congr_fst (U : X → X) (n : ℕ) {H H' : Set (X × X)}
    (h : Prod.fst '' H = Prod.fst '' H') :
    Determined H (undisturbed g U n) ↔ Determined H' (undisturbed g U n) := by
  rw [undisturbed_determined_iff, undisturbed_determined_iff, h]

/-- Settling the original (up to `U^[n]`) settles the counterfactual. -/
theorem undisturbed_of_original (U : X → X) (n : ℕ) {H : Set (X × X)}
    (h : Determined H (before (fun x => g (U^[n] x)))) : Determined H (undisturbed g U n) := h

/-- From the diagonal, settling the original exactly settles the current state (effects are
deterministic); the converse is what fails (`Panel.feel_*`). -/
theorem now_of_original_after_run (es : List (E × Y))
    (h : Determined (run r T es diag) (before id)) : Determined (run r T es diag) (now g) := by
  rintro ⟨a, x⟩ hp ⟨b, x'⟩ hq
  have e1 := current_eq_eff r T hp
  have e2 := current_eq_eff r T hq
  have hab : a = b := h _ hp _ hq
  simp only [now]; rw [e1, e2, hab]

/-- Twins persist: two pairs with the same current state stay together along the subject's own
readings, whatever is done later. -/
theorem twins_persist (plan : List E) {H : Set (X × X)} {x x' z : X} (hx : (x, z) ∈ H)
    (hx' : (x', z) ∈ H) :
    (x, eff T plan z) ∈ run r T (plan.zip (reads r T plan z)) H ∧
      (x', eff T plan z) ∈ run r T (plan.zip (reads r T plan z)) H := by
  have hl := reads_length r T plan z
  constructor <;> rw [mem_run_iff, List.map_fst_zip (by omega), List.map_snd_zip (by omega)]
  · exact ⟨(x, z), hx, rfl, rfl, rfl⟩
  · exact ⟨(x', z), hx', rfl, rfl, rfl⟩

end Frame

/-! ## 1. Witnesses: a panel

State `(t, d)`: temperature and draft. Left closed, nothing changes (`U = id`). Opening the panel
lets the draft set the temperature (`t := d`). `feel` opens and reads the draft; `thermo` reads
the temperature, then opens. Target observable: the temperature `Prod.fst`. -/

namespace Panel

abbrev PX := Bool × Bool

inductive PTest | feel | thermo
  deriving DecidableEq

def pr : PTest → PX → Bool
  | .feel, (_, d) => d
  | .thermo, (t, _) => t

def pT : PTest → PX → PX
  | _, (_, d) => (d, d)

/-- After `feel` with reading `y`, the compatible pairs are exactly `((t, y), (y, y))`. -/
theorem feel_state (y : Bool) (x₀ x : PX) :
    (x₀, x) ∈ run pr pT [(.feel, y)] diag ↔ x₀.2 = y ∧ x = (y, y) := by
  rw [mem_run_diag_iff]
  obtain ⟨t, d⟩ := x₀
  simp only [List.map_cons, List.map_nil, reads, pr, pT, eff, List.cons.injEq, and_true]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- **Current known exactly** after `feel`. -/
theorem feel_now_determined (y : Bool) :
    Determined (run pr pT [(.feel, y)] diag) (now id) := by
  rintro ⟨a, x⟩ h ⟨b, x'⟩ h'
  rw [feel_state] at h h'
  simp [now, h.2, h'.2]

/-- **…yet the counterfactual temperature is open**, at every horizon (and so is the earlier
temperature, `n = 0`). -/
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
  simp [reads, pr, pT, eff]

/-- **Current temperature open** after `thermo`… -/
theorem thermo_now_open (y : Bool) :
    ¬ Determined (run pr pT [(.thermo, y)] diag) (now Prod.fst) := by
  intro h
  have := h ((y, true), (true, true)) ((thermo_state y _ _).2 ⟨rfl, rfl⟩)
    ((y, false), (false, false)) ((thermo_state y _ _).2 ⟨rfl, rfl⟩)
  simp [now] at this

/-- **…yet the counterfactual temperature is determined**, at every horizon. -/
theorem thermo_undisturbed_determined (y : Bool) (n : ℕ) :
    Determined (run pr pT [(.thermo, y)] diag) (undisturbed Prod.fst id n) := by
  rintro ⟨a, x⟩ h ⟨b, x'⟩ h'
  rw [thermo_state] at h h'
  simp [undisturbed, h.1, h'.1]

/-- **The current projection does not decide the counterfactual.** Two states reached from the
diagonal with the same current projection `{(true, true)}`: in one the counterfactual is open,
in the other determined. -/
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
    simp [reads, pr, pT] at h h'
    rw [h.1.1, h'.1.1]

/-- Non-injective undisturbed dynamics: left closed for a period, the panel cools. -/
def cool : PX → PX
  | (_, d) => (false, d)

theorem cool_iterate_fst (n : ℕ) (x : PX) : (cool^[n + 1] x).1 = false := by
  rw [Function.iterate_succ_apply']
  obtain ⟨t, d⟩ := cool^[n] x
  rfl

/-- **Determined up to `U^n`, not exactly.** With cooling dynamics, after `feel` the earlier
temperature is open, yet the undisturbed-now temperature (one or more periods on) is determined:
the counterfactual needs the original only modulo `U^[n]`. -/
theorem feel_cooling :
    ¬ Determined (run pr pT [(.feel, true)] diag) (before Prod.fst) ∧
      ∀ n, Determined (run pr pT [(.feel, true)] diag) (undisturbed Prod.fst cool (n + 1)) := by
  refine ⟨feel_undisturbed_open true 0, fun n p _ q _ => ?_⟩
  simp only [undisturbed, cool_iterate_fst]

end Panel

/-! ## 2. The valve model made sequential

Carrier `Bool × (Bool × Bool)`: organization (`true` = series) and two valve positions, as in
`B3A09.Experiments` (exp:669544bb, `COMMISSIONS/B3-A09/inquiry/Experiments.lean` §4), restated.
New: effects. Forcing `(a, b)` sets the positions to `(a, b)` and keeps the organization; passive
has no effect. -/

namespace Valves

abbrev VX := Bool × (Bool × Bool)

inductive VExp where
  | passive : VExp
  | force : Bool → Bool → VExp
  deriving DecidableEq

/-- Flow through the arrangement (verbatim from `B3A09.Experiments.flow`). -/
def flow (org : Bool) (a b : Bool) : Bool := if org then a && b else a || b

/-- Readings (verbatim from `B3A09.Experiments.vObs`). -/
def vObs : VExp → VX → Bool
  | .passive, (org, st) => flow org st.1 st.2
  | .force a b, (org, _) => flow org a b

/-- New: effects. -/
def vEff : VExp → VX → VX
  | .passive, x => x
  | .force a b, (org, _) => (org, (a, b))

/-- Passive flow at the original positions. -/
def pflow (x : VX) : Bool := flow x.1 x.2.1 x.2.2

/-- The joint record: every reading, each on the original unit (supplied outcomes). -/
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

/-- **Passive, then force (open, shut):** original cells are exactly the
(organization, passive-flow) cells. -/
theorem passive_then_force_cell (x₀ : VX) :
    cell vObs vEff [.passive, .force true false] x₀ = {x' | x'.1 = x₀.1 ∧ pflow x' = pflow x₀} := by
  rw [cell_eq]
  ext ⟨o, a, b⟩
  obtain ⟨o₀, a₀, b₀⟩ := x₀
  simp only [Set.mem_ofPred_eq, pflow]
  revert o a b o₀ a₀ b₀; decide

/-- …so this one fixed order attains the joint record on every unit. -/
theorem passive_then_force_eq_joint (x₀ : VX) :
    cell vObs vEff [.passive, .force true false] x₀ = jointCell x₀ := by
  rw [passive_then_force_cell, jointCell_eq]

/-- **Force (open, shut), then passive:** original cells are the organization only; the prior
positions are completely unresolved. -/
theorem force_then_passive_cell (x₀ : VX) :
    cell vObs vEff [.force true false, .passive] x₀ = {x' | x'.1 = x₀.1} := by
  rw [cell_eq]
  ext ⟨o, a, b⟩
  obtain ⟨o₀, a₀, b₀⟩ := x₀
  simp only [Set.mem_ofPred_eq]
  revert o a b o₀ a₀ b₀; decide

/-- The two orders differ: the reverse order is strictly coarser on every unit (each cell of
the first order is a proper subset of the corresponding cell of the second). -/
theorem order_matters (x₀ : VX) :
    cell vObs vEff [.passive, .force true false] x₀ ⊂ cell vObs vEff [.force true false, .passive] x₀ := by
  rw [passive_then_force_cell, force_then_passive_cell]
  -- an original with the same organization and the other passive flow
  have key : ∀ x₀ : VX, ∃ x' : VX, x'.1 = x₀.1 ∧ pflow x' ≠ pflow x₀ := by decide
  refine ⟨fun x h => h.1, fun h => ?_⟩
  obtain ⟨x', h1, h2⟩ := key x₀
  exact h2 (h h1).2

/-- **Any plan that starts by forcing leaves the prior positions unresolved**: every original with
the same organization stays in the cell, whatever follows. -/
theorem force_first_positions_open (a b : Bool) (rest : List VExp) (x₀ : VX) (st : Bool × Bool) :
    (x₀.1, st) ∈ cell vObs vEff (.force a b :: rest) x₀ := by
  rw [cell_eq]
  obtain ⟨o, p⟩ := x₀
  simp [reads, vObs, vEff]

end Valves

/-! ## 3. Learning by a destructive departure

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
    (θ₀, θ) ∈ run dr dT [(.strong, y)] diag ↔ θ₀ = y ∧ θ = false := by
  rw [mem_run_diag_iff]; simp [reads, dr, dT, eff]

/-- `strong` settles the original `θ` (its reading precedes its effect). -/
theorem strong_settles_original (y : Bool) :
    Determined (run dr dT [(.strong, y)] diag) (before id) := by
  rintro ⟨a, x⟩ h ⟨b, x'⟩ h'
  rw [strong_state] at h h'
  simp [before, h.1, h'.1]

/-- After `strong`, the current `θ` is `0` whatever the original was. -/
theorem strong_damages (y θ₀ θ : Bool) (h : (θ₀, θ) ∈ run dr dT [(.strong, y)] diag) :
    θ = false := ((strong_state y θ₀ θ).1 h).2

/-- …so after reading `1` the current is no longer the original. -/
theorem strong_current_ne_original : (true, false) ∈ run dr dT [(.strong, true)] diag ∧
    ∀ p ∈ run dr dT [(.strong, true)] diag, p.2 ≠ p.1 := by
  refine ⟨(strong_state _ _ _).2 ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨a, x⟩ h
  rw [strong_state] at h
  simp [h.1, h.2]

/-- **No later test recovers `θ` from the subject:** after `strong`, every plan's readings are the
same for every original. -/
theorem no_later_test_reads_original (plan : List DTest) (θ₀ θ₀' : Bool) :
    reads dr dT plan (dT .strong θ₀) = reads dr dT plan (dT .strong θ₀') := rfl

/-- The subject after `strong` with the record discarded. -/
def withoutRecord : Set (Bool × Bool) := {p | ∃ y, p ∈ run dr dT [(.strong, y)] diag}

/-- **Knowledge-state form:** from the subject without the record, no continuation plan of any
length (run on the subject, observing its own readings) settles the original `θ`. -/
theorem no_continuation_recovers (plan : List DTest) :
    ¬ Determined (run dr dT (plan.zip (reads dr dT plan false)) withoutRecord) (before id) := by
  have h1 : (true, false) ∈ withoutRecord := ⟨true, (strong_state _ _ _).2 ⟨rfl, rfl⟩⟩
  have h0 : (false, false) ∈ withoutRecord := ⟨false, (strong_state _ _ _).2 ⟨rfl, rfl⟩⟩
  obtain ⟨k1, k0⟩ := twins_persist dr dT plan h1 h0
  intro h
  have := h _ k1 _ k0
  simp [before] at this

/-- **The record settles the counterfactual** "θ now had `strong` not been performed"
(`U = id`, any horizon `n`). -/
theorem record_settles_counterfactual (y : Bool) (n : ℕ) :
    Determined (run dr dT [(.strong, y)] diag) (undisturbed id id n) := by
  rintro ⟨a, x⟩ h ⟨b, x'⟩ h'
  rw [strong_state] at h h'
  simp [undisturbed, h.1, h'.1]

/-- …while the counterfactual value differs from the actual current value when `y = 1`. -/
theorem counterfactual_ne_now (n : ℕ) :
    ∀ p ∈ run dr dT [(.strong, true)] diag, undisturbed id id n p ≠ now id p := by
  rintro ⟨a, x⟩ h
  rw [strong_state] at h
  simp [undisturbed, now, h.1, h.2]

/-- `gentle` does not settle `θ`. -/
theorem gentle_open : ¬ Determined (run dr dT [(.gentle, false)] diag) (before id) := by
  intro h
  have := h (true, true) (by rw [mem_run_diag_iff]; simp [reads, dr, dT, eff])
    (false, false) (by rw [mem_run_diag_iff]; simp [reads, dr, dT, eff])
  simp [before] at this

end Damage

end DisturbingSteps
