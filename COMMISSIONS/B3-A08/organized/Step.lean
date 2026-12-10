import Cascade.Assembly
import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice

/-!
# What is in a step?  Communication among orthogonal components as a fixed-point problem (B3-A08, on N-r2)

Nothing here is adopted.  Books I–II are imported, not changed.

Harel (1987, §7) left open what happens when orthogonal components broadcast events that trigger one
another within one reaction, including generated events and negated triggers.  Two answers became
established:

* **STATEMATE** (Harel–Naamad 1996): changes made in a step take effect in the *next* step.  A step
  always exists, but the operational status must carry generated, still-unsensed events in addition to
  the configuration.
* **Synchrony hypothesis** (Pnueli–Shalev 1991): generated events are sensed in the *same* step.
  A Pnueli–Shalev step is a *set of transitions*, globally consistent and selected causally by
  inseparability; negated triggers and conflicting transitions make the step map non-monotone and
  nondeterministic.  Huizing and Gerth showed that, for semantics observed purely as sets of events,
  causality, synchrony and compositionality cannot all be had; Lüttgen and Mendler obtain a
  compositional, fully abstract semantics in a richer (intuitionistic Kripke) domain.

This file studies a deliberately simpler abstraction — **event-emission fixed points**, in which every
enabled transition fires and a step is a set of emitted signals.  That is closer to Esterel's
constructive semantics (Berry; Shiple–Berry–Touati) than to Pnueli–Shalev transition-set steps, which are
*not* modelled here.  (The first draft attributed the abstraction to Pnueli–Shalev; the independent
critic corrected this — `CRITIC.md`, finding 9.)

* `stepMap`, `Consistent E G := G = F (E ∪ G)` (global consistency of emitted signals).
* `lfp_consistent`, `lfp_least` (**Knaster–Tarski**): a *monotone* reaction (no negated triggers) has a
  least consistent step, the constructive one.  This covers only the negation-free case.
* `Selfish.two_consistent`: the trigger `f / f` admits two consistent steps, `∅` and `{f}`;
  `Selfish.causal_empty`: the constructive step is `∅` (Esterel's non-determinism / self-justification).
* `Paradox.no_consistent`: the trigger `¬f / f` admits no consistent step (non-reactivity).
* `Compose.parts_total_whole_not`: two components, `¬a / b` and `b / a`, each have exactly one
  consistent step for every external stimulus, while their composition has none at the empty stimulus.
  This is a **causality-cycle** failure (an instantaneous cyclic dependency through a negation).  It is
  *not* the replay's `RMoore.not_total_couple` deadlock: `RMoore.couple` is Moore-style (each member
  reads the partner's *previous* readout — already a delayed convention) and deadlocks because its joint
  admissibility excludes every successor, a *constraint* failure with a different repair.  Nor is it the
  Huizing–Gerth phenomenon, which concerns compositionality, not existence.  The replay therefore
  contains both conventions: delayed coupling (`RMoore`) and an instantaneous algebraic loop
  (`Feedback`).
* `Chain.differ`: with `A: e/f` and `B: f/·`, the configuration after one *step* is `(A₁, B₁)` under
  synchrony and `(A₁, B₀)` under the next-step convention; STATEMATE's asynchronous *superstep* reaches
  `(A₁, B₁)` too.  "The state after the event" depends on the convention and on step versus superstep
  granularity.
* `History.retained_matters`, `History.default_ignores`: Harel's history connector is a *retained
  condition*.  Two statuses with the same active configuration (outside the superstate) and different
  retained last-visited substates re-enter differently through `H` and identically through the
  default.  Whether a retained condition belongs to "the state" depends on which operations are in
  question.
* `Chain.config_insufficient`: under the next-step convention two statuses with the same configuration
  and different pending events have different next configurations; the configuration is not the
  operational state (Harel–Naamad's "status").

The relation to feedback: a same-step reaction is a loop closed instantaneously.  Monotone loops are
solved by least fixed points; the real-valued loops of `Feedback.lean` by an incremental-slope
condition.  In each case well-posedness is a theorem *under hypotheses*, and its failures are
informative alternatives.
-/

set_option autoImplicit false

namespace B3A08.Step

variable {Ev : Type}

/-- The map whose fixed points are the consistent same-step responses to external events `E`. -/
def stepMap (F : Set Ev → Set Ev) (E : Set Ev) (G : Set Ev) : Set Ev := F (E ∪ G)

/-- Global consistency: the generated events are exactly what is generated when they are present. -/
def Consistent (F : Set Ev → Set Ev) (E G : Set Ev) : Prop := G = F (E ∪ G)

section Monotone

variable (F : Set Ev → Set Ev) (hF : Monotone F) (E : Set Ev)

/-- The step map as an order homomorphism, for a monotone reaction. -/
def stepHom : Set Ev →o Set Ev := ⟨stepMap F E, fun _ _ h => hF (Set.union_subset_union_right E h)⟩

/-- **Knaster–Tarski**: a monotone reaction has a consistent step. -/
theorem lfp_consistent : Consistent F E (OrderHom.lfp (stepHom F hF E)) :=
  (OrderHom.map_lfp (stepHom F hF E)).symm

/-- **The least consistent step**: every consistent step contains it. -/
theorem lfp_least {G : Set Ev} (hG : Consistent F E G) : OrderHom.lfp (stepHom F hF E) ⊆ G :=
  OrderHom.lfp_le _ (le_of_eq hG.symm)

end Monotone

/-! ## Self-justification and paradox -/

namespace Selfish

/-- One event `f` (`Unit`); the trigger `f / f`. -/
def F : Set Unit → Set Unit := fun S => S

theorem two_consistent : Consistent F ∅ ∅ ∧ Consistent F ∅ Set.univ := by
  constructor <;> simp [Consistent, F]

/-- The causal step is the empty one. -/
theorem causal_empty : OrderHom.lfp (stepHom F (fun _ _ h => h) ∅) = ∅ :=
  Set.subset_empty_iff.1 (lfp_least F (fun _ _ h => h) ∅ (by simp [Consistent, F]))

end Selfish

namespace Paradox

open Classical in
/-- The trigger `¬f / f`. -/
noncomputable def F : Set Unit → Set Unit := fun S => if () ∈ S then ∅ else Set.univ

theorem no_consistent (G : Set Unit) : ¬ Consistent F ∅ G := by
  intro h
  by_cases hG : () ∈ G
  · have : () ∈ F (∅ ∪ G) := h ▸ hG
    simp [F, hG] at this
  · have : () ∈ F (∅ ∪ G) := by simp [F, hG]
    exact hG (h ▸ this)

end Paradox

/-! ## Composition: total parts, no whole step -/

namespace Compose

/-- Events `a` (`false`) and `b` (`true`). -/
abbrev E2 := Bool

open Classical in
/-- Component `P`: `¬a / b`. -/
noncomputable def P : Set E2 → Set E2 := fun S => if false ∈ S then ∅ else {true}

open Classical in
/-- Component `Q`: `b / a`. -/
noncomputable def Q : Set E2 → Set E2 := fun S => if true ∈ S then {false} else ∅

/-- Broadcast composition: both react to the same present events. -/
def par (F G : Set E2 → Set E2) : Set E2 → Set E2 := fun S => F S ∪ G S

/-- `P` alone has exactly one consistent step for each stimulus (it does not sense its own output). -/
theorem P_total (E : Set E2) : ∃! G, Consistent P E G := by
  classical
  by_cases ha : false ∈ E
  · refine ⟨∅, by simp [Consistent, P, ha], fun G hG => ?_⟩
    rw [hG]; simp [P, ha]
  · refine ⟨{true}, ?_, fun G hG => ?_⟩
    · simp only [Consistent, P]; rw [if_neg]; simp [ha]
    · rw [hG]
      simp only [P]
      by_cases hg : false ∈ G
      · exfalso
        have : false ∈ P (E ∪ G) := hG ▸ hg
        simp [P] at this
      · rw [if_neg]; simp [ha, hg]

/-- `Q` alone has exactly one consistent step for each stimulus. -/
theorem Q_total (E : Set E2) : ∃! G, Consistent Q E G := by
  classical
  by_cases hb : true ∈ E
  · refine ⟨{false}, by simp [Consistent, Q, hb], fun G hG => ?_⟩
    rw [hG]; simp [Q, hb]
  · refine ⟨∅, ?_, fun G hG => ?_⟩
    · simp [Consistent, Q, hb]
    · rw [hG]
      by_cases hg : true ∈ G
      · exfalso
        have : true ∈ Q (E ∪ G) := hG ▸ hg
        simp [Q] at this
      · simp [Q, hb, hg]

/-- **The communicating whole has no consistent step** at the empty stimulus. -/
theorem whole_none (G : Set E2) : ¬ Consistent (par P Q) ∅ G := by
  classical
  intro h
  have hG : G = P G ∪ Q G := by simpa [Consistent, par] using h
  by_cases ha : false ∈ G
  · -- `a` present: `P` silent, so `a` must come from `Q`, which needs `b`, which only `P` generates
    have hP : P G = ∅ := by simp [P, ha]
    have hb : true ∈ G := by
      have : false ∈ Q G := by rw [hG, hP] at ha; simpa using ha
      by_contra hb; simp [Q, hb] at this
    have : true ∈ P G ∪ Q G := hG ▸ hb
    rw [hP] at this
    simp [Q] at this
  · -- `a` absent: `P` generates `b`, so `Q` generates `a`
    have hb : true ∈ G := by
      have : true ∈ P G ∪ Q G := by simp [P, ha]
      exact hG ▸ this
    have : false ∈ P G ∪ Q G := by simp [Q, hb]
    exact ha (hG ▸ this)

theorem parts_total_whole_not :
    (∀ E, ∃! G, Consistent P E G) ∧ (∀ E, ∃! G, Consistent Q E G) ∧ ∀ G, ¬ Consistent (par P Q) ∅ G :=
  ⟨P_total, Q_total, whole_none⟩

end Compose

/-! ## Same step versus next step -/

namespace Chain

/-- Configurations of two orthogonal components: `A ∈ {A₀, A₁}`, `B ∈ {B₀, B₁}` (`false`/`true`). -/
abbrev Cfg := Bool × Bool

/-- Events: `e` external, `f` generated by `A`. -/
inductive Sig | e | f
  deriving DecidableEq

/-- `A: A₀ --e/f--> A₁`; `B: B₀ --f--> B₁`. Moves given the events sensed. -/
def move (c : Cfg) (sensed : Sig → Bool) : Cfg :=
  (c.1 || (!c.1 && sensed .e), c.2 || (!c.2 && sensed .f))

/-- Events generated by the transitions taken at `c` on `sensed`. -/
def gen (c : Cfg) (sensed : Sig → Bool) : Sig → Bool := fun ev => ev == .f && !c.1 && sensed .e

/-- **Synchrony hypothesis**: generated events are sensed in the same step (here the causal closure is
reached in one round because `B` generates nothing). -/
def sameStep (c : Cfg) (ext : Sig → Bool) : Cfg :=
  move c (fun ev => ext ev || gen c ext ev)

/-- **Next-step convention**: a status is a configuration with pending events; a step senses the
external and pending events and passes on what it generates. -/
def nextStep (st : Cfg × (Sig → Bool)) (ext : Sig → Bool) : Cfg × (Sig → Bool) :=
  let sensed := fun ev => ext ev || st.2 ev
  (move st.1 sensed, gen st.1 sensed)

def onlyE : Sig → Bool := fun ev => ev == .e
def noEv : Sig → Bool := fun _ => false

/-- **The configuration after the event differs between the semantics.** -/
theorem differ :
    sameStep (false, false) onlyE = (true, true) ∧ (nextStep ((false, false), noEv) onlyE).1 = (true, false) ∧
      (nextStep (nextStep ((false, false), noEv) onlyE) noEv).1 = (true, true) := by
  refine ⟨rfl, rfl, rfl⟩

/-- **Under the next-step convention the configuration is not the operational state**: the same
configuration with and without a pending `f` has different successors. -/
theorem config_insufficient :
    (nextStep ((true, false), fun ev => ev == .f) noEv).1 ≠ (nextStep ((true, false), noEv) noEv).1 := by
  decide

end Chain

/-! ## History: a retained condition that only some operations read -/

namespace History

/-- Substates of a superstate `D`. -/
inductive Sub | s₁ | s₂
  deriving DecidableEq

/-- Operational status: the active substate of `D` (`none` when outside `D`) and the retained
last-visited substate. -/
abbrev Status := Option Sub × Sub

/-- Leave `D`, retaining the substate left. -/
def leave (st : Status) : Status := (none, (st.1.getD st.2))

/-- Enter `D` by its default (`s₁`). -/
def enterDefault (st : Status) : Status := (some .s₁, st.2)

/-- Enter `D` by history `H`. -/
def enterHist (st : Status) : Status := (some st.2, st.2)

def a : Status := leave (some .s₁, .s₁)
def b : Status := leave (some .s₂, .s₁)

/-- **Same active configuration, different retained condition, different re-entry through `H`.** -/
theorem retained_matters : a.1 = b.1 ∧ (enterHist a).1 ≠ (enterHist b).1 := by decide

/-- **The default entry ignores the retained condition.** -/
theorem default_ignores : (enterDefault a).1 = (enterDefault b).1 := rfl

end History

end B3A08.Step
