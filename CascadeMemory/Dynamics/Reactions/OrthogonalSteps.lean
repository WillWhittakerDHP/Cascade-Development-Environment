import Cascade.Assembly
import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice

/-!
# Steps of orthogonal components as fixed points of event emission

A reaction `F : Set Ev → Set Ev` gives the events emitted when a set of events is present: every enabled transition
fires, and a step is a set of emitted events.  Pnueli–Shalev steps, which are sets of transitions, and the
constructive statuses of Esterel are defined in `Dynamics/Reactions/JustifiedSteps.lean`.

* `Consistent F E G`: `G = F (E ∪ G)`, the emissions `G` are sensed in the step that emits them.
* `lfp_consistent`, `lfp_least` (Knaster–Tarski): a *monotone* reaction has a least consistent step.
* `Selfish.two_consistent`: the trigger `f / f` admits two consistent steps, `∅` and `{f}`;
  `Selfish.causal_empty`: the least one is `∅`.
* `Paradox.no_consistent`: the trigger `¬f / f` admits no consistent step.
* `Compose.parts_total_whole_not`: two components, `¬a / b` and `b / a`, each have exactly one
  consistent step for every external stimulus, while their composition has none at the empty stimulus.
* `Chain.differ`: with `A: e/f` and `B: f/·`, the configuration after one step is `(A₁, B₁)` when emissions are sensed
  in the same step and `(A₁, B₀)` when they are sensed in the next, where a second step reaches `(A₁, B₁)`.
* `Chain.config_insufficient`: when emissions are sensed in the next step, two statuses with the same configuration
  and different pending events have different next configurations.
* `History.retained_matters`, `History.default_ignores`: two statuses with the same active configuration (outside the
  superstate) and different retained last-visited substates re-enter differently through the history connector `H` and
  to the same substate through the default.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Reactions

variable {Ev : Type}

/-- The map whose fixed points are the consistent same-step responses to external events `E`. -/
def stepMap (F : Set Ev → Set Ev) (E : Set Ev) (G : Set Ev) : Set Ev := F (E ∪ G)

/-- The generated events are exactly what is generated when they are present. -/
def Consistent (F : Set Ev → Set Ev) (E G : Set Ev) : Prop := G = F (E ∪ G)

section Monotone

variable (F : Set Ev → Set Ev) (hF : Monotone F) (E : Set Ev)

/-- The step map as an order homomorphism, for a monotone reaction. -/
def stepHom : Set Ev →o Set Ev := ⟨stepMap F E, fun _ _ h => hF (Set.union_subset_union_right E h)⟩

theorem lfp_consistent : Consistent F E (OrderHom.lfp (stepHom F hF E)) :=
  (OrderHom.map_lfp (stepHom F hF E)).symm

theorem lfp_least {G : Set Ev} (hG : Consistent F E G) : OrderHom.lfp (stepHom F hF E) ⊆ G :=
  OrderHom.lfp_le _ (le_of_eq hG.symm)

end Monotone

/-! ## Two consistent steps, and none -/

namespace Selfish

/-- One event `f` (`Unit`); the trigger `f / f`. -/
def F : Set Unit → Set Unit := fun S => S

theorem two_consistent : Consistent F ∅ ∅ ∧ Consistent F ∅ Set.univ := by
  constructor <;> simp [Consistent, F]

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

/-- The step in which generated events are sensed at once (the synchrony hypothesis).  One round suffices, because `B`
generates nothing. -/
def sameStep (c : Cfg) (ext : Sig → Bool) : Cfg :=
  move c (fun ev => ext ev || gen c ext ev)

/-- The **next-step convention** of STATEMATE (Harel–Naamad 1996; SRC-0039, not read here): a status is a
configuration with pending events; a step senses the external and pending events and passes on what it generates. -/
def nextStep (st : Cfg × (Sig → Bool)) (ext : Sig → Bool) : Cfg × (Sig → Bool) :=
  let sensed := fun ev => ext ev || st.2 ev
  (move st.1 sensed, gen st.1 sensed)

def onlyE : Sig → Bool := fun ev => ev == .e
def noEv : Sig → Bool := fun _ => false

theorem differ :
    sameStep (false, false) onlyE = (true, true) ∧ (nextStep ((false, false), noEv) onlyE).1 = (true, false) ∧
      (nextStep (nextStep ((false, false), noEv) onlyE) noEv).1 = (true, true) := by
  refine ⟨rfl, rfl, rfl⟩

theorem config_insufficient :
    (nextStep ((true, false), fun ev => ev == .f) noEv).1 ≠ (nextStep ((true, false), noEv) noEv).1 := by
  decide

end Chain

/-! ## The history connector -/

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

/-- Enter `D` by Harel's history connector `H` (Harel 1987; SRC-0038, not read here). -/
def enterHist (st : Status) : Status := (some st.2, st.2)

def a : Status := leave (some .s₁, .s₁)
def b : Status := leave (some .s₂, .s₁)

theorem retained_matters : a.1 = b.1 ∧ (enterHist a).1 ≠ (enterHist b).1 := by decide

theorem default_ignores : (enterDefault a).1 = (enterDefault b).1 := rfl

end History

end Cascade.Dynamics.Reactions
