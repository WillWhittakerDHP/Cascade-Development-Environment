import COMMISSIONS.«B3-A11».synthesis.Passage
import COMMISSIONS.«B3-A11».synthesis.Retention
import COMMISSIONS.«B3-A11».synthesis.Interfaces
import COMMISSIONS.«B3-A11».synthesis.Formation
import COMMISSIONS.«B3-A11».synthesis.Whole
import COMMISSIONS.«B3-A11».synthesis.State
import COMMISSIONS.«B3-A11».synthesis.critic.Critic

/-!
# B3-A11 · Integrated entry point

Imports every B3-A11 synthesis module together with the returned A08 and A10 modules they use, in one
environment over locked N-r2, and the independent critic's module, which imports the synthesis
modules and refines them.  Successful elaboration shows that the module identities, namespaces and
dependencies fit: A10's `Revision` and `Ladder`, A08's `Formation`, N-r2's `Excursion`, `Observation`,
`Answer.Field` and `Supply`, and the six synthesis modules coexist without duplicated declarations.

`synthesis_junction` states, in one theorem, the central junction the commission asked for: exterior
traversal, hidden conditions and the composed state of a whole.  Each conjunct is proved by a different
module, and the conjunction is only meaningful because they share one vocabulary.
-/

set_option autoImplicit false

namespace B3A11

open Cascade.Answer Cascade.Observation

/-- **The junction, in one statement.**
1. The drain's whole condition is derived from its organization (`Whole.isolates_iff`).
2. Isolation leaves the hidden trap open, a stuck valve settles it (`Whole`).
3. A correlated family settles isolation while its marginals do not (`Whole`).
4. Exterior bounded experiments retain exactly the least-weight port record of a hidden part, and the
   trap's present exterior record is insufficient for its future under evaporation
   (`Interfaces.Trap`, through `Retention` and A10's `Fut`).
5. Separate sufficiency for two operation classes is not joint sufficiency (`Retention.Mixed`).
6. A08's and A10's formation differ exactly by the admitted-successor premise (`Formation`). -/
theorem synthesis_junction :
    (∀ c, Whole.Isolates c ↔
      (Whole.wet c = true ∨ Whole.closes c = true) ∧ Whole.seated c = true ∧ Whole.outdoor c = true) ∧
    Field {c | Whole.Isolates c} Whole.wet = {true, false} ∧
    Field.Determined {c | Whole.Isolates c ∧ Whole.closes c = false} Whole.wet true ∧
    (Field Whole.Correlated (fun c => decide (Whole.Isolates c)) = {true} ∧
      Field Whole.Marginals (fun c => decide (Whole.Isolates c)) = {true, false}) ∧
    (Interfaces.portBound (Interfaces.Trap.part 1) Interfaces.Trap.Face =
        Interfaces.portBound (Interfaces.Trap.part 2) Interfaces.Trap.Face ∧
      Cascade.Agreement.view (Interfaces.outcome (In := Interfaces.Trap.In) Interfaces.Trap.part) 1 =
        Cascade.Agreement.view (Interfaces.outcome (In := Interfaces.Trap.In) Interfaces.Trap.part) 2 ∧
      ¬ EntryLedger.Fut Interfaces.Trap.evaporate Interfaces.Trap.passes Set.univ 1 2) ∧
    (EntryLedger.Fut Retention.Mixed.act Retention.Mixed.obs {true} 0 1 ∧
      EntryLedger.Fut Retention.Mixed.act Retention.Mixed.obs {false} 0 1 ∧
      ¬ EntryLedger.Fut Retention.Mixed.act Retention.Mixed.obs ({true} ∪ {false}) 0 1) ∧
    (false ∉ B3A08.Formation.formedTo Formation.Example.T' Formation.Example.T'.adm () ∧
      false ∈ B3A08.Formation.formedTo Formation.Example.T' Set.univ ()) :=
  ⟨Whole.isolates_iff, Whole.isolation_leaves_trap_open, Whole.stuck_valve_settles_trap,
    Whole.correlated_vs_marginals, Interfaces.Trap.same_exterior_now_different_future,
    Retention.Mixed.separate_not_joint, Formation.Example.a08_ne_a10⟩

/-- **What the criticism changed, in one statement** (the critic's theorems, in the integrated build).
1. For a fixed surrounding organization, the bench-test quotient over-retains: a B3A11.Interfaces.Example.short conceals
   whether the part passes at all (`Critic.Bypass.bypass_conceals_passage`).
2. With only accessible endpoints, the drain conceals the trap's condition behind a closing valve
   (`Critic.Drain.drain_accessible_conceals_trap`).
3. The derived drain criterion coincides with A05's route-list criterion (`Critic.Drain.isolates_iff_cutset`).
4. Concealment is single-time: waiting recovers the trap depth (`Critic.TrapTime.trap_fut_iff`).
5. "I choose, nature responds" is strictly inside viability and incomparable with invariance
   (`Critic.Square.quantifier_square`). -/
theorem criticism_junction :
    ((∀ C : Interfaces.Context Interfaces.Example.In, Critic.Extends B3A11.Interfaces.Example.short C →
        ∀ S T : Fin 4 → Prop, (∀ a, S a → ¬ Interfaces.Example.In a) →
        (∀ c, T c → ¬ Interfaces.Example.In c) → ∀ ℓ,
          Cascade.Excursion.RouteW (Passage.union C.rel Interfaces.Example.long) S T ℓ ↔
            Cascade.Excursion.RouteW (Passage.union C.rel Interfaces.none) S T ℓ) ∧
      ¬ Interfaces.BoolEq (Passage.Trav Interfaces.Example.long Interfaces.Example.Face)
          (Passage.Trav (Interfaces.none : Passage.WRel (Fin 4)) Interfaces.Example.Face)) ∧
    ((∀ a b : Fin 8, Critic.Drain.Acc b → ∀ k,
        Cascade.Excursion.Steps (Whole.E Critic.Drain.dry) k a b ↔
          Cascade.Excursion.Steps (Whole.E Critic.Drain.wetC) k a b) ∧
      ¬ Interfaces.BoolEq (Passage.Trav (Whole.trap Critic.Drain.dry) Whole.trapFace)
          (Passage.Trav (Whole.trap Critic.Drain.wetC) Whole.trapFace)) ∧
    (∀ c, Whole.Isolates c ↔ Critic.Drain.cutIsolates c = true) ∧
    (∀ d d', EntryLedger.Fut Interfaces.Trap.evaporate Interfaces.Trap.passes Set.univ d d'
      ↔ d = d') ∧
    ((true ∈ B040.ChoicePredecessor.V (B3A08.Formation.viabChoice Critic.Square.U) ∧
        true ∈ B3A08.Formation.Inv Critic.Square.U ∧
        true ∉ B040.ChoicePredecessor.V (Critic.rviabChoice Critic.Square.U)) ∧
      (true ∈ B040.ChoicePredecessor.V (Critic.rviabChoice B3A08.Formation.Example.T₂) ∧
        true ∉ B3A08.Formation.Inv B3A08.Formation.Example.T₂)) :=
  ⟨Critic.Bypass.bypass_conceals_passage, Critic.Drain.drain_accessible_conceals_trap,
    Critic.Drain.isolates_iff_cutset, Critic.TrapTime.trap_fut_iff, Critic.Square.quantifier_square⟩

end B3A11
