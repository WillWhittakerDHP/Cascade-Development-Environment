import Mathlib.Data.List.Find
import Combined.Provenance
import Ops.Direct
import Inquiry.Revision
import Inquiry.Countermodels
import Prep.Prepare
import Reduce.Prepare

/-!
# Reduce.Settlement — what literal settlement and the plan checks do not decide, and attribution

Literal settlement is sound, not complete: it misses a tautological gate (`gEval3_taut_unsettled`,
`ctxEdges_keeps_taut`) and an atom entailed by two coupled literals (`gEval3_coupled_unsettled`); the
unate plan check rejects a constant compiled gate (`unate_rejects_constant`); the refinement reuse
condition is not necessary (`refine_not_necessary`).  On a valve example the deletion of every edge
belongs to settlement and the cone together (`valve_closed_attribution`); with the valve open,
settlement ungates an edge and deletes none, which a count of admitted edges cannot see
(`valve_open_ungates`).
-/

namespace Reduce.Settlement
open Cascade Prep Reduce Ops

section Settlement

/-- A tautological gate: `g ∨ ¬ g`. -/
def tautG : Gate := .or (.attr 0 0 true) (.not (.attr 0 0 true))

theorem tautG_holds (W : World) : tautG.Holds W := by
  simp only [tautG, Gate.Holds]
  exact em _

/-- **The logical converse of `gEval3_sound` fails**: the gate holds in every interpretation, and
literal settlement leaves it unsettled. -/
theorem gEval3_taut_unsettled : gEval3 [] tautG = none ∧ ∀ W, tautG.Holds W :=
  ⟨by decide, tautG_holds⟩

/-- Consequence: settlement keeps the edge gated (it becomes a variable for compilation, with both
polarities, so the extremes plan's unate check fails on it). -/
theorem ctxEdges_keeps_taut : ctxEdges [] [⟨0, 1, tautG⟩] = [⟨0, 1, tautG⟩] := by decide

/-- A consistent premise set whose literals jointly entail an atom that `litVal` does not settle:
"description 0 refers (attribute 1 is true)" and "if it refers, attribute 0 is not false". -/
def kCouple : List Lit := [⟨1, 0, true, true⟩, ⟨0, 0, false, false⟩]

theorem kCouple_entails (W : World) (hK : ∀ l ∈ kCouple, l.Holds W) : (Gate.attr 0 0 true).Holds W := by
  have h1 := hK ⟨1, 0, true, true⟩ (by simp [kCouple])
  have h2 := hK ⟨0, 0, false, false⟩ (by simp [kCouple])
  simp only [Lit.Holds] at h1 h2
  obtain ⟨b, hb, _⟩ := h1
  refine ⟨b, hb, ?_⟩
  cases hv : W.val 0 b
  · exact absurd ⟨b, hb, hv⟩ h2
  · rfl

theorem kCouple_consistent : ∀ l ∈ kCouple, l.Holds ⟨fun _ => some 0, fun _ => true, fun _ _ => true⟩ := by
  intro l hl
  simp only [kCouple, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp [Lit.Holds]

/-- **Incompleteness already on an atom**: entailed, consistent, unsettled. -/
theorem gEval3_coupled_unsettled : gEval3 kCouple (.attr 0 0 true) = none := by decide

/-- **The refinement reuse condition is sufficient, not necessary.**  `kTrue` does not refine
`kFalse` (`Combined.refines_fail_revision`), yet on an edge list whose gates do not mention the
revised literal the view specialised to `kFalse` is reusable. -/
theorem refine_not_necessary :
    ¬ Combined.Refines Combined.kFalse Combined.kTrue ∧
    Combined.tcone 3 (ctxEdges Combined.kTrue (Combined.tcone 3 (ctxEdges Combined.kFalse
        [Combined.ge 0 1, Combined.ge 1 2]) [0] [2] 2)) [0] [2] 2 =
      Combined.tcone 3 (ctxEdges Combined.kTrue [Combined.ge 0 1, Combined.ge 1 2]) [0] [2] 2 :=
  ⟨Combined.refines_fail_revision, by decide⟩

/-- The compiled form of the tautological gate (one unsettled variable, both polarities). -/
def cTaut : CGate := .or (.var 0) (.not (.var 0))

/-- **Plan eligibility is sufficient, not complete**: the unate check rejects the compiled
tautology (so the valuation plan, `2^g` masks, is selected), although the gate is constant and the
two extreme masks would answer exactly. -/
theorem unate_rejects_constant : (unateC (cgOcc true cTaut)).val = false ∧ ∀ m, cgEval m cTaut = true := by
  refine ⟨by decide, fun m => ?_⟩
  simp only [cTaut, cgEval]
  cases m.testBit 0 <;> rfl

end Settlement


section Attribution

/-- A valve supply: valve blob 4 → 3 gated by "valve open" (attribute `0` of description `2`),
then 3 → 5 → 6 → 7.  All blobs are atomic, so the atomic descent admits all four edges. -/
def valveEdges : List GEdge := [⟨4, 3, .attr 0 2 true⟩, ⟨3, 5, .always⟩, ⟨5, 6, .always⟩, ⟨6, 7, .always⟩]

/-- Settlement premises with the valve closed: the constraint literal "the valve is not open"
(`kValveClosed_lits`), then the `ifDenotes` reading of a report `⟨0, 3, 1, true⟩` about description `3`. -/
def kValveClosed : List Lit := [⟨0, 2, true, false⟩, ⟨1, 3, false, false⟩]

theorem kValveClosed_lits : litsOfFml (.not (.attrIs 0 (.d 2) true)) = [⟨0, 2, true, false⟩] := rfl

/-- **Attribution.**  Settlement deletes one edge (4 → 3); the cone between the valve region
`{4}` and the ceiling region `{7}` then deletes the remaining three (3 → 0).  The cone alone
deletes nothing (4 → 4), so the edge-disable operation does not cause the 4 → 0 effect by itself.
Settlement followed by the combined cone `T` also leaves no edge. -/
theorem valve_closed_attribution :
    ctxEdges kValveClosed valveEdges = [⟨3, 5, .always⟩, ⟨5, 6, .always⟩, ⟨6, 7, .always⟩] ∧
    cone 12 (ctxEdges kValveClosed valveEdges) [4] [7] 4 = [] ∧
    cone 12 valveEdges [4] [7] 4 = valveEdges ∧
    Combined.tcone 12 (ctxEdges kValveClosed valveEdges) [4] [7] 4 = [] := by
  decide

/-- Valve open: settlement ungates the edge (gated edges 1 → 0) and deletes none (4 → 4); a count
of admitted edges cannot see this effect. -/
theorem valve_open_ungates :
    ctxEdges [⟨0, 2, true, true⟩, ⟨1, 3, false, false⟩] valveEdges =
      [⟨4, 3, .always⟩, ⟨3, 5, .always⟩, ⟨5, 6, .always⟩, ⟨6, 7, .always⟩] := by
  decide

end Attribution

end Reduce.Settlement
