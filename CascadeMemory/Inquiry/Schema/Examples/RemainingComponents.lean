import CascadeMemory.Inquiry.Schema.Residual
import Mathlib.Data.Fintype.Prod

/-!
# Splitting one question and not another

A situation is a verdict and a component.  A constant observation splits neither question, the observation of the
component splits the component and not the verdict, and that of the verdict splits the verdict and not the component
(`progress_depends_on_objective`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema.Bridge.Examples

open Residual (graph)

theorem progress_depends_on_objective :
    let Splits (o q : Bool × Bool → Bool) : Prop := Rel.SomeSplit (fun _ => True) (graph o) q
    let verdict := Prod.fst
    let component := Prod.snd
    (¬ Splits (fun _ => true) verdict ∧ ¬ Splits (fun _ => true) component) ∧
      (¬ Splits Prod.snd verdict ∧ Splits Prod.snd component) ∧
        (Splits Prod.fst verdict ∧ ¬ Splits Prod.fst component) := by
  simp only [Rel.SomeSplit, Rel.Feasible, Rel.PossibleAns, Rel.Fld, graph]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide

end Cascade.Inquiry.Schema.Bridge.Examples
