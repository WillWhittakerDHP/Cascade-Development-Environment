import CascadeMemory.FinHigraph.Descendants.Cyclic

/-!
# Solving a question that fails its scope check

The reference evaluator refuses a question that fails its scope check, and its solving stage, run on that question,
returns the semantic verdict, whatever the input (`outOfScope_solved`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Refusal
open Cascade

theorem outOfScope_solved (I : Input) (q : Question) (h : I.checkQ q = false) :
    (∃ r, run I (.polar q) none = .unsupported r) ∧ (runPolar I q none).1 = .verdict (semanticAnswer I q) := by
  obtain ⟨v, hv⟩ := Supplied.runPolar_complete I.toA I.org.decider q
  rw [← Organization.Supplier.runPolar_eq] at hv
  exact ⟨run_outOfScope I q none h, FinHigraph.Descendants.runPolar_sound hv ▸ hv⟩

end Cascade.Reference.Refusal
