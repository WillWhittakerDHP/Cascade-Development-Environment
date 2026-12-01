import Organization.Supplier
import Cascade.Examples.Inference

/-!
# Cascade.Examples.SuppliedOrganization — the higraph evaluator as an instance, on worked cases

Two worked organization cases of `Cascade.Examples.Inference`, answered three ways that are proved
to agree: by the higraph evaluator `Cascade.Reference.run`, by the supplier-generic evaluator at the
organization's decider (`Organization.Supplier.run_eq`), and by the evaluator over the incidence
table of the organization's supplier at the question's relevant keys and candidate bearers — a
table with no higraph in it (`Organization.Supplier.runTable_tabulate`).

| case | the three evaluators agree on |
|---|---|
| `testimony_three_ways` | the strict testimony question (`Inference.testimony_run`): determined `yes` |
| `disjunction_three_ways` | "below Gas or below Electric?" (`Inference.disjunction_run`): determined `yes` |
-/

namespace Cascade.Examples.SuppliedOrganization
open Cascade Cascade.Reference Cascade.Examples.Inference Organization.Supplier

/-- The incidence table of the heater organization for the disjunction question. -/
def heaterTable : AtomTable := tabulate Idisj.org (relevantKeys Idisj.toA qGE) Idisj.toA.candBearers

/-- The incidence table of the testimony organization for the testimony question. -/
def testimonyTable : AtomTable :=
  tabulate (Itest .strict).org (relevantKeys (Itest .strict).toA qT) (Itest .strict).toA.candBearers

theorem testimony_three_ways :
    Reference.run (Itest .strict) (.polar qT) none = .verdict (.determined .yes) ∧
      Supplied.run (Itest .strict).toA (Itest .strict).org.decider (.polar qT) none =
        .verdict (.determined .yes) ∧
      Supplied.runTable (Itest .strict).toA testimonyTable (.polar qT) none =
        .verdict (.determined .yes) := by
  have h := testimony_run.2.2
  refine ⟨h, ?_, ?_⟩
  · rw [← run_eq _ qT none (by decide) (by decide)]; exact h
  · rw [testimonyTable, runTable_tabulate _ _ (by decide) (by decide)]; exact h

theorem disjunction_three_ways :
    Reference.run Idisj (.polar qGE) none = .verdict (.determined .yes) ∧
      Supplied.run Idisj.toA Idisj.org.decider (.polar qGE) none = .verdict (.determined .yes) ∧
      Supplied.runTable Idisj.toA heaterTable (.polar qGE) none = .verdict (.determined .yes) := by
  have h := disjunction_run.1
  refine ⟨h, ?_, ?_⟩
  · rw [← run_eq _ qGE none (by decide) (by decide)]; exact h
  · rw [heaterTable, runTable_tabulate _ _ (by decide) (by decide)]; exact h

-- The heater's incidence table: bearer 0 is a constituent of whole 3 (Gas), bearer 1 of whole 4
-- (Electric).
#guard heaterTable == ⟨11, [(.constituent 3, 0), (.constituent 4, 1)]⟩

#guard Supplied.runTable Idisj.toA heaterTable (.polar qGE) none == .verdict (.determined .yes)

end Cascade.Examples.SuppliedOrganization
