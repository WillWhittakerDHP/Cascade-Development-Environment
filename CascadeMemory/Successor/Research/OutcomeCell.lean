import Mathlib.Data.Set.Defs

/-!
# The cell of an observation at an outcome

`cell Γ u o` is the set of cases of `Γ` at which `u` reads `o`; it is empty when `o` is not realized on
`Γ`.  `Research/B006/ExperimentOrder.lean` states its issue order of experiments through these cells and
`Research/A005/SchemaResidual.lean` its relative completion; the definition is here so that the second
does not import the first.  Nothing here is adopted.
-/

namespace B006.ExperimentOrder

variable {M O₁ : Type}

/-- The cell of `u` at outcome `o` on `Γ` (possibly empty, when `o` is unrealized on `Γ`). -/
def cell (Γ : Set M) (u : M → O₁) (o : O₁) : Set M := {m | m ∈ Γ ∧ u m = o}

end B006.ExperimentOrder
