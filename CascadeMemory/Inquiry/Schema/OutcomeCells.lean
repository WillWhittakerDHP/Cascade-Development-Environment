import Mathlib.Data.Set.Defs

/-!
# The cell of an observation at an outcome

`cell Γ u o` is the set of cases of `Γ` at which `u` reads `o`.
-/

namespace Cascade.Inquiry.Schema.OutcomeCells

variable {M O₁ : Type}

/-- The cell of `u` at outcome `o` on `Γ`, empty when `o` is not realized on `Γ`. -/
def cell (Γ : Set M) (u : M → O₁) (o : O₁) : Set M := {m | m ∈ Γ ∧ u m = o}

end Cascade.Inquiry.Schema.OutcomeCells
