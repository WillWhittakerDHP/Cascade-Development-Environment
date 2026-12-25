import Cascade.Reference.Evaluator
import Cascade.Examples.Supplied
import CascadeMemory.Reference.Refusal.Guards

/-!
# A constraint calling an unsupplied law makes the family empty

The semantics reads a call of an unsupplied law as `False`.  So for an input with such a call as a constraint (`I2`) no
interpretation is admissible (`no_admissible_I2`) and every question receives *no admissible situation*
(`semantic_unsupplied_constraint`).  The procedure refuses the input as malformed (`run_unsupplied_constraint`).
-/

namespace Cascade.Reference.Refusal.UnsuppliedConstraint
open Cascade Cascade.Reference
open Cascade.Reference.Refusal (D0)

/-- One description (candidates `[bearer 0]`), a constraint that calls law 0, and no laws. -/
def I2 : InputA := ⟨1, [[some 0]], [], [], [.law 0 []], []⟩

theorem no_admissible_I2 (A : Atoms) (W : World) : ¬ AdmissibleA A I2 W := by
  intro h
  have := h.cons (.law 0 []) (by simp [I2])
  simp [fsemA, I2] at this

theorem semantic_unsupplied_constraint (A : Atoms) (q : Question) :
    semanticAnswerA A I2 q = .noAdmissible := by
  rw [Examples.Supplied.verdict_of ⟨false, false, false⟩ (fun a => by
    constructor
    · intro h; cases a <;> exact absurd h (by decide)
    · rintro ⟨W, hW, _⟩; exact absurd hW (no_admissible_I2 A W))]
  rfl

theorem run_unsupplied_constraint (q : Question) :
    ∃ s, Supplied.run I2 D0 (.polar q) none = .unsupported (.malformed s) :=
  Supplied.run_malformed_reason _ _ _ _ (by decide)

end Cascade.Reference.Refusal.UnsuppliedConstraint
