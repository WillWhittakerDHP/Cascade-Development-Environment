import Cascade.Reference.Evaluator
import Cascade.Examples.Supplied
import B1A01.Refusal

/-!
# B1-A01 · A constraint calling an unsupplied law: the semantics certifies inconsistency

Companion to `B1A01/Refusal.lean`.  If a *constraint* calls a law that has not been supplied, the
semantics reads the call as `False`, so the constraint fails in every interpretation: the family is
empty and every question receives *no admissible situation*.  Book I §1.2 and §2.1 make "no
admissible situation" mean that the input is inconsistent.  Here it is produced by a convention
alone.  The procedure refuses the input as malformed (`checkWF`).  The decider is the companion's
`B1A01.Refusal.D0` (no wholes, every structural test false).
-/

namespace B1A01.RefusalConstraint
open Cascade Cascade.Reference
open B1A01.Refusal (D0)

/-- One description (candidates `[bearer 0]`), a constraint that calls law 0, and no laws. -/
def I2 : InputA := ⟨1, [[some 0]], [], [], [.law 0 []], []⟩

theorem no_admissible_I2 (A : Atoms) (W : World) : ¬ AdmissibleA A I2 W := by
  intro h
  have := h.cons (.law 0 []) (by simp [I2])
  simp [fsemA, I2] at this

/-- **Semantics**: every question over `I2` is *no admissible situation*. -/
theorem semantic_unsupplied_constraint (A : Atoms) (q : Question) :
    semanticAnswerA A I2 q = .noAdmissible := by
  rw [Examples.Supplied.verdict_of ⟨false, false, false⟩ (fun a => by
    constructor
    · intro h; cases a <;> exact absurd h (by decide)
    · rintro ⟨W, hW, _⟩; exact absurd hW (no_admissible_I2 A W))]
  rfl

/-- **Procedure**: the input is refused as malformed. -/
theorem run_unsupplied_constraint (q : Question) :
    ∃ s, Supplied.run I2 D0 (.polar q) none = .unsupported (.malformed s) :=
  Supplied.run_malformed_reason _ _ _ _ (by decide)

end B1A01.RefusalConstraint
