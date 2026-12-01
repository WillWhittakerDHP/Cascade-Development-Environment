import Cascade.Answer.Supplied
import Cascade.Examples.Supplied

/-!
# Cascade.Examples.SuppliedRoute — what the supplied setting refuses at validation

A family of suppliers that fails admission, a malformed input, an unsupplied law and undeclared
vocabulary are refused before any search, each with its own reason; a contradictory interval is among the
malformed families because it supplies no meaning, although its family of suppliers is empty.  The
answered cases of an empty listed family and an inconsistent constraint are
`Cascade.Examples.Supplied.empty_answered`.
-/

namespace Cascade.Examples.SuppliedRoute
open Cascade Cascade.Reference Cascade.Supplied Cascade.Answer Cascade.Examples.Supplied

theorem refusals :
    -- a table with an undeclared whole is refused as malformed, at admission and by the evaluator
    (∃ s, validateSupplied ⟨Ione, .fixed Tbad, qExt⟩ = some (.malformed s)) ∧
    (∃ s, runTable Ione Tbad (.polar qExt) none = .unsupported (.malformed s)) ∧
    -- a contradictory interval is refused, although its family of suppliers is empty
    (∃ s, validateSupplied ⟨Ione, .interval Vcontra, qExt⟩ = some (.malformed s)) ∧
    -- members declaring other wholes are refused
    (∃ s, validateSupplied ⟨Ione, Fmismatch, qExt⟩ = some (.malformed s)) ∧
    -- an unsupplied law is a missing meaning; an undeclared whole is out of scope
    (∃ s, validateSupplied ⟨Ione, .fixed Told, qLaw⟩ = some (.missingMeaning s)) ∧
    (∃ s, validateSupplied ⟨Ione, .fixed Told, qFar⟩ = some (.outOfScope s)) :=
  ⟨validateSupplied_malformed _ (refusedF _ (by decide)),
    runTable_malformed _ _ _ _ (fun h => absurd ((Tbad.problems_eq_nil_iff).2 h) (by decide)),
    validateSupplied_malformed _ (refusedF _ (by decide)),
    validateSupplied_malformed _ (refusedF _ (by decide)),
    validateSupplied_missingMeaning _ (admittedF _ rfl) (by decide) (by decide),
    validateSupplied_outOfScope _ (admittedF _ rfl) (by decide) (by decide) (by decide)⟩

end Cascade.Examples.SuppliedRoute
