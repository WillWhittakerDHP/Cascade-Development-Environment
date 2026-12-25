import CascadeMemory.Form.Glue.ChangedChecks

/-!
# Checks and stored summaries

Resolution is not read from the four interface summaries: one whole-level observation changes it and leaves them equal.
It then changes the answer to one question and not to another (`resolution_changes_alone`), so the premises of
`Form.Pres.ask_glue_reuse` are not necessary. Nor is an unchanged glued base and offset necessary for a stored bottom
summary to stay valid (`bottom_summary_unchanged`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.CheckLocality

open _root_.Form _root_.Form.Pres _root_.Form.GlueDemo ChangedChecks

set_option maxRecDepth 8000 in
theorem resolution_changes_alone : summaries Ps Qr = summaries Ps' Qr ∧ Gs.knownOK = Gs'.knownOK ∧
    Gs.resolved = true ∧ Gs'.resolved = false ∧ Gs.ask [0] [2] 1 ≠ Gs'.ask [0] [2] 1 ∧
    Gs.ask [2] [0] 1 = .determined false ∧ Gs'.ask [2] [0] 1 = .determined false := by decide

theorem bottom_summary_unchanged : botPart F1 G1.base D.known.length ≠ botPart F1 (G1.base + 7) (D.known.length + 3) ∧
    summ (botPart F1 G1.base D.known.length) C 5 =
      summ (botPart F1 (G1.base + 7) (D.known.length + 3)) C 5 := by decide

end Cascade.Form.Glue.CheckLocality
