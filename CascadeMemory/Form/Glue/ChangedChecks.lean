import Form.GlueDemo

/-!
# Equal summaries and a changed check

A glued answer is computed from four local summaries and from the checks of the glued presentation. The summaries can
all stay the same while a new observation in one piece (`observation_empties`), or a new partner for an unchanged piece
(`partner_empties`), leaves no admissible situation.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.ChangedChecks

open _root_.Form _root_.Form.Pres _root_.Form.GlueDemo

/-- The four summaries of `P.glue Q` at the cut points `Cr` and bound `1`. -/
def summaries (P Q : Pres) : List (List (ℕ × ℕ × ℕ)) :=
  [summ (localTop P) Cr 1, summ (localTop Q) Cr 1, summ (botPart P (P.glue Q).base 0) Cr 1,
    summ (botPart Q (P.glue Q).base P.known.length) Cr 1]

theorem observation_empties : summaries Pr Qr = summaries (Pr.observeAbsent (1, 1)) Qr ∧
    (Pr.glue Qr).ask [0] [2] 1 = .determined true ∧
    ((Pr.observeAbsent (1, 1)).glue Qr).ask [0] [2] 1 = .noAdmissible := by decide

theorem partner_empties : summaries Qr Pr = summaries Qr Pr' ∧
    (Qr.glue Pr).ask [0] [2] 1 = .determined true ∧ (Qr.glue Pr').ask [0] [2] 1 = .noAdmissible := by decide

end Cascade.Form.Glue.ChangedChecks
