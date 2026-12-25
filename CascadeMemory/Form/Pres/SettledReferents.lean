import Form.Ops.Revise
import Form.LeafClaim

/-!
# Establishing and normalizing are settling

Establishing a referent settles that one (`establish_eq_settle`), and normalizing a presentation settles the unsettled
referents that its links already entail (`normalize_eq_settle`).  So what is proved of the completions of a settled
presentation holds of both.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres.SettledReferents

open _root_.Form _root_.Form.Pres _root_.Form.LeafClaim

theorem establish_eq_settle (P : Pres) (x : ℕ) : P.establish x = P.settle [x] := by
  simp [establish, settle, bne, beq_eq_decide]

theorem normalize_eq_settle (P : Pres) : P.normalize = P.settle (P.unsettled.filter P.entailedB) := by
  simp only [normalize, settle, Pres.mk.injEq, true_and, and_true]
  exact List.filter_congr fun x hx => by simp [hx]

end Cascade.Form.Pres.SettledReferents
