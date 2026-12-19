import Cascade.Answer.Which

/-!
# CE-22 reference solution (experimenter-2): an application-level `which` operation

The application builds `(I : Cascade.Input) (κ p : Cascade.Fml)` itself.  Its operation runs the
relevance closure per declared description (the `which/status` procedure, `Cascade.Answer.statusList`)
and reads the status list off with `Cascade.Answer.statusExec`.  Soundness is stated against the
library's exact contract `Cascade.Answer.WhichCorrect ⟨I, κ, p⟩`.

Imports: `Cascade.Answer.Which` only (the module that declares the contract).
-/

namespace CE22
open Cascade Cascade.Answer

/-- **The application's operation.**  `b = none`: no state allowance (total, see `appWhich_total`);
`b = some n`: allowance `n` per description, may decline with a resource reason. -/
def appWhich (I : Input) (κ p : Fml) (b : Option Nat) : RouteOut WhichStatus :=
  statusExec (statusList I κ p b)

/-- **Soundness.**  Only the input's well-formedness is needed; the scope check
`Inquiry.whichOK` (part of `validateWhich` and of the route precondition) is not used. -/
theorem appWhich_sound {I : Input} {κ p : Fml} {b : Option Nat} {st : WhichStatus}
    (hwf : I.checkWF = true) (h : appWhich I κ p b = .answer st) : WhichCorrect ⟨I, κ, p⟩ st :=
  statusExec_correct ⟨I, κ, p⟩ _ (fun _ _ hx hv => closureStatus_verdict I κ p hwf hx hv) h

/-- The library's own route theorem gives the same, with the extra scope hypothesis. -/
theorem appWhich_sound' {I : Input} {κ p : Fml} {n : Nat} {st : WhichStatus}
    (hwf : I.checkWF = true) (hw : Inquiry.whichOK I κ p = true)
    (h : appWhich I κ p (some n) = .answer st) : WhichCorrect ⟨I, κ, p⟩ st :=
  whichStatus_agree n ⟨I, κ, p⟩ st ⟨hwf, hw⟩ h

/-- `appWhich` at `some n` is the library route's procedure. -/
theorem appWhich_eq_whichExec (I : Input) (κ p : Fml) (n : Nat) :
    appWhich I κ p (some n) = whichExec n ⟨I, κ, p⟩ := rfl

/-- **Totality with no allowance.**  On a well-formed input the operation always answers, and the
answer is the semantic one. -/
theorem appWhich_total {I : Input} {κ p : Fml} (hwf : I.checkWF = true) :
    appWhich I κ p none = .answer ((List.range I.nDesc).map fun x => (x, statusSem I κ p x)) := by
  have hac : (Inquiry.withWhich I κ p).org.H.acyclicCheck = true := by
    have e : (Inquiry.withWhich I κ p).org = I.org := rfl
    rw [e]; exact checkWF_acyclic hwf
  have hv : ∀ x, closureStatus I κ p none x =
      .verdict (semanticAnswer (Inquiry.withWhich I κ p) (Inquiry.whichQ I x)) :=
    fun x => Inquiry.closureRun_complete _ _ hac
  have hnone : firstStop (statusList I κ p none) = none := by
    unfold firstStop statusList
    rw [List.find?_eq_none]
    intro e he
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
    simp [hv, Inquiry.isVerdict]
  have hans : ∃ st, appWhich I κ p none = .answer st := by
    unfold appWhich statusExec; rw [hnone]; exact ⟨_, rfl⟩
  obtain ⟨st, hst⟩ := hans
  rw [hst, appWhich_sound hwf hst]

end CE22
