import CascadeMemory.State.Present.FourAccounts
import Cascade.Support

/-!
# A determination that rests on a persistence law

The record "connected at stages `0` and `2`" excludes "not connected at stage `1`" together with the law that the
socket is unchanged, and not without it.  So the law is an essential premise (`law_essential`): every support of the
determination contains it (`Cascade.Support.Essential.mem_support`), and withdrawing it reopens the
question (`unobserved_between_open`).
-/

set_option autoImplicit false

namespace Cascade.State.Present.Accounts

open Cascade.Answer Cascade.Family Cascade.Support

/-- The two premises about the interval: the persistence law (`true`) and the record of its ends (`false`). -/
def intervalPremise (law : Bool) (w : Accounts.World) : Prop := if law then w ∈ keptByLaw else openAtEnds w

theorem law_essential : Essential Set.univ intervalPremise (connects 1) {false} Set.univ true := by
  refine ⟨trivial, fun w hw h => ?_, fun h => ?_⟩
  · have := constant_by_law_determined.2 w ⟨hw.2 true trivial, hw.2 false trivial⟩
    simp_all
  · obtain ⟨w, ⟨-, hw⟩, w', ⟨-, hw'⟩, hne⟩ := unobserved_between_open
    have k (w) (hw : openAtEnds w) := h w ⟨trivial, by rintro (_ | _) hb; exacts [hw, absurd rfl hb.2]⟩
    have := k w hw; have := k w' hw'; simp_all

end Cascade.State.Present.Accounts
