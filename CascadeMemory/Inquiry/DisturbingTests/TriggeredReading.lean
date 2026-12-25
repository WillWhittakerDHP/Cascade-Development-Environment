import CascadeMemory.Dynamics.FutureEquivalence.Exchange
import CascadeMemory.Inquiry.DisturbingTests.ClearingReads

/-!
# When the first report chooses the clearing read

The state joins a ledger of reports, the state of the pumps, and the one reading, pending until the first report
arrives.  That report `x` causes the read of pump `c x`, which clears both flags; every report also updates the ledger.
Any two reports exchange at every state, up to future equivalence, exactly if they do so in the ledger and all reports
choose the same pump (`exchangeOn_jointStep_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.ClearingReads

open Dynamics.FutureEquivalence.Exchange (ExchangeOn)
open Withdrawal.Ledgers.EntryLedger (runOps Fut)

variable {L X α : Type*}

/-- The pumps and the reading after report `x`.  With `none` the reading is still pending. -/
def trigger (c : X → Pump) : St × Option Rec → X → St × Option Rec
  | (s, none), x => (eff (c x) s, some (record (c x) s))
  | (s, some r), _ => (s, some r)

/-- One report's effect on the ledger, the pumps and the pending reading together. -/
def jointStep (l : L → X → L) (c : X → Pump) (s : L × St × Option Rec) (x : X) : L × St × Option Rec :=
  (l s.1 x, trigger c s.2 x)

theorem exchangeOn_jointStep_iff [Nonempty L] (l : L → X → L) (d : L → α) (c : X → Pump) :
    ExchangeOn (jointStep l c) (Prod.map d id) Set.univ Set.univ ↔
      ExchangeOn l d Set.univ Set.univ ∧ ∀ x y, c x = c y := by
  have run : ∀ (w : List X) s, runOps (jointStep l c) s w = (runOps l s.1 w, runOps (trigger c) s.2 w) := fun w => by
    induction w with
    | nil => exact fun _ => rfl
    | cons x w ih => exact fun s => ih _
  constructor
  · intro h
    refine ⟨fun a _ x _ y _ w hw => ?_, fun x y => ?_⟩
    · have := h (a, (false, false), none) trivial x trivial y trivial w hw
      simp only [run] at this
      exact congrArg Prod.fst this
    · have := h (Classical.arbitrary L, (false, false), none) trivial x trivial y trivial [] (by simp)
      exact congrArg Prod.fst (Option.some.inj (congrArg (·.2.2) this))
  · rintro ⟨hl, hc⟩ ⟨a, s, r⟩ _ x _ y _ w hw
    have e : trigger c (trigger c (s, r) x) y = trigger c (trigger c (s, r) y) x := by
      cases r <;> simp [trigger, hc x y]
    simp only [run]
    exact Prod.ext (hl a trivial x trivial y trivial w hw) (congrArg (runOps (trigger c) · w) e)

end Cascade.Inquiry.DisturbingTests.ClearingReads
