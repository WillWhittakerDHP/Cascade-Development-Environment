import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert

/-!
# Admitting and withdrawing named items of a finite set

An operation admits (accepts) an item or withdraws it, and a list of operations is run from left to right.  The items
are the admitted grounds of a history record in `Histories/Records/Retention.lean` and the active reports of a boundary
in `Withdrawal/Partners/BoundaryEdits.lean`.
-/

namespace Cascade.Withdrawal.Ledgers.Operations

/-- Admit (accept) or withdraw a named item: a ground, a report. -/
inductive Op (α : Type*)
  | admit (a : α)
  | withdraw (a : α)

/-- The item an operation names. -/
def Op.ground {α : Type*} : Op α → α
  | .admit a => a
  | .withdraw a => a

/-- Admitting inserts the item, withdrawing erases it. -/
def Op.apply {α : Type*} [DecidableEq α] : Op α → Finset α → Finset α
  | .admit a, F => insert a F
  | .withdraw a, F => F.erase a

/-- Run a sequence of admissions and withdrawals on the current set. -/
def run {α : Type*} [DecidableEq α] (ops : List (Op α)) (F : Finset α) : Finset α :=
  ops.foldl (fun F o => o.apply F) F

end Cascade.Withdrawal.Ledgers.Operations
