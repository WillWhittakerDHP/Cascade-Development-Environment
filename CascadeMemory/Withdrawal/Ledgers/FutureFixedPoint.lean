import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import Mathlib.Order.FixedPoints

/-!
# Future equivalence as a greatest fixed point

Future equivalence for a set of operations is the greatest fixed point of one step of refinement (`refineStep`):
equal present observations, and related states after every allowed operation (`fut_eq_gfp`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers.EntryLedger

variable {S Op O : Type*} (act : S → Op → S) (obs : S → O) (Ω : Set Op)

/-- One step of refinement: the present observations agree, and the states after each operation of `Ω` are
related by `R`. -/
def refineStep : (S → S → Prop) →o (S → S → Prop) where
  toFun R s t := obs s = obs t ∧ ∀ o ∈ Ω, R (act s o) (act t o)
  monotone' _ _ h _ _ hst := ⟨hst.1, fun o ho => h _ _ (hst.2 o ho)⟩

theorem fut_eq_gfp : Fut act obs Ω = OrderHom.gfp (refineStep act obs Ω) := by
  apply le_antisymm
  · refine OrderHom.le_gfp _ fun s t h => ⟨h [] (by simp), fun o ho w hw => ?_⟩
    exact h (o :: w) (by simpa [ho] using hw)
  · intro s t h
    have hfix := (refineStep act obs Ω).map_gfp.ge
    exact le_fut _ (fun s t h => (hfix s t h).1) (fun s t o ho h => (hfix s t h).2 o ho) h

end Cascade.Withdrawal.Ledgers.EntryLedger
