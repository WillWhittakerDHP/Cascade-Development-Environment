import CascadeMemory.Answer.Field.Repricing.CheapestExplanations

/-!
# A cost common to all answers

Adding one finite amount to the least cost of every answer, at the given prices, leaves the field there unchanged, so
accounts whose least costs differ by an amount common to all answers, which may vary with the prices, have the same
field at all prices.
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing.Field

theorem F_eq_of_common_shift {ι E E' α : Type*} [Fintype E] [Fintype E'] [DecidableEq α]
    {P : Repricing.Field ι E α} {P' : Repricing.Field ι E' α} {w : ι → ℕ∞} {k : ℕ∞} (hk : k ≠ ⊤)
    (h : ∀ x, P'.M w x = P.M w x + k) : P'.F w = P.F w := by
  ext x
  rw [mem_F_iff, mem_F_iff]
  simp only [h]
  exact and_congr (WithTop.add_lt_top.trans (and_iff_left hk.lt_top))
    (forall_congr' fun _ => WithTop.add_le_add_iff_right hk)

end Cascade.Answer.Field.Repricing.Field
