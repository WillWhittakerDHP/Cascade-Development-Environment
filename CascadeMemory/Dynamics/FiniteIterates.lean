import Mathlib.Data.Fintype.Card
import Mathlib.Order.Iterate

/-!
# Monotone chains of iterates on a finite type

If the sets `F^[n] S` of elements of a finite type increase with `n`, they are constant from the cardinality of the
type on (`iterate_eq_of_card_le`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FiniteIterates

theorem iterate_eq_of_card_le {V : Type*} [Fintype V] {F : Finset V → Finset V} {S : Finset V}
    (h : Monotone fun n => F^[n] S) {m : ℕ} (hm : Fintype.card V ≤ m) : F^[m] S = F^[Fintype.card V] S := by
  refine (Finset.eq_of_subset_of_card_le (h hm) (Nat.stabilises_of_monotone (f := fun n => (F^[n] S).card)
    (fun _ _ e => Finset.card_le_card (h e)) (fun _ => Finset.card_le_univ _) (fun n hn => ?_) hm).le).symm
  have e := Finset.eq_of_subset_of_card_le (h n.le_succ) hn.ge
  simp only [Function.iterate_succ_apply'] at e ⊢
  rw [← e, ← e]

end Cascade.Dynamics.FiniteIterates
