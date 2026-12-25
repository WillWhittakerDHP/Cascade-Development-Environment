import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

/-!
# Rules that are sums of one-coordinate terms

A rule on a finite nonempty product, with values in a commutative group, is a sum of terms that each read one coordinate
iff the effect of changing one coordinate does not depend on the others (`exists_sum_iff`).  Over `ZMod 2` this is the
condition for a parity node.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.AdditiveRules

theorem exists_sum_iff {J G : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [AddCommGroup G] {Y : J → Type*}
    (Q : (∀ j, Y j) → G) :
    (∃ f : ∀ j, Y j → G, ∀ y, Q y = ∑ j, f j (y j)) ↔
      ∀ j a a' z z', Q (Function.update z j a) - Q (Function.update z j a') =
        Q (Function.update z' j a) - Q (Function.update z' j a') := by
  constructor
  · rintro ⟨f, hf⟩ j a a' z z'
    have key : ∀ (w : ∀ j, Y j) c, Q (Function.update w j c) = f j c + ∑ i ∈ Finset.univ.erase j, f i (w i) := by
      intro w c
      rw [hf, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    rw [key, key, key, key]; abel
  · intro h
    by_cases ne : Nonempty (∀ j, Y j)
    swap
    · exact ⟨fun _ _ => 0, fun y => (ne ⟨y⟩).elim⟩
    obtain ⟨b⟩ := ne
    have key (y) (s : Finset J) : Q (s.piecewise y b) = Q b + ∑ j ∈ s, (Q (Function.update b j (y j)) - Q b) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        have e : Function.update (s.piecewise y b) j (b j) = s.piecewise y b := by
          rw [← Finset.piecewise_eq_of_notMem s y b hj, Function.update_eq_self]
        have := h j (y j) (b j) (s.piecewise y b) b
        rw [e, Function.update_eq_self, sub_eq_iff_eq_add] at this
        rw [Finset.piecewise_insert, this, ih, Finset.sum_insert hj]; abel
    refine ⟨fun j a => (Q (Function.update b j a) - Q b) + if j = Classical.arbitrary J then Q b else 0, fun y => ?_⟩
    have := key y Finset.univ
    rw [Finset.piecewise_univ] at this
    rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
    abel

end Cascade.Form.Splits.AdditiveRules
