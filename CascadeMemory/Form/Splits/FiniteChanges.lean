import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Set.Finite.Basic

/-!
# Changing finitely many entries one at a time

Two families that differ in finitely many entries are joined by single changes.  If a reflexive and transitive relation
holds between the values of `Q` before and after each of these, it holds between the values at the two families
(`rel_of_update`).  For equality: if no change of an entry from its first value to its second changes `Q`, then `Q`
takes the same value at both (`eq_of_finite_ne`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

variable {J O : Type*} [DecidableEq J] {Y : J → Type*} {Q : (∀ j, Y j) → O} {y y' : ∀ j, Y j}

theorem rel_of_update (R : O → O → Prop) (hr : ∀ o, R o o) (ht : ∀ a b c, R a b → R b c → R a c)
    (hf : {j | y j ≠ y' j}.Finite) (h : ∀ (s : Finset J), ∀ j ∉ s,
      R (Q (s.piecewise y' y)) (Q (Function.update (s.piecewise y' y) j (y' j)))) : R (Q y) (Q y') := by
  suffices ∀ s : Finset J, R (Q y) (Q (s.piecewise y' y)) by
    convert this hf.toFinset using 2
    ext j; by_cases hj : y j = y' j <;> simp [Finset.piecewise, hj]
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hr _
  | insert j s hj ih => exact Finset.piecewise_insert s y' y j ▸ ht _ _ _ ih (h s j hj)

theorem eq_of_finite_ne (hf : {j | y j ≠ y' j}.Finite)
    (h : ∀ j z, Q (Function.update z j (y j)) = Q (Function.update z j (y' j))) : Q y = Q y' :=
  rel_of_update Eq (fun _ => rfl) (fun _ _ _ => Eq.trans) hf fun s j hj => by
    rw [← h, Function.update_eq_self_iff.2 (by simp [hj])]

end Cascade.Form.Splits.ProfileTrees
