import Cascade.Relational
import Mathlib.Data.Fin.VecNotation

/-!
# A path in every account, one path for all, one fine witness for all

Two accounts of steps on four vertices under one vertex map.  Each has a fine path from `0` to `3`, but no path is in
both.  Once a map merges the two middle vertices, one coarse path is in both accounts, still without a common fine
witness.  With the identity as vertex map, the first two clauses say the same of coarse paths.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.Wholes
open Cascade.Relational

theorem path_quantifiers_differ : ∃ (R : Bool → Fin 4 → Fin 4 → Prop) (f : Fin 4 → Fin 3),
    (∀ i, ∃ y, R i 0 y ∧ R i y 3) ∧ (¬ ∃ y, ∀ i, R i 0 y ∧ R i y 3) ∧
      ∃ y, ∀ i, push f (R i) (f 0) y ∧ push f (R i) y (f 3) := by
  refine ⟨fun i x y => let m := cond i 1 2; x = 0 ∧ y = m ∨ x = m ∧ y = 3, ![0, 1, 1, 2], by decide, by decide, 1, ?_⟩
  unfold push; decide

end Cascade.Organization.Correspondence.Wholes
