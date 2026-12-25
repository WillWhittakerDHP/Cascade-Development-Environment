import CascadeMemory.Histories.Edits.EditTargets

/-!
# Entries recorded without standing

A test that was blocked, was indecisive or whose capture failed is recorded, in a history, as an entry with a content of
its own and no admitted occurrence (`Ev.infer`).  If nothing justifies the entry, the family is unchanged (`fam_infer`),
as if the test had not been performed.  An entry asserted and then withdrawn is in the same state
(`step_assert_withdraw`).  A negative result is recorded as an admitted occurrence, whose content can exclude cases.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

variable {M E C A : Type} [DecidableEq E]

theorem step_assert_withdraw (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) (e : E) (c : C)
    (L : C → M → Prop) :
    step (A := A) S pol (step (A := A) S pol s (.assert e c L)) (.withdraw e) =
      step (A := A) S pol s (.infer e c L) := by
  simp [step]

theorem fam_infer (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) {e : E} (he : ¬ In S (env s) e) (c : C)
    (L : C → M → Prop) : fam S (step (A := A) S pol s (.infer e c L)) = fam S s := by
  ext m
  refine and_congr_right fun _ => forall₂_congr fun t (ht : In S (env s) t) => ?_
  have hte : t ≠ e := fun h => he (h ▸ ht)
  simp [Edits.cond, step, hte]

end Cascade.Histories.Edits
