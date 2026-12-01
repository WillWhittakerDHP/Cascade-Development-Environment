import BookI.Families

/-! A client of the family algebra alone: no organization, no procedure in scope. -/

open Cascade

/-- Restricting a family twice, in either order, gives one answer field. -/
example {M A : Type} (Γ : Set M) (P Q : M → Prop) (q : M → A) :
    Cascade.Answer.Field (Cascade.Family.restrict (Cascade.Family.restrict Γ P) Q) q =
      Cascade.Answer.Field (Cascade.Family.restrict (Cascade.Family.restrict Γ Q) P) q := by
  rw [Cascade.Family.restrict_comm]

#check @Cascade.Answer.Field.trichotomy
#check @Cascade.Family.restrict_field_sub
#check @Cascade.Family.pair_field_sub
#check @Cascade.Answer.Readings.Space.invariant_iff
-- the answering entry is not imported:
#check_failure Cascade.ask
#check_failure Cascade.fsem
