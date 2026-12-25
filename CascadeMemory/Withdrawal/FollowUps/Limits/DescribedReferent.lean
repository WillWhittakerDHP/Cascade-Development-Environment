import CascadeMemory.Withdrawal.FollowUps.Referent

/-!
# A referent given by a description

`Referent.referent_yes_iff` reads the follow-up's Yes as the warrant of a referent `f a` that is the same in every
situation.  When the referent varies with the situation, the follow-up can be Yes with no referent warranted, so its
verdict is not the status of any one referent.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Limits

open _root_.Organization.Incidence FollowUps.Referent

theorem described_referent_yes_without_warrant :
    ∃ (R : Bool → Bool → Prop) (g : Bool → Bool),
      (verdict (fun m => R m (g m)) Set.univ).1 ∧ up R Set.univ = ∅ :=
  ⟨Eq, id, fun _ _ => rfl, Set.eq_empty_iff_forall_notMem.2 fun b h =>
    Bool.not_ne_self b (h (Set.mem_univ (!b)))⟩

end Cascade.Withdrawal.FollowUps.Limits
