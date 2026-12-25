import CascadeMemory.Withdrawal.FollowUps.Referent

/-!
# Replies that are also evidence

When replies are given by a known selection rule `o`, reply `a` also restricts the family to the situations where
`o m = a`; `EvidenceInterch` is interchangeability for such replies.  The restriction keeps every Yes and every No,
since it only removes situations, and it gains a Yes exactly when some situation is against it and all of those give
another reply (`yes_gained_by_selection_iff`).  Under a legal rule (`o m` is acceptable at `m`) the reply stays
warranted on its own cell whatever is withdrawn
(`Cascade.Histories.Edits.Examples.MissingA4.selected_sub_compatible`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Referent

open Cascade.Support

variable {M A P : Type}

theorem yes_gained_by_selection_iff (base : Set M) (prem : P → M → Prop) (S : Set P) (φ : M → Prop)
    (o : M → A) (a : A) :
    (verdict φ (fam {m ∈ base | o m = a} prem S)).1 ∧ ¬ (verdict φ (fam base prem S)).1 ↔
      (∃ m ∈ fam base prem S, ¬ φ m) ∧ ∀ m ∈ fam base prem S, ¬ φ m → o m ≠ a := by
  simp only [verdict, fam, Set.mem_ofPred_eq]
  grind

end Cascade.Withdrawal.FollowUps.Referent
