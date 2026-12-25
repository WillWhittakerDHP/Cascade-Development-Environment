import CascadeMemory.Withdrawal.FollowUps.ReplyEvidence

/-!
# Withdrawal when the reply is evidence

In the two-valve model no selection rule leaves both replies possible on the full catalogue (`valve_selection_empties`);
the follow-up of a reply that is never given there is Yes and No at once.  Under a legal rule a reply never loses its
warrant on its own cell, but both replies can stay warranted while one follow-up goes from Yes to open: in
`kept_reply_opened_followup` the rule gives the first coordinate as reply, and the one premise states the second.
Interchangeability with and without the selection evidence are independent (`interch_not_evidenceInterch`,
`evidenceInterch_not_interch`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Limits.ReplyEvidence

open _root_.Organization.Incidence Cascade.Support FollowUps.Referent

theorem valve_selection_empties (o : Examples.Valve.St → Examples.Valve.Side) :
    ∃ a, fam {m | o m = a} Examples.Valve.prem Set.univ = ∅ := by
  refine ⟨Examples.Valve.other (o .both), Set.eq_empty_iff_forall_notMem.2 fun m hm => ?_⟩
  have hL := hm.2 .tL trivial
  have hR := hm.2 .tR trivial
  have ho : o m = _ := hm.1
  cases m
  · simp [Examples.Valve.prem, Examples.Valve.R] at hR
  · simp [Examples.Valve.prem, Examples.Valve.R] at hL
  · revert ho; cases o .both <;> simp [Examples.Valve.other]

theorem kept_reply_opened_followup :
    let R : Bool × Bool → Bool → Prop := fun m a => m.1 = a
    let Q : Bool → Bool × Bool → Prop := fun a m => a = true ∨ m.2 = true
    let Γ : Bool → Set Unit → Set (Bool × Bool) := fun a S => fam {m | m.1 = a} (fun _ m => m.2 = true) S
    (∀ a S, a ∈ up R (Γ a S)) ∧ (∀ a, verdict (Q a) (Γ a Set.univ) = (True, False)) ∧
      verdict (Q true) (Γ true ∅) = (True, False) ∧ verdict (Q false) (Γ false ∅) = (False, False) := by
  refine ⟨fun a S m hm => hm.1, ?_, ?_, ?_⟩ <;> simp [verdict, fam]

theorem interch_not_evidenceInterch :
    ∃ (o : Bool → Bool) (Q : Bool → Bool → Prop) (prem : Empty → Bool → Prop),
      Interch Set.univ prem Set.univ Q true false ∧
        ¬ EvidenceInterch (fun a => {m | o m = a}) prem Set.univ Q true false :=
  ⟨id, fun _ m => m = true, nofun, fun _ _ => rfl, fun h => by
    simpa [verdict, fam] using h ∅ (Set.empty_subset _)⟩

theorem evidenceInterch_not_interch :
    ∃ (o : Bool → Bool) (Q : Bool → Bool → Prop) (prem : Empty → Bool → Prop),
      EvidenceInterch (fun a => {m | o m = a}) prem Set.univ Q true false ∧
        ¬ Interch Set.univ prem Set.univ Q true false :=
  ⟨id, fun a m => a = true → m = true, nofun, fun S _ => by simp [verdict, fam], fun h => by
    simpa [verdict, fam] using h ∅ (Set.empty_subset _)⟩

end Cascade.Withdrawal.FollowUps.Limits.ReplyEvidence
