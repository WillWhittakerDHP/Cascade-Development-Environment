import CascadeMemory.Reference.Presentations.DependentCarrier

/-!
# What remains of an answer when its meaning is withdrawn

When the meaning of a question at an organization is withdrawn (`IQ.withdraw`), the question in force does not depend on
the meaning that was withdrawn (`withdraw_supply`), and a report of an answer, accepted conditionally (`acceptIf`) under
the question in force, excludes no case of that organization, whatever answer it gives (`acceptIf_withdraw`).
For a valve known to be closed (`earlier_answer_not_present`), "is it open?" has the answer no and "is it closed?" the
answer yes.  After withdrawal the two questions are equal and have one field; acceptance of the report "no" under the
question as it was before withdrawal keeps the family for the first and empties it for the second.
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.DependentCarrier
open Cascade.Answer Cascade.Family

section
variable {P : Pres} {A : Type} [DecidableEq P.O]

/-- Withdraw the meaning at one organization. -/
def IQ.withdraw (q : IQ P A) (o : P.O) : IQ P A :=
  ⟨fun o' => if o' = o then none else q.interp o'⟩

theorem IQ.withdraw_supply (q : IQ P A) (o : P.O) (f : P.Cfg o → Option A) :
    (q.supply o f).withdraw o = q.withdraw o := by
  simp only [IQ.withdraw, IQ.supply, IQ.mk.injEq]
  funext o'
  by_cases h : o' = o <;> simp [h]

theorem acceptIf_withdraw {Γ : Set P.Case} {o : P.O} (h : ∀ x ∈ Γ, x.1 = o) (q : IQ P A) (a : A) :
    acceptIf Γ (q.withdraw o) a = Γ :=
  Set.ext fun x => ⟨And.left, fun hx => ⟨hx, .inr ((IQ.eval_uninterpreted_iff _ x).2 (if_pos (h x hx)))⟩⟩

end

/-- "Is it closed?", asked of valves. -/
def isShut : IQ vpPres Bool := isOpen.supply VP.valve fun f => some (!f ())

theorem earlier_answer_not_present :
    let Γ : Set vpPres.Case := {valveCase false}
    Field Γ isOpen.eval = {.value false} ∧ Field Γ isShut.eval = {.value true} ∧
      isOpen.withdraw VP.valve = isShut.withdraw VP.valve ∧
      Field Γ (isOpen.withdraw VP.valve).eval = {.uninterpreted} ∧
      (∀ a, acceptIf Γ (isOpen.withdraw VP.valve) a = Γ) ∧
      acceptIf Γ isOpen false = Γ ∧ acceptIf Γ isShut false = ∅ := by
  refine ⟨Set.image_singleton, Set.image_singleton, (isOpen.withdraw_supply VP.valve _).symm, Set.image_singleton,
    acceptIf_withdraw (by rintro _ rfl; rfl) _, ?_, ?_⟩
  · exact Set.ext fun x => ⟨And.left, by rintro rfl; exact ⟨rfl, .inl rfl⟩⟩
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨rfl, h | h⟩ <;> exact absurd h (by decide)

end Cascade.Reference.Presentations.DependentCarrier
