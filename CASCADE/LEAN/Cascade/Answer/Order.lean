import Cascade.Answer.Contract

/-!
# Cascade.Answer.Order — the order of routes does not decide whether a question is answered

The dispatcher tries registered routes in order and returns the first answer.  Which route answers
depends on the order; whether some route answers does not: the dispatcher answers exactly when some
registered route passes its class test and answers (`tryRoutes_answered_iff`), so permuting the
registry never turns an answer into a refusal or back (`dispatch_answered_perm`).  Changing the
registry itself can.
-/

namespace Cascade.Answer

variable {ι Q α : Type} {C : Q → α → Prop}

/-- **The fall-through answers exactly when some route answers.** -/
theorem tryRoutes_answered_iff (q : Q) :
    ∀ (rs : List (Route ι Q α C)) (t : List (ι × Decline)),
      (∃ a n, tryRoutes q rs t = .answered a n) ↔
        ∃ r ∈ rs, r.cls q = true ∧ ∃ a, r.exec q = .answer a
  | [], t => by simp [tryRoutes]
  | r :: rs, t => by
    have ih := fun t' => tryRoutes_answered_iff q rs t'
    unfold tryRoutes
    by_cases hc : r.cls q = true
    · simp only [hc, ↓reduceIte]
      cases he : r.exec q with
      | answer a => simp [he, hc]
      | decline d =>
        simp only [ih, List.mem_cons, exists_eq_or_imp, hc, he, true_and]
        constructor
        · intro h; exact Or.inr h
        · rintro (⟨a, ha⟩ | h)
          · cases ha
          · exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, exists_eq_or_imp, false_and, false_or]

/-- **Whether the dispatcher answers does not depend on the order of the registry.** -/
theorem dispatch_answered_perm (v : Q → Option Decline) {rs rs' : List (Route ι Q α C)}
    (hp : rs.Perm rs') (q : Q) :
    (∃ a n, dispatch v rs q = .answered a n) ↔ (∃ a n, dispatch v rs' q = .answered a n) := by
  unfold dispatch
  cases v q with
  | some d => simp
  | none =>
    simp only [tryRoutes_answered_iff]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hp.subset hr, h⟩, fun ⟨r, hr, h⟩ => ⟨r, hp.symm.subset hr, h⟩⟩

end Cascade.Answer
