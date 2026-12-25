import CascadeMemory.Inquiry.Acceptance.Revocation

/-!
# What revocation restores

Revoking a sufficient grant makes the pairs of reading and duty incomparable with those before exactly when a reading
establishes the breach (`incomparable_iff_disappears`).  Revocation is one more event: the grant and what was done in
reliance on it stay in the history, and whether the duty returns to work closed up meanwhile depends on the rule by
which the history is read (`owed_after_revocation`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

open Set Revocation

theorem incomparable_iff_disappears {α ρ : Type*} (r : α → ρ) (J D K : Set α) (h : J ∩ D ⊆ K) :
    ¬ P1 r J D K ⊆ P0 r J D ∧ ¬ P0 r J D ⊆ P1 r J D K ↔ Disappears (P1 r J D K) (P0 r J D) := by
  rw [← disappears_iff_not_subset, and_iff_left_iff_imp, disappears_iff r J D K h, P1_eq r J D K h]
  rintro ⟨_, ⟨c, hc, rfl⟩, hall⟩ hs
  exact (eq_False_iff _).1 (hs ⟨c, hc, rfl⟩ : _ ∧ (c ∈ D) = False).2 (hall c hc rfl)

/-- What happens to the grant for one work: it is given, the work is closed up in reliance on it, it is revoked. -/
inductive GrantEvent
  | grant
  | closeUp
  | revoke

open GrantEvent

/-- The grant is in force after the events, latest first. -/
def Standing : List GrantEvent → Prop
  | [] => False
  | grant :: _ => True
  | closeUp :: h => Standing h
  | revoke :: _ => False

/-- The work was closed up while the grant was in force. -/
def ClosedInReliance : List GrantEvent → Prop
  | [] => False
  | closeUp :: h => Standing h ∨ ClosedInReliance h
  | _ :: h => ClosedInReliance h

theorem owed_after_revocation {α : Type*} (D : Set α) (h : α → List GrantEvent) (c : α) :
    (owed D {c | Standing (revoke :: h c)} c ↔ c ∈ D) ∧
    (owed D {c | Standing (revoke :: h c) ∨ ClosedInReliance (revoke :: h c)} c ↔
      c ∈ D ∧ ¬ ClosedInReliance (h c)) := by
  simp [owed, Standing, ClosedInReliance]

end Cascade.Inquiry.Acceptance
