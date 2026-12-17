import Cascade.Relational
import Cascade.Excursion.Seal
import Cascade.Assembly

/-! RR-14 critic-1 checks.  Claims written before checking:
* M4: middle exchange for the closure triple implies the closure exchange (the "weaker" direction).
* E4: a family with no greatest member can still have an exact union for some route question
  (so "without extremal members neither combination is exact" holds only as "not exact in general").
* A5: either saturation of the triple (insRel, val, outRel) suffices for amalgamation.
* R2: a two-sided question distinguishes the two joint families of shareMsg_loses_correlation.
-/

namespace Critic.RR14
open Cascade.Relational

/-- M4: middle exchange implies the exchange into the closure target. -/
theorem me_imp_closure {α β : Type} (f : α → β) (R : α → α → Prop)
    (h : MiddleExchange (coR f (Relation.TransGen R)) f (Rco f R)) :
    ExchangeInto (coR f (Relation.TransGen R)) f (Rco f R) (push f (Relation.TransGen R)) := by
  intro x z hv
  obtain ⟨b, ⟨a, rfl, hab⟩, ⟨c, hbc, rfl⟩⟩ := h x z hv
  exact ⟨a, c, rfl, rfl, hab.tail hbc⟩

open Cascade.Excursion in
theorem one_step (σ : Nat → Fin 6 → Fin 6 → Prop) :
    RouteW (Summary Correlated.Ein σ) (· = 0) (· = 1) 1 := by
  have w : WSteps (Summary Correlated.Ein σ) (1 + 0) 0 1 :=
    WSteps.cons (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) (WSteps.nil 1)
  exact ⟨0, 1, 1, rfl, rfl, le_refl _, le_refl _, by simpa using w⟩

open Cascade.Excursion in
/-- E4: the family {σ₁, σ₂} has no greatest member, yet for the question 0 ⇝ 1 the union is exact. -/
theorem union_exact_without_top :
    (¬ ∃ σ, (σ = Correlated.σ₁ ∨ σ = Correlated.σ₂) ∧
        (∀ j x y, Correlated.σ₁ j x y → σ j x y) ∧ (∀ j x y, Correlated.σ₂ j x y → σ j x y)) ∧
      (RouteW (Summary Correlated.Ein Correlated.σu) (· = 0) (· = 1) 1 ↔
        ∃ σ ∈ ({Correlated.σ₁, Correlated.σ₂} : Set (Nat → Fin 6 → Fin 6 → Prop)),
          RouteW (Summary Correlated.Ein σ) (· = 0) (· = 1) 1) :=
  ⟨Correlated.no_top, fun _ => ⟨_, Or.inl rfl, one_step _⟩, fun _ => one_step _⟩

open Cascade.Assembly in
/-- A5: right saturation of the triple delivers amalgamation (saturations suffice). -/
theorem amalg_of_rightSat {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I)
    (h : RightSat (val S) (outRel S)) : Amalg S :=
  (amalg_iff_exchange S).2 (me_of_rightSat h)

open Cascade.Assembly in
theorem amalg_of_leftSat {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I)
    (h : LeftSat (insRel S) (val S)) : Amalg S :=
  (amalg_iff_exchange S).2 (me_of_leftSat h)

open Cascade.Assembly in
/-- R2: the two joint families give different listed verdicts for the two-sided question `id`. -/
theorem two_sided_distinguishes :
    let ys : List Bool := [false, true]
    let ιd : Bool → List Bool := fun x => [x]
    let ιa : Bool → List Bool := fun _ => [false, true]
    ¬ Cascade.Listed.Agree
      (Cascade.Listed.eval (shareJoint ys ys ιd ιd (fun _ => true) (fun _ => true)) id)
      (Cascade.Listed.eval (shareJoint ys ys ιa ιa (fun _ => true) (fun _ => true)) id) := by
  decide

end Critic.RR14
