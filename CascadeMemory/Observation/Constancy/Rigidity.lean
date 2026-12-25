import Cascade.Observation
import Mathlib.Algebra.Group.End

/-!
# Rigidity does not decide whether a relation is determined

A supplied description determines a relation on a family when situations of the family with the same description agree
on it (`Cascade.Observation.resolves_iff_factor`).  Whether the described structure has a nontrivial automorphism is
neither sufficient nor necessary for this (`rigidity_independent`).  There a situation is a predicate `m.1` and a
relation `m.2` on two places.  When the predicate marks one place, only the identity preserves it, and the relation is
open; when it marks none, the exchange preserves it, and on the family where the relation is difference the relation is
determined.
-/

set_option autoImplicit false

namespace Cascade.Observation

theorem rigidity_independent :
    let ask : (Bool → Bool) × (Bool → Bool → Bool) → Bool := fun m => m.2 false true
    ((∀ σ : Equiv.Perm Bool, id ∘ σ = id → σ = 1) ∧ ¬ Resolves {m | m.1 = id} Prod.fst ask) ∧
      (∃ σ : Equiv.Perm Bool, (fun _ => false) ∘ σ = (fun _ => false : Bool → Bool) ∧ σ ≠ 1) ∧
        Resolves {m | m.2 = fun x y => x != y} Prod.fst ask := by
  refine ⟨⟨fun σ h => Equiv.ext (congrFun h), fun h => ?_⟩,
    ⟨Equiv.swap false true, rfl, fun h => absurd (Equiv.congr_fun h false) (by decide)⟩, ?_⟩
  · exact Bool.noConfusion (h (id, fun _ _ => true) rfl (id, fun _ _ => false) rfl rfl)
  · rintro ⟨_, _⟩ rfl ⟨_, _⟩ rfl _; rfl

end Cascade.Observation
