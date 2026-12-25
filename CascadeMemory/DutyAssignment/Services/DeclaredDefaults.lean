import Cascade.Observation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# A declaration, the value in use, the physical value and an indication

A declaration may be absent, and then a default is in use.  The declaration resolves the value in use exactly when the
cases of the family without a declaration share one default (`resolves_inUse_iff`).  When the declaration, the default,
the physical value and the indication (the coordinates of a case, in this order) are all free, the declaration does not
resolve the value in use, and neither the physical value nor the indication is resolved by the declaration, the value
in use and the other of the two together (`readings_separate`).  A coordinate that neither the view nor the question
reads can be left out of the cases (`resolves_comp_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.DeclaredDefaults

open Cascade.Observation (Resolves)

theorem resolves_comp_iff {M N O A : Type} {Γ : Set M} (π : M → N) (obs : N → O) (q : N → A) :
    Resolves Γ (obs ∘ π) (q ∘ π) ↔ Resolves (π '' Γ) obs q := by
  simp [Resolves]

theorem resolves_inUse_iff {M X : Type} {Γ : Set M} (declared : M → Option X) (default : M → X) :
    Resolves Γ declared (fun m => (declared m).getD (default m)) ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, declared m = none → declared m' = none → default m = default m' := by
  constructor
  · intro h m hm m' hm' e e'
    simpa [e, e'] using h m hm m' hm' (e.trans e'.symm)
  · intro h m hm m' hm' e
    cases e' : declared m' with
    | none => simpa [e, e'] using h m hm m' hm' (e.trans e') e'
    | some x => simp [e, e']

theorem readings_separate :
    let inUse : Option Bool × Bool × Bool × Bool → Bool := fun m => m.1.getD m.2.1
    ¬ Resolves Set.univ Prod.fst inUse ∧
      ¬ Resolves Set.univ (fun m => (m.1, inUse m, m.2.2.2)) (fun m => m.2.2.1) ∧
      ¬ Resolves Set.univ (fun m => (m.1, inUse m, m.2.2.1)) (fun m => m.2.2.2) := by
  simp only [Resolves, Set.mem_univ, true_imp_iff]
  decide

end Cascade.DutyAssignment.Services.DeclaredDefaults
