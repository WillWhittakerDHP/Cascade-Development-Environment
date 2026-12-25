import CascadeMemory.Inquiry.Menus.AdmittedCases
import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement

/-!
# Substituting a part for another with the same future

In case `c` one deterministic part starts in the state `s c` and another in `s' c`.  A procedure makes some words of
operations available, and a question is settled by a word if the report after it resolves the question on the
admitted cases.  If the two states have the same behaviour in every case, up to an injective relabelling of the
reports, the parts settle the same questions after every procedure (`guaranteedOn_eq_of_beh`), so each preserves
every menu of the other.  Equal behaviour is the case of no relabelling.  It is sufficient for substituting one part
for the other and not necessary: exchanging two reports changes the behaviour of every state and no menu
(`relabelled_not_same_future`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Preservation

open Dynamics.Bisimulation (Deterministic)

variable {P Q M A S S' L O O' : Type}

theorem guaranteedOn_eq_of_beh (D : Deterministic S L O) (D' : Deterministic S' L O') (s : M → S) (s' : M → S')
    {e : O → O'} (he : e.Injective) (h : ∀ c, D'.beh (s' c) = e ∘ D.beh (s c)) (Γ : Set M) (armed : P → Set (List L))
    (ask : Q → M → A) :
    guaranteedOn Γ armed (fun w c => D'.beh (s' c) w) ask = guaranteedOn Γ armed (fun w c => D.beh (s c) w) ask := by
  funext p
  simp only [guaranteedOn, Cascade.Observation.Resolves, h, Function.comp, he.eq_iff]

theorem relabelled_not_same_future :
    let D : Deterministic Bool Unit Bool := ⟨id, fun _ => id⟩
    let D' : Deterministic Bool Unit Bool := ⟨not, fun _ => id⟩
    (∀ x, D'.beh x ≠ D.beh x) ∧
      ∀ (Γ : Set Bool) (armed : P → Set (List Unit)) (ask : Q → Bool → A),
        guaranteedOn Γ armed (fun w c => D'.beh c w) ask = guaranteedOn Γ armed (fun w c => D.beh c w) ask :=
  ⟨fun x h => Bool.not_ne_self x (congrFun h []),
    guaranteedOn_eq_of_beh _ _ id id Bool.not_injective fun _ => funext fun w => by
      induction w with
      | nil => rfl
      | cons _ _ ih => exact ih⟩

end Cascade.Inquiry.Menus.Preservation
