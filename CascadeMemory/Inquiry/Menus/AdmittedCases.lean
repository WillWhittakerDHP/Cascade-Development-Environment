import Cascade.Observation
import CascadeMemory.Inquiry.Menus.Examples.FaultLog

/-!
# Menu preservation when the admitted cases change

`guaranteedOn Γ` is relative to the admitted cases `Γ`.  A component that preserves every menu of another over the
admitted cases can lose one when a case is added (`preserves_not_of_enlarged`, in the fault log) and when a case is
removed (`preserves_not_of_restricted`, with three cases).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Preservation

open Cascade.Observation

variable {P K Q M O A : Type}

/-- The questions that procedure `p` guarantees over the admitted cases `Γ`: some reading `k` it leaves available
resolves `ask q` there. -/
def guaranteedOn (Γ : Set M) (armed : P → Set K) (obs : K → M → O) (ask : Q → M → A) (p : P) : Set Q :=
  {q | ∃ k ∈ armed p, Resolves Γ (obs k) (ask q)}

open Examples.FaultLog in
theorem preserves_not_of_enlarged :
    let ask : Fault → State → Bool := fun x s => decide (s = some x)
    Preserves Set.univ (guaranteedOn {some .C}ᶜ origS obs ask) (guaranteedOn {some .C}ᶜ replS obs ask) ∧
      ¬ Preserves Set.univ (guaranteedOn Set.univ origS obs ask) (guaranteedOn Set.univ replS obs ask) := by
  simp only [preserves_univ_iff]
  refine ⟨fun _ => ⟨.C, fun x _ => ?_⟩, fun h => ?_⟩
  · have key (k : Fault) (hk : k ≠ .C) (hx : x = k ∨ x = .C) :
        x ∈ guaranteedOn {some .C}ᶜ replS obs (fun x s => decide (s = some x)) .C := by
      refine ⟨k, hk, fun s hs t ht h => ?_⟩
      rcases hx with rfl | rfl
      · exact (Prod.ext_iff.1 h).2
      · simp_all
    cases x
    exacts [key .A (by decide) (.inl rfl), key .B (by decide) (.inl rfl), key .A (by decide) (.inr rfl)]
  · obtain ⟨r, h⟩ := h ()
    obtain ⟨k, (hk : k ≠ r), hs⟩ := h (show r ∈ _ from ⟨r, trivial, fun s _ t _ h => (Prod.ext_iff.1 h).2⟩)
    obtain ⟨j, hj⟩ : ∃ j, obs k (some r) = obs k (some j) ∧ j ≠ r := by
      clear h hs; revert k r; decide
    simpa [hj.2] using hs _ trivial _ trivial hj.1

theorem preserves_not_of_restricted :
    let C : Unit → Fin 3 → Bool := fun _ c => decide (c = 0)
    let D : Unit → Fin 3 → Bool := fun _ _ => true
    let ask : Unit → Fin 3 → Bool := fun _ c => decide (c = 1)
    let all : Unit → Set Unit := fun _ => Set.univ
    Preserves Set.univ (guaranteedOn Set.univ all C ask) (guaranteedOn Set.univ all D ask) ∧
      ¬ Preserves Set.univ (guaranteedOn {2}ᶜ all C ask) (guaranteedOn {2}ᶜ all D ask) := by
  simp only [preserves_univ_iff, guaranteedOn, Resolves, Set.subset_def, Set.mem_setOf_eq,
    Set.mem_univ, Set.mem_compl_iff, Set.mem_singleton_iff, true_and, forall_const]
  decide

end Cascade.Inquiry.Menus.Preservation
