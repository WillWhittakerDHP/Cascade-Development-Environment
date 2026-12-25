import CascadeMemory.Reference.Identity.ProfileRival
import Cascade.Support
import Mathlib.Order.Minimal

/-!
# Maximal coherent sets of records

Records `R` with a satisfaction relation `sem` to worlds `W`, and a family `Γ` of worlds.  The profile of a world `w`,
the set of records it satisfies, is `Organization.Incidence.fib sem w`.  A set `S` of records is jointly coherent when
one world of the family satisfies them all, `(fam Γ sem S).Nonempty`, and pairwise coherent when each two of its records
are satisfied together by some world of the family (`PairwiseRealized`).

* The profile of a world of the family is jointly coherent (`profile_coherent`).  Every maximal jointly coherent set is
  the profile of a world of the family (`maximal_is_profile`); when each record has a contrary, every profile is maximal
  (`profile_maximal_of_negations`).
* Two families can have the same records and the same pairwise incidences and differ in joint coherence
  (`Examples.UnrealizedTriangle.pairwise_same_joint_differs`), and a maximal pairwise coherent set need not be a profile
  (`Examples.UnrealizedTriangle.unrealized_candidate`).
-/

set_option autoImplicit false

namespace Cascade.State.Present.Accounts

open _root_.Organization.Incidence (fib)
open Reference.Identity.ProfileRival (PairwiseRealized triangle_pairwise_not_joint)
open Support (fam)

variable {W R : Type}

theorem profile_coherent (sem : R → W → Prop) {Γ : Set W} {w : W} (hw : w ∈ Γ) :
    (fam Γ sem (fib sem w)).Nonempty := ⟨w, hw, fun _ hr => hr⟩

theorem pairCoh_of_jointCoh {sem : R → W → Prop} {Γ : Set W} {S : Set R} (h : (fam Γ sem S).Nonempty) :
    PairwiseRealized (flip sem) Γ S := by
  obtain ⟨w, hw, hall⟩ := h
  exact fun r hr r' hr' => ⟨w, hw, hall r hr, hall r' hr'⟩

theorem profile_maximal_of_negations (sem : R → W → Prop) {Γ : Set W} (neg : R → R)
    (hneg : ∀ r w, sem (neg r) w ↔ ¬ sem r w) {w : W} (hw : w ∈ Γ) :
    Maximal (fun S => (fam Γ sem S).Nonempty) (fib sem w) := by
  refine ⟨profile_coherent sem hw, fun T ⟨w', _, hall⟩ hsub r hr => ?_⟩
  by_contra hnot
  exact (hneg r w').1 (hall _ (hsub ((hneg r w).2 hnot))) (hall r hr)

theorem maximal_is_profile (sem : R → W → Prop) {Γ : Set W} {S : Set R}
    (hS : Maximal (fun S => (fam Γ sem S).Nonempty) S) : ∃ w ∈ Γ, S = fib sem w := by
  obtain ⟨w, hw, hall⟩ := hS.1
  exact ⟨w, hw, hS.eq_of_subset (profile_coherent sem hw) hall⟩

/-! ### Pairwise and joint coherence -/

namespace Examples.UnrealizedTriangle

/-- Three records. -/
abbrev Rc := Fin 3

/-- Three worlds; world `i` satisfies every record except record `i`. -/
def sem3 : Rc → Fin 3 → Prop := fun r w => r ≠ w

/-- Four worlds: the same three, and one satisfying all three records. -/
def sem4 : Rc → Fin 4 → Prop := fun r w => (r : ℕ) ≠ (w : ℕ)

theorem pairwise_same_joint_differs :
    PairwiseRealized (flip sem3) Set.univ Set.univ ∧ PairwiseRealized (flip sem4) Set.univ Set.univ ∧
      ¬ (fam Set.univ sem3 Set.univ).Nonempty ∧ (fam Set.univ sem4 Set.univ).Nonempty := by
  have h : (fam Set.univ sem4 Set.univ).Nonempty := ⟨3, trivial, fun r _ => show (r : ℕ) ≠ 3 by omega⟩
  exact ⟨triangle_pairwise_not_joint.1, pairCoh_of_jointCoh h, triangle_pairwise_not_joint.2, h⟩

theorem unrealized_candidate :
    Maximal (PairwiseRealized (flip sem3) Set.univ) Set.univ ∧ ∀ w : Fin 3, fib sem3 w ≠ Set.univ := by
  refine ⟨⟨pairwise_same_joint_differs.1, fun _ _ _ => Set.subset_univ _⟩, fun w h => ?_⟩
  have : w ∈ fib sem3 w := h ▸ trivial
  exact this rfl

end Examples.UnrealizedTriangle

end Cascade.State.Present.Accounts
