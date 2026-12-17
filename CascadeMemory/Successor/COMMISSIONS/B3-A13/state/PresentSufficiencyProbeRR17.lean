import COMMISSIONS.«B3-A13».state.Change
import COMMISSIONS.«B3-A13».state.Bridge
import COMMISSIONS.«B3-A13».state.PriorRestrictedSufficiency
import COMMISSIONS.«B3-A13».state.Openings
import COMMISSIONS.«B3-A13».state.OpeningsBoundaries

open B027.HistoryRecords.B3A13Copy (before lawful pred present)


/-!
# RR-17 critic-2: probes on present sufficiency (w6bdvzf5, b2r4p929)

Nothing here is adopted.  Statements on `B3A13.Change`'s own definitions.

* `ground_effects_determine`: for ANY two history attributions (no law, no equal-present
  hypothesis), agreeing on the present effect of every ground about the past is the same as being
  equal, because `present (H ∩ before {w})` is the set of `H`-successors of `w`.  So the equivalence
  "sufficiency for all grounds = injectivity of `present`" in w6bdvzf5 already holds pair by pair;
  the law condition only says when equal presents force it.
* `backward_not_forward`: a backward-deterministic law that is not a function (so the condition is
  injectivity of the relation, not reversibility in the bijective sense), with sufficiency holding.
* Boundary checks of the joint theorem: `Ψ = ∅` and `A₀ = ∅` make both sides trivially true.
-/

set_option autoImplicit false

namespace B3A13.Change

variable {W : Type}

theorem present_before_singleton (H : Set (W × W)) (w : W) :
    present (H ∩ before {w}) = {w' | (w, w') ∈ H} := by
  ext w'
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, ha⟩, rfl⟩
    simp only [before, Set.mem_ofPred_eq, Set.mem_singleton_iff] at ha
    subst ha; exact hab
  · intro h; exact ⟨(w, w'), ⟨h, rfl⟩, rfl⟩

/-- Pairwise: the present effects of all past grounds determine the history attribution. -/
theorem ground_effects_determine (H H' : Set (W × W)) :
    (∀ ψ : Set W, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔ H = H' := by
  constructor
  · intro h
    ext ⟨w, w'⟩
    have := congrArg (fun S => w' ∈ S) (h {w})
    simp only [present_before_singleton, Set.mem_ofPred_eq] at this
    exact this ▸ Iff.rfl
  · rintro rfl ψ; rfl

/-- A backward-deterministic law that is not forward-deterministic. -/
def fromFalse : Bool → Bool → Prop := fun w _ => w = false

theorem backward_not_forward :
    (∀ w v w', fromFalse w w' → fromFalse v w' → w = v) ∧
      ¬ (∀ w w₁ w₂, fromFalse w w₁ → fromFalse w w₂ → w₁ = w₂) ∧
      (∀ H H' : Set (Bool × Bool), H ⊆ lawful fromFalse → H' ⊆ lawful fromFalse →
        present H = present H' → ∀ ψ : Set Bool, present (H ∩ before ψ) = present (H' ∩ before ψ)) := by
  refine ⟨fun w v w' hw hv => hw.trans hv.symm, fun h => ?_, ?_⟩
  · have := h false true false rfl rfl; simp at this
  · exact (present_sufficient_iff _).mpr fun w v w' hw hv => hw.trans hv.symm

/-- Boundary: the empty family of grounds. -/
theorem joint_empty_family (τ : W → W → Prop) (A₀ : Set W) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ (∅ : Set (Set W)), present (H ∩ before ψ) = present (H' ∩ before ψ)) ∧
      (∀ ψ ∈ (∅ : Set (Set W)), ∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅) :=
  ⟨fun _ _ _ _ _ ψ h => absurd h (Set.notMem_empty ψ), fun ψ h => absurd h (Set.notMem_empty ψ)⟩

/-- Boundary: the empty prior. -/
theorem joint_empty_prior (τ : W → W → Prop) (Ψ : Set (Set W)) :
    ∀ ψ ∈ Ψ, ∀ w', (∅ : Set W) ∩ pred τ w' ⊆ ψ ∨ (∅ : Set W) ∩ pred τ w' ∩ ψ = ∅ :=
  fun _ _ _ => Or.inl (by simp)

end B3A13.Change

#print axioms B3A13.Change.ground_effects_determine
#print axioms B3A13.Change.backward_not_forward
#print axioms B027.HistoryRecords.B3A13Copy.present_sufficient_on_grounds_iff
#print axioms B3A13.Change.present_sufficient_iff
#print axioms B3A13.Change.present_sufficient_on_iff
#print axioms B3A13.Change.present_ground_fixed
#print axioms B3A13.Change.present_sufficient_linear_iff
#print axioms B3A13.Change.present_sufficient_linear_on_iff
#print axioms B3A13.Change.Table.present_sufficient_magazine
#print axioms B3A13.Change.Table.present_sufficient_on_A
#print axioms B3A13.Change.Table.onlyBook_not_backward
#print axioms B3A13.Change.present_sufficient_iff_of_grounds
#print axioms B3A13.Change.present_sufficient_on_iff_of_grounds
#print axioms B3A13.Change.present_sufficient_grounds_iff_eq_joint
