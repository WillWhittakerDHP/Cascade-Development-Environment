import Cascade.Support
import Cascade.Observation

/-!
Gen 9 recovery, evaluator B — second check against Version N.

1. `finite_support_of_finite_rivals`: the query-relative finite-support condition of Gen 9
   (`finite_stage_of_finite_rivals`, 1March06 `Revision`) stated over N's premise catalogues: if only finitely many
   background situations answer in `X`, an exclusion of `X` by any catalogue (finite or not) already follows from
   finitely many of its premises.  N has the adverse case (`Cascade.Support.Infinite.no_support`) and the finite
   catalogue case (`Cascade.Support.exists_support`); this is the positive case between them.
2. `change_descends_iff`: Gen 9 `commute_iff_determines` (1March04) is `Cascade.Observation.resolves_iff_factor`
   at the question `obs ∘ T`.
-/

namespace Gen9Recovery.EvalB2
open Cascade.Answer Cascade.Support

theorem finite_support_of_finite_rivals {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}
    {X : Set A} {C : Set P} (hfin : {m | m ∈ base ∧ q m ∈ X}.Finite) (hC : Excludes base prem q X C) :
    ∃ T : Finset P, (↑T : Set P) ⊆ C ∧ Excludes base prem q X (↑T : Set P) := by
  classical
  by_cases hP : Nonempty P
  · obtain ⟨p0⟩ := hP
    have hex : ∀ m : M, ∃ p, (m ∈ base ∧ q m ∈ X) → (p ∈ C ∧ ¬ prem p m) := by
      intro m
      by_cases hm : m ∈ base ∧ q m ∈ X
      · have hne : ¬ (∀ p ∈ C, prem p m) := fun hall => hC m ⟨hm.1, hall⟩ hm.2
        push_neg at hne
        obtain ⟨p, hp, hnp⟩ := hne
        exact ⟨p, fun _ => ⟨hp, hnp⟩⟩
      · exact ⟨p0, fun h => absurd h hm⟩
    choose f hf using hex
    refine ⟨hfin.toFinset.image f, ?_, ?_⟩
    · intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
      exact (hf m ((Set.Finite.mem_toFinset hfin).1 hm)).1
    · intro m hm hx
      have hr : m ∈ base ∧ q m ∈ X := ⟨hm.1, hx⟩
      exact (hf m hr).2 (hm.2 (f m)
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, (Set.Finite.mem_toFinset hfin).2 hr, rfl⟩)))
  · refine ⟨∅, by simp, ?_⟩
    intro m hm hx
    exact hC m ⟨hm.1, fun p _ => absurd ⟨p⟩ hP⟩ hx

theorem change_descends_iff {M O : Type} [Nonempty O] {Γ : Set M} {T : M → M} {obs : M → O} :
    (∃ g : O → O, ∀ m ∈ Γ, obs (T m) = g (obs m)) ↔ Cascade.Observation.Resolves Γ obs (obs ∘ T) :=
  (Cascade.Observation.resolves_iff_factor (Γ := Γ) (obs := obs) (q := obs ∘ T)).symm

end Gen9Recovery.EvalB2
