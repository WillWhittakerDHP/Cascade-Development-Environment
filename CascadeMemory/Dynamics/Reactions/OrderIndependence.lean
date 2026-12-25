import CascadeMemory.Dynamics.Reactions.StepVisibility

/-!
# Compound steps whose outcome does not depend on visibility

With well-founded visibility a step has exactly one outcome (`existsUnique_outcome`). That outcome is the same for
every well-founded visibility exactly when no component's update changes
on replacing the old values of any set of other components by their start-of-step results (`outcome_const_iff`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Reactions

variable {ι : Type*} {X : ι → Type*} {f : ∀ i, (∀ j, X j) → X i} {V : ι → ι → Prop} {s : ∀ j, X j}

theorem existsUnique_outcome (hV : WellFounded fun j i => V i j) : ∃! t, Outcome f V s t := by
  classical
  let t : ∀ i, X i := hV.fix fun i ih => f i fun j => if h : V i j then ih j h else s j
  refine ⟨t, fun i => ?_, fun u hu => funext fun i => ?_⟩
  · simp only [t]; rw [hV.fix_eq]; congr 1
  · induction i using hV.induction with
    | _ i ih =>
      rw [hu i]; simp only [t]; rw [hV.fix_eq]; congr 1; funext j
      by_cases h : V i j
      · simp [sensed, h, ih j h, t]
      · simp [sensed, h]

open scoped Classical in
theorem outcome_const_iff :
    (∀ V : ι → ι → Prop, WellFounded (fun j i => V i j) → ∀ t, Outcome f V s t → t = fun i => f i s) ↔
      ∀ (i : ι) (A : Set ι), i ∉ A → f i (A.piecewise (fun j => f j s) s) = f i s := by
  constructor
  · intro h i A hi
    -- let only `i` see new coordinates, those in `A`
    have wf : WellFounded fun j k => k = i ∧ j ∈ A :=
      ⟨fun k => ⟨k, fun j ⟨_, hj⟩ => ⟨j, fun _ ⟨e, _⟩ => (hi (e ▸ hj)).elim⟩⟩⟩
    obtain ⟨t, ht, -⟩ := existsUnique_outcome (f := f) (s := s) (V := fun k j => k = i ∧ j ∈ A) wf
    obtain rfl := h _ wf t ht
    refine .trans (congrArg (f i) ?_) (ht i).symm
    funext j; simp [sensed, Set.piecewise]
  · intro h V hV t ht
    obtain ⟨u, -, hu⟩ := existsUnique_outcome (f := f) (s := s) hV
    refine (hu t ht).trans (hu _ fun i => ?_).symm
    exact (h i {j | V i j} fun hi => hV.irrefl.irrefl i hi).symm

end Cascade.Dynamics.Reactions
