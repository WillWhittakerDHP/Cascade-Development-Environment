import CascadeMemory.MinimalFailure.Fit.Compactness

/-!
# Finite non-fitting parts of a record with compact constraints

When the constraints on a record of any size are closed and compact, a hypothesis that does not fit the record already
fails to fit some finite part of it; and if there are finitely many hypotheses and none fits the record, some finite
part fits none.  In a Hausdorff space compact constraints are closed; in `ℝ` the constraints meant are the closed and
bounded ones.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

variable {ι P X : Type*} [TopologicalSpace X] {C : P → ι → Set X} {R : Set ι}

theorem finite_fail_of_isClosed {p : P} (hcl : ∀ i ∈ R, IsClosed (C p i)) (hcpt : ∀ i ∈ R, IsCompact (C p i))
    (hfail : ¬ SetPFits C p R) : ∃ S : Finset ι, (S : Set ι) ⊆ R ∧ ¬ PFits C p S := by
  classical
  obtain rfl | ⟨i₀, h₀⟩ := R.eq_empty_or_nonempty
  · exact ⟨∅, by simp, fun ⟨x, _⟩ => hfail ⟨x, by simp⟩⟩
  obtain ⟨u, hu⟩ := (hcpt i₀ h₀).elim_finite_subfamily_closed (fun i : R => C p i) (fun i => hcl i i.2)
    (Set.disjoint_left.2 fun x _ hx => hfail ⟨x, fun i hi => Set.mem_iInter.1 hx ⟨i, hi⟩⟩)
  refine ⟨insert i₀ (u.image (↑)), by simp [Set.insert_subset_iff, h₀], fun ⟨x, hx⟩ => ?_⟩
  exact Set.disjoint_left.1 hu (hx i₀ (by simp)) (Set.mem_iInter₂.2 fun i hi => hx i (by simp [hi]))

theorem finite_failure_of_isClosed [Fintype P] (hcl : ∀ p, ∀ i ∈ R, IsClosed (C p i))
    (hcpt : ∀ p, ∀ i ∈ R, IsCompact (C p i)) (hfail : ∀ p, ¬ SetPFits C p R) :
    ∃ S : Finset ι, (S : Set ι) ⊆ R ∧ ¬ Fits C S := by
  classical
  choose S hSR hS using fun p => finite_fail_of_isClosed (hcl p) (hcpt p) (hfail p)
  exact ⟨Finset.univ.biUnion S, by simpa using hSR,
    fun ⟨p, hp⟩ => hS p (hp.mono (Finset.subset_biUnion_of_mem S (Finset.mem_univ p)))⟩

end Cascade.MinimalFailure
