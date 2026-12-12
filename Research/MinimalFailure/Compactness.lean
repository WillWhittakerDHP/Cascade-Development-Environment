import Research.MinimalFailure.Basic

/-!
# Compactness (B047, item 5)

* The family `Ioc 0 (1/(n+1))`, `n : ℕ`: every finite sub-record fits, the whole record
  does not (bounded but not closed).
* For compact constraints in a Hausdorff space (in `ℝ`: closed and bounded), a non-fitting
  record of any size has a finite non-fitting sub-record: for one hypothesis, and then for
  finitely many hypotheses at once.
-/

namespace MinimalFailure

open Finset

variable {ι P X : Type*}

/-- A possibly infinite record `R` fits hypothesis `p`. -/
def SetPFits (C : P → ι → Set X) (p : P) (R : Set ι) : Prop :=
  ∃ x, ∀ i ∈ R, x ∈ C p i

/-- The shrinking half-open intervals `Ioc 0 (1/(n+1))`, one hypothesis. -/
noncomputable def iocC : Unit → ℕ → Set ℝ := fun _ n => Set.Ioc 0 (1 / ((n : ℝ) + 1))

/-- Every finite sub-record of the `Ioc` family fits. -/
theorem iocC_finite_fits (S : Finset ℕ) : PFits iocC () S := by
  refine ⟨1 / (((S.sup id : ℕ) : ℝ) + 1), fun n hn => ⟨by positivity, ?_⟩⟩
  have h : n ≤ S.sup id := Finset.le_sup (f := id) hn
  apply one_div_le_one_div_of_le (by positivity)
  have : (n : ℝ) ≤ ((S.sup id : ℕ) : ℝ) := by exact_mod_cast h
  linarith

/-- The whole `Ioc` record does not fit. -/
theorem iocC_all_fails : ¬ SetPFits iocC () Set.univ := by
  rintro ⟨x, hx⟩
  have hx0 : 0 < x := (hx 0 (Set.mem_univ _)).1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
  exact absurd (hx n (Set.mem_univ _)).2 (not_le.2 hn)

/-- **Compactness, one hypothesis.** With compact constraints in a Hausdorff space, a
non-fitting record has a finite non-fitting sub-record. -/
theorem finite_fail_of_compact [TopologicalSpace X] [T2Space X]
    (C : P → ι → Set X) (p : P) (R : Set ι)
    (hcpt : ∀ i ∈ R, IsCompact (C p i)) (hfail : ¬ SetPFits C p R) :
    ∃ S : Finset ι, (S : Set ι) ⊆ R ∧ ¬ PFits C p S := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · refine ⟨∅, by simp, ?_⟩
    rintro ⟨x, _⟩
    exact hfail ⟨x, by simp⟩
  have hinter : C p i0 ∩ ⋂ i : R, C p i = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro _ hx
    exact hfail ⟨x, fun i hi => hx ⟨i, hi⟩⟩
  obtain ⟨u, hu⟩ := (hcpt i0 hi0).elim_finite_subfamily_closed (fun i : R => C p i)
    (fun i => (hcpt i i.2).isClosed) (Set.disjoint_iff_inter_eq_empty.2 hinter)
  refine ⟨insert i0 (u.map (Function.Embedding.subtype _)), ?_, ?_⟩
  · intro i hi
    simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
      Function.Embedding.coe_subtype, Finset.mem_coe] at hi
    rcases hi with rfl | ⟨j, _, rfl⟩
    · exact hi0
    · exact j.2
  · rintro ⟨x, hx⟩
    have hmem : x ∈ C p i0 ∩ ⋂ i ∈ u, C p i := by
      refine ⟨hx i0 (Finset.mem_insert_self _ _), ?_⟩
      simp only [Set.mem_iInter]
      intro j hj
      exact hx j (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hj))
    exact Set.disjoint_left.1 hu hmem.1 hmem.2

/-- **Compactness in `ℝ`, one hypothesis.** Closed and bounded constraints. -/
theorem finite_fail_of_closed_bounded (C : P → ι → Set ℝ) (p : P) (R : Set ι)
    (hcl : ∀ i ∈ R, IsClosed (C p i)) (hb : ∀ i ∈ R, Bornology.IsBounded (C p i))
    (hfail : ¬ SetPFits C p R) :
    ∃ S : Finset ι, (S : Set ι) ⊆ R ∧ ¬ PFits C p S :=
  finite_fail_of_compact C p R
    (fun i hi => Metric.isCompact_of_isClosed_isBounded (hcl i hi) (hb i hi)) hfail

/-- **Compactness, finitely many hypotheses.** If every hypothesis fails on the record `R`
and all constraints on `R` are compact (Hausdorff `X`), some finite sub-record does not fit. -/
theorem finite_failure_of_compact [Fintype P] [DecidableEq ι] [TopologicalSpace X]
    [T2Space X] (C : P → ι → Set X) (R : Set ι)
    (hcpt : ∀ p, ∀ i ∈ R, IsCompact (C p i)) (hfail : ∀ p, ¬ SetPFits C p R) :
    ∃ S : Finset ι, (S : Set ι) ⊆ R ∧ ¬ Fits C S := by
  choose S hSR hS using fun p => finite_fail_of_compact C p R (hcpt p) (hfail p)
  refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
  · intro i hi
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨p, hp⟩ := hi
    exact hSR p hp
  · rintro ⟨p, hp⟩
    exact hS p (hp.mono (Finset.subset_biUnion_of_mem S (Finset.mem_univ p)))

/-- Contrast, as an instance of the definitions: the `Ioc` record has no finite
non-fitting sub-record although it does not fit. -/
theorem iocC_no_finite_witness :
    ¬ SetPFits iocC () Set.univ ∧ ¬ ∃ S : Finset ℕ, ¬ PFits iocC () S :=
  ⟨iocC_all_fails, fun ⟨S, hS⟩ => hS (iocC_finite_fits S)⟩

end MinimalFailure
