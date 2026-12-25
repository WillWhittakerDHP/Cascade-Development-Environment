import CascadeMemory.MinimalFailure.Fit.Basic

/-!
# Records without a finite non-fitting part

The family `Ioc 0 (1/(n+1))`, `n : ℕ`, is bounded but not closed: every finite sub-record fits and the whole record does
not.  When the constraints on a record are closed and compact, a hypothesis that does not fit a record of any size
already fails on a finite sub-record, and if there are finitely many hypotheses and none fits, some finite sub-record
fits none (`finite_fail_of_isClosed`, `finite_failure_of_isClosed` in `ClosedConstraints.lean`); in `ℝ` this covers
closed and bounded constraints.
-/

namespace Cascade.MinimalFailure

variable {ι P X : Type*}

/-- A possibly infinite record `R` fits hypothesis `p`. -/
def SetPFits (C : P → ι → Set X) (p : P) (R : Set ι) : Prop :=
  ∃ x, ∀ i ∈ R, x ∈ C p i

/-- The shrinking half-open intervals `Ioc 0 (1/(n+1))`, one hypothesis. -/
noncomputable def iocC : Unit → ℕ → Set ℝ := fun _ n => Set.Ioc 0 (1 / ((n : ℝ) + 1))

theorem iocC_finite_fits (S : Finset ℕ) : PFits iocC () S := by
  refine ⟨1 / (((S.sup id : ℕ) : ℝ) + 1), fun n hn => ⟨by positivity, ?_⟩⟩
  have h : n ≤ S.sup id := Finset.le_sup (f := id) hn
  apply one_div_le_one_div_of_le (by positivity)
  have : (n : ℝ) ≤ ((S.sup id : ℕ) : ℝ) := by exact_mod_cast h
  linarith

theorem iocC_all_fails : ¬ SetPFits iocC () Set.univ := by
  rintro ⟨x, hx⟩
  have hx0 : 0 < x := (hx 0 (Set.mem_univ _)).1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
  exact absurd (hx n (Set.mem_univ _)).2 (not_le.2 hn)

theorem iocC_no_finite_witness :
    ¬ SetPFits iocC () Set.univ ∧ ¬ ∃ S : Finset ℕ, ¬ PFits iocC () S :=
  ⟨iocC_all_fails, fun ⟨S, hS⟩ => hS (iocC_finite_fits S)⟩

end Cascade.MinimalFailure
