import CascadeMemory.Causation.Actual.MinimalEdits
import CascadeMemory.Causation.DifferenceHypergraph.Basic
import CascadeMemory.Observation.Necessity.NecessaryObservations
import CascadeMemory.Support.Transversals.RelevantPremises

/-!
# Certificates as supports of the outcome

Take the readings `y i = x i` as premises over the admitted family, and "outside `C`" as the unwanted answer.  Then a
set of coordinates certifies `C` at `x` exactly when its premises exclude that answer, and the violation set of a
configuration is its difference set, so `certifies_iff` is an instance of
`Support.Transversals.excludes_iff_meets_viol`.  Two consequences follow for an accepted `x` in any admitted family:
a set can defeat `C` exactly when its complement does not certify, and, over finitely many coordinates, the minimal
joint but-for sets and the minimal certificates have the same members.  Where every configuration is admitted,
certificates are the `ExactCertifies` sets of `Actual.MinimalEdits`, and the last statement is
`mem_minimal_exactCertificate_iff` of `Actual.CertificateForms`.

A certificate is local to `x`.  Its coordinates resolve membership in `C` on the whole family exactly when they certify
at every admitted accepted configuration (`resolvesBy_iff_forall_certifies`); certifying at one does not suffice
(`certifies_both_not_resolvesBy`).
-/

set_option autoImplicit false

namespace Cascade.Causation.DifferenceHypergraph

open Cascade.DutyAssignment.Contribution (JointButFor MinimalCause)
open Cascade.Support Cascade.Support.Transversals

variable {ι : Type} {X : ι → Type} {Γ C : Set (∀ i, X i)} {x : ∀ i, X i}

theorem certifies_iff_excludes (T : Set ι) :
    Certifies Γ C T x ↔ Excludes Γ (fun i y => y i = x i) (· ∈ C) {False} T := by
  simp [Certifies, Excludes, fam]

theorem certifies_univ_iff_exactCertifies (f : (∀ i, X i) → Prop) (S : Finset ι) :
    Certifies Set.univ {x | f x} S x ↔ Actual.MinimalEdits.ExactCertifies f x S := by
  simp [Certifies, Actual.MinimalEdits.ExactCertifies]

theorem viol_reading (y : ∀ i, X i) : viol (fun i (y : ∀ i, X i) => y i = x i) Set.univ y = Δ x y := by
  ext i; simp [viol, Δ, eq_comm]

theorem jointButFor_iff_not_certifies_compl (hx : x ∈ Γ ∩ C) (S : Set ι) :
    JointButFor Γ C S x ↔ ¬ Certifies Γ C Sᶜ x := by
  rw [jointButFor_iff hx, certifies_iff_excludes, Set.compl_eq_univ_sdiff, not_excludes_diff_iff]
  simp [viol_reading]

theorem mem_minimalCause_iff_mem_minimal_certificate [Finite ι] (hx : x ∈ Γ ∩ C) (i : ι) :
    (∃ S, MinimalCause Γ C S x ∧ i ∈ S) ↔ ∃ T, Minimal (Certifies Γ C · x) T ∧ i ∈ T := by
  have h := relevant_iff_mem_minimal_viol (base := Γ) (prem := fun i y => y i = x i) (q := (· ∈ C))
    (X := {False}) Set.finite_univ (p := i)
  simp only [Relevant, IsSupport, ← certifies_iff_excludes, viol_reading, Set.subset_univ, true_and] at h
  simp only [Set.minimal_iff_forall_ssubset, minimalCause_iff hx] at h ⊢
  rw [h]
  constructor
  · rintro ⟨_, ⟨⟨y, hy, hC, rfl⟩, h⟩, hi⟩
    refine ⟨_, ⟨⟨y, hy, by simpa using hC, rfl⟩, ?_⟩, hi⟩
    rintro _ ht ⟨z, hz, hzC, rfl⟩
    exact h z hz (by simpa using hzC) ht
  · rintro ⟨_, ⟨⟨y, hy, hC, rfl⟩, h⟩, hi⟩
    exact ⟨_, ⟨⟨y, hy, by simpa using hC, rfl⟩, fun z hz hzC ht => h ht ⟨z, hz, by simpa using hzC, rfl⟩⟩, hi⟩

theorem resolvesBy_iff_forall_certifies (T : Set ι) :
    Observation.Necessity.ResolvesBy Γ (fun i y => y i) T (· ∈ C) ↔ ∀ x ∈ Γ ∩ C, Certifies Γ C T x := by
  rw [Observation.Necessity.resolvesBy_iff]
  refine ⟨fun h x hx y hy e => (h y hy x hx.1 e).mpr hx.2, fun h y hy z hz e => propext ⟨fun hC => ?_, fun hC => ?_⟩⟩
  · exact h y ⟨hy, hC⟩ z hz fun i hi => (e i hi).symm
  · exact h z ⟨hz, hC⟩ y hy e

open DutyAssignment.Contribution.Examples in
theorem certifies_both_not_resolvesBy :
    Certifies OverlappingDisjuncts.Γ OverlappingDisjuncts.C {0} OverlappingDisjuncts.both ∧
      ¬ Observation.Necessity.ResolvesBy OverlappingDisjuncts.Γ (fun i y => y i) {0}
        (· ∈ OverlappingDisjuncts.C) := by
  refine ⟨fun y _ h => Or.inl (h 0 rfl), fun h => ?_⟩
  have := (resolvesBy_iff_forall_certifies (X := fun _ => Bool) _).1 h ![true, false] ⟨trivial, Or.inr rfl⟩
    ![true, true] trivial (by simp)
  simp [OverlappingDisjuncts.C] at this

end Cascade.Causation.DifferenceHypergraph
