import CascadeMemory.Causation.Actual.MinimalEdits
import CascadeMemory.Organization.Guarantees.OccasionKinds

/-!
# Responsible breaches

* In `exists_updatedCause_of_counterpart`, `f` is failure, `a` the actual behaviour and `s` the settings, so `diff a s`
  is the set of parts in breach.  If `a` fails and its compliant counterpart `s` does not, then for some nonempty set
  `T` of parts in breach, compliance by `T` averts the failure and compliance by no proper part of `T` does.  Each part
  in `T` is an `UpdatedCause`, and if `T` is a single part, a `ModifiedCause`.
* The converse fails: one part's compliance can avert a failure that compliance by all does not
  (`pump_partial_compliance`).
* For the pump at `T = 4` with settings `(11, 9)`, the final volume 10 is a success that reveals a breach, and only the
  set of both stations diagnoses it (`diagnoses_final10_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Guarantees

open Set Causation.Actual.MinimalEdits
open Limits (pumpW4)
open DutyAssignment.Services.Division (LocatedTo)

theorem exists_updatedCause_of_counterpart {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] {f : (∀ i, α i) → Prop} {a s : ∀ i, α i} (ha : f a) (hs : ¬ f s) :
    ∃ T ⊆ diff a s, T.Nonempty ∧ MinimalDefeatingEdit f a (patch a s T) ∧ (∀ i ∈ T, UpdatedCause f a i) ∧
      ∀ i, T = {i} → ModifiedCause f a i := by
  obtain ⟨T, hT, h⟩ := exists_minimalDefeatingEdit_sub hs
  refine ⟨T, hT, Finset.nonempty_iff_ne_empty.2 ?_, h, fun i hi => ?_, ?_⟩
  · rintro rfl
    exact h.1 (by rwa [patch_empty])
  · exact (updatedCause_iff_mem_minimalDefeatingEdit f a i).2 ⟨_, h, by rwa [diff_patch hT]⟩
  · rintro i rfl
    refine ⟨ha, s i, ?_⟩
    convert h.1 using 2
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

theorem diagnoses_final10_iff (S : Set Station) : LocatedTo (evidence4 10) pumpDuty S ↔ S = univ := by
  refine ⟨fun h => eq_univ_of_forall ?_, ?_⟩
  · rintro (_ | _)
    · obtain ⟨_ | _, hi, hn⟩ := h (9, 9) ⟨by simp [pumpΓ], by simp [final4]⟩
      exacts [hi, (hn rfl).elim]
    · obtain ⟨_ | _, hi, hn⟩ := h (11, 11) ⟨by simp [pumpΓ], by simp [final4]⟩
      exacts [(hn rfl).elim, hi]
  · rintro rfl
    exact (reveals_iff_diagnoses _ _ _ _).1 reveals_final10

theorem pump_partial_compliance :
    ((11, 9) : ℤ × ℤ) ∉ pumpW4 ∧ ((10, 8) : ℤ × ℤ) ∉ pumpW4 ∧ ((10, 9) : ℤ × ℤ) ∈ pumpW4 ∧
      ((11, 8) : ℤ × ℤ) ∉ pumpW4 ∧ ((11, 10) : ℤ × ℤ) ∈ pumpW4 := by
  simp [pumpW4, final4]

end Cascade.Organization.Guarantees
