import CascadeMemory.State.Present.FreeBeyondOrganization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reading a condition of the whole, and a part from the whole

"Some part is on" and "every part is on" agree on all assignments exactly when there is one part
(`some_iff_every_iff_unique`).  At a two-leg junction the coordinated, designated and aggregate criteria (`Coordinated`,
`Designated` and `aggregate p = 2`) are pairwise inequivalent (`criteria_differ`).

A total and all but one of its contributions determine the last one when the listed parts cover the whole, and
leave it open to every value when an unlisted remainder is allowed (`part_of_total`).
-/

set_option autoImplicit false

namespace Cascade.State.Present

open Cascade.Answer Cascade.Family

theorem some_iff_every_iff_unique {I : Type} :
    (∀ on : I → Prop, (∃ i, on i) ↔ ∀ i, on i) ↔ Nonempty (Unique I) := by
  refine ⟨fun h => ?_, fun ⟨_⟩ on => by simp [Unique.exists_iff, Unique.forall_iff]⟩
  obtain ⟨i, -⟩ := (h fun _ => True).2 fun _ => trivial
  exact ⟨⟨⟨i⟩, (h (· = i)).1 ⟨i, rfl⟩⟩⟩

/-- "The whole is on" read as coordination: the first leg runs at full flow and the second is idle. -/
def Coordinated (p : TwoLegs) : Prop := p.1 = 2 ∧ p.2 = 0

/-- "The whole is on" read of a designated participant: the first leg flows. -/
def Designated (p : TwoLegs) : Prop := 1 ≤ p.1

theorem criteria_differ :
    (Coordinated (2, 0) ∧ Designated (2, 0) ∧ aggregate (2, 0) = 2) ∧
      (¬ Coordinated (1, 1) ∧ Designated (1, 1) ∧ aggregate (1, 1) = 2) ∧
      (¬ Coordinated (1, 0) ∧ Designated (1, 0) ∧ aggregate (1, 0) ≠ 2) ∧
      (¬ Coordinated (0, 2) ∧ ¬ Designated (0, 2) ∧ aggregate (0, 2) = 2) := by
  simp only [Designated, Coordinated, aggregate]
  decide

theorem part_of_total {I K : Type} [Fintype I] [DecidableEq I] [AddCommGroup K] (i : I) (W : K) (u : I → K) :
    let Γ : Set ((I → K) × K) := {p | ∑ j, p.1 j + p.2 = W ∧ ∀ j ≠ i, p.1 j = u j}
    Field Γ (fun p => p.1 i) = Set.univ ∧
      Field (restrict Γ fun p => p.2 = 0) (fun p => p.1 i) = {W - ∑ j ∈ Finset.univ.erase i, u j} := by
  have key (v : I → K) (h : ∀ j ≠ i, v j = u j) : ∑ j, v j = v i + ∑ j ∈ Finset.univ.erase i, u j := by
    rw [← Finset.add_sum_erase _ v (Finset.mem_univ i)]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj))
  have hu (k : K) : ∀ j ≠ i, Function.update u i k j = u j := fun j hj => Function.update_of_ne hj k u
  refine ⟨Set.eq_univ_of_forall fun k => ⟨(Function.update u i k, W - (k + ∑ j ∈ Finset.univ.erase i, u j)),
    ⟨?_, hu k⟩, by simp⟩, Set.Subset.antisymm ?_ ?_⟩
  · simp [key _ (hu k)]
  · rintro _ ⟨⟨v, r⟩, ⟨⟨h, hv⟩, rfl : r = 0⟩, rfl⟩
    simp only [key v hv, add_zero] at h
    exact eq_sub_of_add_eq h
  · rintro _ rfl
    exact ⟨(Function.update u i (W - ∑ j ∈ Finset.univ.erase i, u j), 0),
      ⟨⟨by rw [key _ (hu _)]; simp, hu _⟩, rfl⟩, Function.update_self ..⟩

end Cascade.State.Present
