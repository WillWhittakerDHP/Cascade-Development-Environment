import CascadeMemory.Causation.Actual.RootModels
import CascadeMemory.Causation.DifferenceHypergraph.Basic

/-!
# Joint modified causes in a model with roots only

For a set of roots, the modified clauses AC1 and AC2(aᵐ) of `Actual.StructuralModel.Modified` are `JointButFor` on the
full product, with any value types.  With inclusion-minimality (AC3), the modified causes made of roots are the
`MinimalCause` sets, hence by `DifferenceHypergraph.minimalCause_iff` the minimal difference sets.  At one root
the clauses, minimality included, are `Actual.MinimalEdits.ModifiedCause` (`Actual.StructuralModel.flat_singleton_iff`).
-/

set_option autoImplicit false

namespace Cascade.Causation.HalpernPearl

open Actual.StructuralModel
open DutyAssignment.Contribution (JointButFor MinimalCause)

variable {ι : Type} [DecidableEq ι] {α : ι → Type}

theorem modified_flat_iff_jointButFor (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (S : Finset ι) :
    Modified (flat f a) Holds (S.map .some) ↔ JointButFor Set.univ {x | f x} S a := by
  have roots_eq (W : Finset (Option ι)) (x : ∀ v, Val α v) :
      (fun i => (setTo (S.map .some) x (setTo W (actual (flat f a)) fun _ => none) (some i)).getD (a i)) =
        S.piecewise (roots x) a := by
    funext i
    have e : (some i ∈ S.map Function.Embedding.some) = (i ∈ S) := by simp
    by_cases h : i ∈ S <;> by_cases h' : some i ∈ W <;>
      simp only [setTo, e, h, h', if_true, if_false, Finset.piecewise] <;> rfl
  have hn : none ∉ S.map Function.Embedding.some := by simp
  constructor
  · rintro ⟨ha, W, -, x, hx⟩
    refine ⟨trivial, ha, S.piecewise (roots x) a, trivial, fun j hj => (S.piecewise_eq_of_notMem _ a hj).symm, ?_⟩
    simp only [Holds, flat, roots_eq] at hx
    by_cases h : none ∈ W <;> simp only [setTo, hn, h, if_true, if_false] at hx
    · exact absurd ha hx
    · exact hx
  · rintro ⟨-, ha, y, -, hy, hC⟩
    refine ⟨ha, ∅, by simp, fun | none => True | some i => y i, ?_⟩
    simp only [Holds, flat, roots_eq]
    simp only [setTo, hn, Finset.notMem_empty, if_false]
    have e : S.piecewise y a = y := by
      funext j; by_cases hj : j ∈ S
      · simp [hj]
      · simpa [hj] using hy j hj
    exact fun h => hC (e ▸ h)

theorem minimal_modified_flat_iff_minimalCause (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (S : Finset ι) :
    Minimal (Modified (flat f a) Holds) (S.map .some) ↔
      MinimalCause Set.univ {x | f x} S a := by
  simp only [minimal_iff_forall_lt, modified_flat_iff_jointButFor, MinimalCause]
  refine and_congr_right fun _ => ⟨fun h S' hS => ?_, fun h T hT => ?_⟩
  · lift S' to Finset ι using S.finite_toSet.subset hS.subset
    rw [← modified_flat_iff_jointButFor]
    exact h (Finset.map_ssubset_map.2 (Finset.coe_ssubset.1 hS))
  · obtain ⟨S', -, rfl⟩ := Finset.subset_map_iff.1 hT.subset
    rw [modified_flat_iff_jointButFor]
    exact h _ (Finset.coe_ssubset.2 (Finset.map_ssubset_map.1 hT))

end Cascade.Causation.HalpernPearl
