import CascadeMemory.Withdrawal.Core
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Interval.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Withdrawal from families that are not upward closed

For a family that is not upward closed, a ground can avoid the withdrawal while membership is lost, even in a
minimal-ground complete stock (`survives_needs_upper`).

For any family `U` and a finite stock `C`, membership after every withdrawal is given by the maximal intervals `[L, H]`
of subsets of `C` that lie in `U` (`maxIntervals`): `C \ Y ∈ U` exactly when `Y` avoids `L` and contains `C \ H` for one
of them (`survives_iff_maxIntervals`).  Two families have the same maximal intervals exactly when they agree after
every withdrawal from `C` (`maxIntervals_eq_iff`).  When `U` is upward closed the maximal intervals are the `[S, C]`
with `S` a ground, for any stock (`mem_maxIntervals_iff_of_upper`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

theorem survives_needs_upper :
    let U : Set (Set Bool) := {{true}}
    MinComplete U Set.univ ∧ {true} ∈ Grounds U Set.univ ∧ Disjoint {true} (∅ : Set Bool) ∧
      Set.univ \ ∅ ∉ U := by
  have hg : IsGround ({{true}} : Set (Set Bool)) {true} := ⟨rfl, fun _ hT h => hT.ne h⟩
  refine ⟨fun T _ hT => ⟨T, subset_rfl, hT ▸ hg⟩, ⟨Set.subset_univ _, hg⟩, Set.disjoint_empty _, fun h => ?_⟩
  have : false ∈ ({true} : Set Bool) := Set.mem_singleton_iff.1 h ▸ by simp
  simp at this

variable {α : Type}

/-- The maximal intervals `[L, H]` of subsets of `C` all of whose members are in `U`. -/
def maxIntervals (U : Set (Set α)) (C : Set α) : Set (NonemptyInterval (Set α)) :=
  {I | Maximal (fun I : NonemptyInterval (Set α) => I.snd ⊆ C ∧ Set.Icc I.fst I.snd ⊆ U) I}

theorem mem_iff_maxIntervals (U : Set (Set α)) {C : Set α} (hC : C.Finite) {T : Set α} (hT : T ⊆ C) :
    T ∈ U ↔ ∃ I ∈ maxIntervals U C, I.fst ⊆ T ∧ T ⊆ I.snd := by
  refine ⟨fun h => ?_, fun ⟨I, hI, h⟩ => hI.1.2 h⟩
  have hfin : {I : NonemptyInterval (Set α) | I.snd ⊆ C ∧ Set.Icc I.fst I.snd ⊆ U}.Finite :=
    ((hC.finite_subsets.prod hC.finite_subsets).preimage NonemptyInterval.toProd_injective.injOn).subset
      fun I hI => ⟨I.fst_le_snd.trans hI.1, hI.1⟩
  obtain ⟨I, hle, hI⟩ := hfin.exists_le_maximal (a := NonemptyInterval.pure T)
    ⟨hT, fun V hV => (hV.2.antisymm hV.1 : V = T) ▸ h⟩
  exact ⟨I, hI, hle⟩

theorem survives_iff_maxIntervals (U : Set (Set α)) {C : Set α} (hC : C.Finite) (Y : Set α) :
    C \ Y ∈ U ↔ ∃ I ∈ maxIntervals U C, Disjoint I.fst Y ∧ C \ I.snd ⊆ Y := by
  rw [mem_iff_maxIntervals U hC Set.sdiff_subset]
  refine exists_congr fun I => and_congr_right fun hI => and_congr ?_ ?_
  · rw [Set.subset_sdiff, and_iff_right (I.fst_le_snd.trans hI.1.1)]
  · rw [Set.sdiff_subset_iff, Set.sdiff_subset_iff, Set.union_comm]

theorem maxIntervals_eq_iff {U U' : Set (Set α)} {C : Set α} (hC : C.Finite) :
    maxIntervals U C = maxIntervals U' C ↔ ∀ Y, C \ Y ∈ U ↔ C \ Y ∈ U' := by
  refine ⟨fun h Y => by rw [survives_iff_maxIntervals U hC, survives_iff_maxIntervals U' hC, h], fun h => ?_⟩
  have h' : ∀ T ⊆ C, T ∈ U ↔ T ∈ U' := fun T hT => by simpa [Set.sdiff_sdiff_cancel_left hT] using h (C \ T)
  have e : (fun I : NonemptyInterval (Set α) => I.snd ⊆ C ∧ Set.Icc I.fst I.snd ⊆ U) =
      fun I => I.snd ⊆ C ∧ Set.Icc I.fst I.snd ⊆ U' :=
    funext fun I => propext <| and_congr_right fun hI => forall₂_congr fun T hT => h' T (hT.2.trans hI)
  simp only [maxIntervals, e]

theorem mem_maxIntervals_iff_of_upper {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α}
    (I : NonemptyInterval (Set α)) : I ∈ maxIntervals U C ↔ I.fst ∈ Grounds U C ∧ I.snd = C := by
  constructor
  · intro hI
    have hC : I.fst ⊆ C := I.fst_le_snd.trans hI.1.1
    have key : ∀ T ⊆ I.fst, T ∈ U → I.fst ⊆ T ∧ C ⊆ I.snd := fun T hT hTU =>
      hI.2 (y := ⟨(T, C), hT.trans hC⟩) ⟨subset_rfl, fun V hV => hU hV.1 hTU⟩ ⟨hT, hI.1.1⟩
    have hf : I.fst ∈ U := hI.1.2 ⟨le_rfl, I.fst_le_snd⟩
    exact ⟨⟨hC, hf, fun T hT hTU => hT.2 (key T hT.1 hTU).1⟩, hI.1.1.antisymm (key _ subset_rfl hf).2⟩
  · rintro ⟨hg, hs⟩
    refine ⟨⟨hs.subset, fun V hV => hU hV.1 hg.2.1⟩, fun J hJ hle => ⟨?_, hJ.1.trans hs.superset⟩⟩
    by_contra hn
    exact hg.2.2 _ ⟨hle.1, hn⟩ (hJ.2 ⟨le_rfl, J.fst_le_snd⟩)

end Cascade.Withdrawal
