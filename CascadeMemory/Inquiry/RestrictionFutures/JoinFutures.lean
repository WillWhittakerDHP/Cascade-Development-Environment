import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Withdrawal.Core

/-!
# Futures under addition

Dually to restriction: two sets that agree on membership in `U` after every addition have the same maximal non-members
of `U` above them. The converse holds for an upward-closed `U` when every non-member above either set lies in a
maximal one (`join_iff_maxOuts_eq`), which is automatic on a finite carrier
(`Family.UpperSets.Boundary.exists_le_maximal_of_not_mem`) and cannot be dropped (`maxOuts_not_complete`). For an
upward-closed `U` the minimal additions leading into it serve as well, when every addition that does contains one
(`join_iff_minAdditions_eq`).

Futures under addition for `U` are futures under restriction for the family of the sets whose complement is not in `U`,
at the complements of the two sets (`join_iff_sameFuture_compl`).  The minimal members of that family are the
complements of the maximal non-members of `U` (`isGround_compl_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures.JoinFutures

open Family.UpperSets.Boundary (maximalsCompl)
open Cascade.Withdrawal (Grounds IsGround MinComplete SameFuture mem_iff_ground_sub)

variable {α : Type} {U : Set (Set α)} {Γ Γ' : Set α}

/-- The maximal non-members of `U` above `Γ`. -/
def maxOuts (U : Set (Set α)) (Γ : Set α) : Set (Set α) := {M | Γ ⊆ M ∧ M ∈ maximalsCompl U}

theorem maxOuts_eq_of_join (h : ∀ E, Γ ∪ E ∈ U ↔ Γ' ∪ E ∈ U) : maxOuts U Γ = maxOuts U Γ' := by
  have key {Γ Γ' : Set α} (h : ∀ E, Γ ∪ E ∈ U ↔ Γ' ∪ E ∈ U) : maxOuts U Γ ⊆ maxOuts U Γ' := by
    refine fun M ⟨hM, hO⟩ => ⟨Set.subset_union_left.trans (hO.2 (fun k => hO.1 ?_) Set.subset_union_right), hO⟩
    exact Set.union_eq_right.2 hM ▸ (h M).2 k
  exact (key h).antisymm (key fun E => (h E).symm)

theorem join_iff_maxOuts_eq (hU : IsUpperSet U) (hc : ∀ T, Γ ⊆ T → T ∉ U → ∃ M ∈ maximalsCompl U, T ⊆ M)
    (hc' : ∀ T, Γ' ⊆ T → T ∉ U → ∃ M ∈ maximalsCompl U, T ⊆ M) :
    (∀ E, Γ ∪ E ∈ U ↔ Γ' ∪ E ∈ U) ↔ maxOuts U Γ = maxOuts U Γ' := by
  have key {Γ Γ' : Set α} (hc : ∀ T, Γ ⊆ T → T ∉ U → ∃ M ∈ maximalsCompl U, T ⊆ M)
      (h : maxOuts U Γ = maxOuts U Γ') (E : Set α) (hE : Γ' ∪ E ∈ U) : Γ ∪ E ∈ U := by
    by_contra hn
    obtain ⟨M, hO, hM⟩ := hc _ Set.subset_union_left hn
    have hM' : M ∈ maxOuts U Γ' := h ▸ ⟨Set.subset_union_left.trans hM, hO⟩
    exact hO.1 (hU (Set.union_subset hM'.1 (Set.subset_union_right.trans hM)) hE)
  exact ⟨maxOuts_eq_of_join, fun h E => ⟨key hc' h.symm E, key hc h E⟩⟩

theorem join_iff_minAdditions_eq (hU : IsUpperSet U) (hc : MinComplete {E | Γ ∪ E ∈ U} Set.univ)
    (hc' : MinComplete {E | Γ' ∪ E ∈ U} Set.univ) :
    (∀ E, Γ ∪ E ∈ U ↔ Γ' ∪ E ∈ U) ↔
      Grounds {E | Γ ∪ E ∈ U} Set.univ = Grounds {E | Γ' ∪ E ∈ U} Set.univ := by
  have up (Γ : Set α) : IsUpperSet {E | Γ ∪ E ∈ U} := fun _ _ h => hU (Set.union_subset_union_right Γ h)
  refine ⟨fun h => congrArg (Grounds · _) (Set.ext h), fun h E => ?_⟩
  exact (mem_iff_ground_sub (up Γ) hc E.subset_univ).trans
    (h ▸ (mem_iff_ground_sub (up Γ') hc' E.subset_univ).symm)

theorem join_iff_sameFuture_compl :
    (∀ E, Γ ∪ E ∈ U ↔ Γ' ∪ E ∈ U) ↔ SameFuture {S | Sᶜ ∉ U} Γᶜ Γ'ᶜ := by
  have e (G E : Set α) : Gᶜ ∩ E ∈ {S | Sᶜ ∉ U} ↔ G ∪ Eᶜ ∉ U := by simp
  simp only [SameFuture, e, not_iff_not]
  exact ⟨fun h E => h _, fun h E => by simpa using h Eᶜ⟩

theorem isGround_compl_iff {S : Set α} : IsGround {S | Sᶜ ∉ U} S ↔ Sᶜ ∈ maximalsCompl U := by
  constructor
  · rintro ⟨h, hm⟩
    refine ⟨h, fun T hT hs => ?_⟩
    by_contra hn
    exact hm Tᶜ ⟨Set.compl_subset_comm.1 hs, fun k => hn (Set.subset_compl_comm.1 k)⟩ (by simpa using hT)
  · rintro ⟨h, hm⟩
    exact ⟨h, fun T hT k => hT.2 (Set.compl_subset_compl.1 (hm k (Set.compl_subset_compl.2 hT.1)))⟩

theorem maxOuts_not_complete :
    let U : Set (Set ℕ) := {S | Sᶜ.Finite}
    IsUpperSet U ∧ maxOuts U ∅ = maxOuts U Set.univ ∧ ¬ ∀ E, ∅ ∪ E ∈ U ↔ Set.univ ∪ E ∈ U := by
  intro U
  have h0 (M : Set ℕ) : M ∉ maximalsCompl U := fun ⟨hM, h⟩ => by
    obtain ⟨x, hx⟩ := Set.Infinite.nonempty hM
    refine hx (h (fun k : (insert x M)ᶜ.Finite => hM ?_) (Set.subset_insert x M) (Set.mem_insert x M))
    exact (k.insert x).subset fun y hy => by by_cases e : y = x <;> simp_all
  refine ⟨fun _ _ h hS => Set.Finite.subset hS (Set.compl_subset_compl.2 h), ?_, fun h => ?_⟩
  · simp [maxOuts, h0]
  · have := (h ∅).2 (by simp [U])
    exact Set.infinite_univ (by simpa [U] using this)

end Cascade.Inquiry.RestrictionFutures.JoinFutures
