import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import CascadeMemory.Withdrawal.Core
import CascadeMemory.Withdrawal.Infinite

open Cascade.Withdrawal (IsGround Grounds SameFuture infSets)
open Cascade.Family.UpperSets.Boundary (maximalsCompl exists_le_maximal_of_not_mem)

/-!
# Boundary cases of futures under restriction, and duality on a finite carrier

For a family `U : Set (Set α)`, `Cascade.Withdrawal.SameFuture U Γ Γ'` says that every meet leaves `Γ` and `Γ'` both
in `U` or both outside.  It is the coarsest meet-stable, membership-preserving relation (`le_sameFuture`) and
determines the minimal elements with no hypothesis (`SameFuture.grounds_eq`); the converse holds for upward-closed
families on complete sets (`sameFuture_iff_grounds_eq`, from the one-sided `future_le_iff_grounds_subset`).
Restriction futures are that relation at an issue (`RestrictionFutures.lean`), withdrawal futures that relation at
the excluding catalogues (`Withdrawal/Survival/Futures.lean`).

* The converse needs completeness and upward closure (`upper_needed`).  For completeness, the infinite sets of naturals
  have no minimal member (`Withdrawal.grounds_infSets`), although `Set.univ` is one of them and `∅` is not; they are
  the complement of the finite sets (`Restriction.finIssue_compl`), for which this is
  `RestrictionFutures.finIssue_Obs_eq_not_rfut`.
* On a finite carrier an upward-closed family is determined by its minimal members, and also by its maximal non-members
  (`Family.UpperSets.Boundary.minimals_inj`, `Family.UpperSets.Boundary.maximalsCompl_inj`); its members are the sets
  contained in no maximal non-member (`mem_iff_forall_maxOut`).
-/

namespace Cascade.Inquiry.RestrictionFutures.MeetFutures

section General

variable {α : Type}

theorem isGround_iff_minimal (U : Set (Set α)) (S : Set α) :
    IsGround U S ↔ Minimal (· ∈ U) S :=
  Set.minimal_iff_forall_ssubset.symm

end General

/-! ### Upward closure is needed for the converse -/

theorem upper_needed :
    ¬ IsUpperSet ({{true}} : Set (Set Bool)) ∧
    Grounds ({{true}} : Set (Set Bool)) {true} = Grounds {{true}} Set.univ ∧
      ¬ SameFuture ({{true}} : Set (Set Bool)) {true} Set.univ := by
  have huniv : (Set.univ : Set Bool) ≠ {true} := fun h => by
    have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at this
  refine ⟨fun h => huniv (h (Set.subset_univ {true}) rfl), ?_, fun h => ?_⟩
  · ext S
    simp only [Grounds, Set.mem_ofPred_eq, Set.subset_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨(Set.mem_singleton_iff.1 h.1).le, h⟩
  · have := h.mem_iff.1 rfl
    exact huniv this

/-! ## Duality on a finite carrier: minimal members versus maximal non-members -/

section Duality

variable {α : Type}

theorem mem_iff_forall_maxOut [Finite α] {U : Set (Set α)} (hup : IsUpperSet U) (T : Set α) :
    T ∈ U ↔ ∀ M ∈ maximalsCompl U, (T ∩ Mᶜ).Nonempty := by
  constructor
  · intro hT M hM
    by_contra hne
    apply hM.1
    refine hup (fun x hx => ?_) hT
    by_contra hxM
    exact hne ⟨x, hx, hxM⟩
  · intro h
    by_contra hT
    obtain ⟨M, hM, hTM⟩ := exists_le_maximal_of_not_mem hT
    obtain ⟨x, hx, hxM⟩ := h M hM
    exact hxM (hTM hx)

end Duality

/-! ## The finite sets and the infinite sets of naturals -/

namespace Restriction

open _root_.Inquiry.Resolution Issues.MentionSome RestrictionFutures

variable {W : Type}

theorem finIssue_compl : (finIssue : Set (Set ℕ))ᶜ = infSets := by
  ext s; simp [finIssue, infSets]

end Restriction

end Cascade.Inquiry.RestrictionFutures.MeetFutures
