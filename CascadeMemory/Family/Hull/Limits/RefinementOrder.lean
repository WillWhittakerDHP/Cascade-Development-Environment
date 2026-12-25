import CascadeMemory.Support.Relevance.DuplicatePremises

/-!
# Descriptions of a family that are not ordered by refinement

The supports of an exclusion, and so their hull, do not determine the admitted family: a premise in no support can still
rule situations out (`supportFam_eq_fam_ne`).  Nor does the family determine the supports or their hull
(`Support.Relevance.supportFam_duplicate`), so neither description refines the other.  Likewise the pairs (response set,
observation) that occur in a family do not say which situations have which response set (`joint_eq_indexed_ne`).

What does hold is that the support family is the coarsest description that answers every withdrawal from a complete
catalogue (`Withdrawal.Survival.supports_coarsest`).
-/

set_option autoImplicit false

namespace Cascade.Family.Hull.Limits.RefinementOrder

open _root_.Organization.Incidence Cascade.Support ResponseSets

/-- The premise `false` says that the first coordinate is true, the premise `true` that the second is. -/
def prem (p : Bool) (m : Bool × Bool) : Prop := (if p then m.2 else m.1) = true

theorem supportFam_eq_fam_ne :
    supportFam Set.univ prem Prod.fst {false} {false} = supportFam Set.univ prem Prod.fst {false} Set.univ ∧
      fam Set.univ prem {false} ≠ fam Set.univ prem Set.univ := by
  have hx (S : Set Bool) : Excludes Set.univ prem Prod.fst {false} S ↔ false ∈ S := by
    refine ⟨fun h => by_contra fun hS => h (false, true) ⟨trivial, fun p hp => ?_⟩ rfl, fun h m hm => ?_⟩
    · cases p
      exacts [(hS hp).elim, rfl]
    · simpa [prem] using hm.2 false h
  have hs {C : Set Bool} (hC : false ∈ C) : supportFam Set.univ prem Prod.fst {false} C = {{false}} := by
    ext S
    simp only [supportFam, IsSupport, hx, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hS, hmin⟩
      by_contra hne
      exact hmin {false} ((Set.singleton_subset_iff.2 hS).ssubset_of_ne (Ne.symm hne)) rfl
    · rintro rfl
      exact ⟨Set.singleton_subset_iff.2 hC, rfl, fun T hT => by simp [Set.ssubset_singleton_iff.1 hT]⟩
  refine ⟨(hs rfl).trans (hs trivial).symm, fun h => ?_⟩
  have := h.subset (show (true, false) ∈ _ from ⟨trivial, by simp [prem]⟩)
  simpa [prem] using this.2 true trivial

theorem joint_eq_indexed_ne {M A O : Type} (R : M → A → Prop) (o : M → O) {m m' : M} (hne : m ≠ m')
    (hR : wholesOf R m = wholesOf R m') (ho : o m = o m') :
    (fun m => (wholesOf R m, o m)) '' {m} = (fun m => (wholesOf R m, o m)) '' {m, m'} ∧
      (fun m => (m, wholesOf R m)) '' {m} ≠ (fun m => (m, wholesOf R m)) '' {m, m'} := by
  refine ⟨by simp [hR, ho], fun h => hne ?_⟩
  obtain ⟨_, rfl, e⟩ := h.symm.subset ⟨m', .inr rfl, rfl⟩
  exact congrArg Prod.fst e

end Cascade.Family.Hull.Limits.RefinementOrder
