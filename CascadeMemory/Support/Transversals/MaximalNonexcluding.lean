import CascadeMemory.Support.Transversals.RelevantPremises
import CascadeMemory.Withdrawal.Exclusion

/-!
# Relevance from maximal non-excluding sets

For an upward-closed family of sets of premises and a finite catalogue, a premise lies in some ground exactly when some
maximal non-member omits it (`mem_ground_iff_maximal`).  For the family of excluding sets this says when a premise is
relevant.

Over a listed background the maximal non-excluding sets are the largest sets of premises true together at an unwanted
situation.  So relevance is decided by the premise values at the listed situations and a comparison of each pair of
unwanted situations (`relevant_listed_iff`), and essentiality without comparing situations (`essential_listed_iff`).
-/

set_option autoImplicit false

namespace Cascade.Support.Transversals

open Withdrawal

theorem mem_ground_iff_maximal {α : Type} {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hC : C.Finite) {p : α} :
    (∃ S ∈ Grounds U C, p ∈ S) ↔ ∃ B ⊆ C, p ∈ C \ B ∧ B ∉ U ∧ ∀ r ∈ C \ B, insert r B ∈ U := by
  constructor
  · rintro ⟨S, ⟨hSC, hS⟩, hp⟩
    have hfin : {B | B ⊆ C ∧ B ∉ U}.Finite := hC.finite_subsets.subset fun _ h => h.1
    obtain ⟨B, hSB, hB⟩ := hfin.exists_le_maximal (a := S \ {p})
      ⟨Set.sdiff_subset.trans hSC, hS.2 _ (Set.sdiff_singleton_ssubset.2 hp)⟩
    refine ⟨B, hB.1.1, ⟨hSC hp, fun hpB => hB.1.2 (hU (fun r hr => ?_) hS.1)⟩, hB.1.2, fun r hr => ?_⟩
    · by_cases h : r = p
      · exact h ▸ hpB
      · exact hSB ⟨hr, h⟩
    · by_contra h
      exact hr.2 (hB.2 ⟨Set.insert_subset hr.1 hB.1.1, h⟩ (Set.subset_insert r B) (Set.mem_insert r B))
  · rintro ⟨B, hBC, hp, hB, hins⟩
    obtain ⟨S, hS, hSB⟩ :=
      (mem_iff_ground_sub hU (minComplete_of_finite U hC) (Set.insert_subset hp.1 hBC)).1 (hins p hp)
    exact ⟨S, hS, by_contra fun h => hB (hU ((Set.subset_insert_iff_of_notMem h).1 hSB) hS.2.1)⟩

variable {M A P : Type} (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool) (C : List P) (p : P)

theorem relevant_listed_iff :
    Relevant {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {r | r ∈ C} p ↔
      p ∈ C ∧ ∃ m ∈ bs, X (q m) = true ∧ prem p m = false ∧ ∀ m' ∈ bs, X (q m') = true →
        (∀ r ∈ C, prem r m = true → prem r m' = true) → ∀ r ∈ C, prem r m' = true → prem r m = true := by
  have hv (m m' : M) : viol (fun p m => prem p m = true) {r | r ∈ C} m' ⊆
      viol (fun p m => prem p m = true) {r | r ∈ C} m ↔
      ∀ r ∈ C, prem r m = true → prem r m' = true :=
    ⟨fun h r hr hm => by_contra fun hn => (h ⟨hr, hn⟩).2 hm, fun h r hr => ⟨hr.1, fun hm => hr.2 (h r hr.1 hm)⟩⟩
  rw [relevant_iff_mem_minimal_viol C.finite_toSet]
  constructor
  · rintro ⟨V, ⟨⟨m, hm, hX, rfl⟩, hmin⟩, hp⟩
    exact ⟨hp.1, m, hm, hX, by simpa using hp.2, fun m' hm' hX' h =>
      (hv m' m).1 (hmin ⟨m', hm', hX', rfl⟩ ((hv m m').2 h))⟩
  · rintro ⟨hp, m, hm, hX, hpm, h⟩
    refine ⟨_, ⟨⟨m, hm, hX, rfl⟩, ?_⟩, hp, by simp [hpm]⟩
    rintro _ ⟨m', hm', hX', rfl⟩ hle
    exact (hv m' m).2 (h m' hm' hX' ((hv m m').1 hle))

theorem essential_listed_iff :
    Essential {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {r | r ∈ C} p ↔
      p ∈ C ∧ excludesB bs prem q X C = true ∧ ∃ m ∈ bs, X (q m) = true ∧ ∀ r ∈ C, r ≠ p → prem r m = true := by
  rw [Essential, not_excludes_diff_iff, excludesB_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun m => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h r hr hne => by_contra fun hn => hne (h ⟨hr, hn⟩), fun h r hr => ?_⟩
  exact by_contra fun hne => hr.2 (h r hr.1 hne)

end Cascade.Support.Transversals
