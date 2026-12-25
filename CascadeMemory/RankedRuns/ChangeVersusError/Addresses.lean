import CascadeMemory.RankedRuns.ChangeVersusError.Threshold

/-!
# Reports about a part of the subject, or made under a condition

Two reports whose contents exclude each other are reconciled in a run only by a change between their dates or by
declaring one of them false (`mem_or_mem_or_ne_of_disjoint`). If the state gives a value `w k` for each address
`k` (a part of the subject, a condition of exposure, or a pair of both), a report that concerns only the addresses
in `A` is a dated report with content `A.pi S`. Some constant run makes every such report true iff at each address the
reports about it share a value (`exists_constant_consistent_iff`). When staying is free, two satisfiable reports are
decided by comparing the cheapest reconciling change with the error costs, unless they agree at every shared address
(`TwoReport.changed_mostPlausible_iff_overlap`).
A report that can be kept free, read as of another address at a price, or rejected at a price charges every run what a
pair of dated reports does (`cheapest_reading_eq`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W J : Type*} {n : ℕ}

theorem mem_or_mem_or_ne_of_disjoint {r : J → RankedRuns.Report W n} {h : Run W n} {F : Finset J}
    (hF : Consistent r h F) {i j : J} (hd : Disjoint (r i).φ (r j).φ) :
    i ∈ F ∨ j ∈ F ∨ h (r i).t ≠ h (r j).t := by
  rw [hF i, hF j]
  by_contra! H
  exact Set.disjoint_left.1 hd H.1 (H.2.2 ▸ H.2.1)

section Addresses

variable {K : Type*} {X : K → Type*}

theorem exists_constant_consistent_iff (t : J → Fin (n + 1)) (A : J → Set K) (S : J → ∀ k, Set (X k))
    (e : J → ℕ∞) :
    (∃ w : ∀ k, X k, Consistent (fun j => ⟨t j, (A j).pi (S j), e j⟩) (fun _ : Fin (n + 1) => w) ∅) ↔
      ∀ k, ∃ x, ∀ j, k ∈ A j → x ∈ S j k := by
  simp only [Consistent, Finset.notMem_empty, false_iff, not_not, Set.mem_pi]
  exact ⟨fun ⟨w, h⟩ k => ⟨w k, fun j => h j k⟩,
    fun h => (Classical.skolem.1 h).imp fun w hw j k => hw k j⟩

theorem TwoReport.changed_mostPlausible_iff_overlap {c : (∀ k, X k) → (∀ k, X k) → ℕ∞} (hc : ∀ w, c w w = 0)
    {A B : Set K} {S T : ∀ k, Set (X k)} {e e' : ℕ∞} (hS : (A.pi S).Nonempty) (hT : (B.pi T).Nonempty) :
    (∃ h, MostPlausible (law c) (reports (A.pi S) (B.pi T) e e') h ∅) ↔
      (∀ k ∈ A ∩ B, (S k ∩ T k).Nonempty) ∨ gap c (A.pi S) (B.pi T) ≤ min e e' := by
  classical
  have key : (A.pi S ∩ B.pi T).Nonempty ↔ ∀ k ∈ A ∩ B, (S k ∩ T k).Nonempty := by
    refine ⟨fun ⟨w, h, h'⟩ k hk => ⟨w k, h k hk.1, h' k hk.2⟩, fun h => ?_⟩
    obtain ⟨u, hu⟩ := hS
    obtain ⟨v, hv⟩ := hT
    choose x hx using h
    refine ⟨fun k => if hk : k ∈ A ∩ B then x k hk else if k ∈ A then u k else v k, fun k hk => ?_, fun k hk => ?_⟩
    · by_cases hB : k ∈ B
      · simpa [hk, hB] using (hx k ⟨hk, hB⟩).1
      · simpa [hk, hB] using hu k hk
    · by_cases hA : k ∈ A
      · simpa [hk, hA] using (hx k ⟨hA, hk⟩).2
      · simpa [hA] using hv k hk
  rw [← key, changed_mostPlausible_iff_of_refl hc hS hT, or_iff_right_of_imp]
  exact fun ⟨w, h, h'⟩ => (gap_eq_zero_of_refl hc h h').trans_le zero_le

end Addresses

open Classical in
theorem cheapest_reading_eq (t : Fin (n + 1)) (φ φ' : Set W) (a e : ℕ∞) (h : Run W n) :
    min (if h t ∈ φ then 0 else ⊤) (min (if h t ∈ φ' then a else ⊤) e) =
      pen ⟨t, φ, min a e⟩ h + pen ⟨t, φ ∪ φ', e - min a e⟩ h := by
  by_cases h1 : h t ∈ φ <;> by_cases h2 : h t ∈ φ' <;>
    simp [pen, h1, h2, add_tsub_cancel_of_le]

end Cascade.RankedRuns
