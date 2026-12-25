import CascadeMemory.Family.UpperSets.IdentificationCost
import CascadeMemory.Family.UpperSets.SpernerBoundary
import CascadeMemory.Family.UpperSets.SymmetricChains

/-!
# The worst case of identifying an upper set

On the subsets of an `n`-set, `choose n (n/2) + choose n (n/2+1)` comparisons identify an unknown upper set, and fewer
do not (`settleable_upperSets_iff`).  This is the largest number of comparisons that a single upper set needs
(`SpernerBoundary.exists_determining_le`, `SpernerBoundary.middle_threshold_teaching`).

* Lower bound: at the middle threshold every member of the boundary can be flipped alone (`isUpperSet_diff_minimal`,
  `isUpperSet_insert_maximal`), so all of it has to be asked.
* Upper bound: ask along symmetric chains, shortest first.  Of three sets on a chain the results on shorter chains
  already settle the largest or the smallest, through the relative complement of the middle one, so at most two on each
  chain are asked.

There are at least `2 ^ choose n (n/2)` upper sets, one for each family of `n/2`-sets (`two_pow_choose_le_ncard`).  The
upper bound `3 ^ choose n (n/2)` on their number is stated without proof (`ncard_upperSets_le`).

On a single `U` the cost can exceed the size of its boundary: in a finite bounded order with at least two elements,
every strategy spends at least two comparisons on some upper set whose boundary has one member
(`exists_boundary_lt_cost`).

`Cascade.Family.UpperSets.settleable_upperSets_iff` is the theorem of V. K. Korobkov, *O monotonnykh funktsiyakh algebry
logiki* (On monotone functions of the algebra of logic), Problemy Kibernetiki 13 (1965), 5-28, for the lower bound and
of Hansel 1966 (SRC-0129) for the upper, whole, as reported by SRC-0135 (arXiv 2411.19833v2, p. 2) and by SRC-0154
(arXiv 2611.13062v1, section 5.1, pp. 87-88).
`Cascade.Family.UpperSets.ncard_upperSets_le` is attributed to Hansel (SRC-0129), which is not read here.
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets

open Boundary Settling Settling.BlockSensitivity Finset
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

theorem settleable_add_card {X Y : Type} {R : Set X → Y → Prop} {m : ℕ} (D : Finset X) {Γ : Set (Set X)}
    (h : ∀ Γ' ⊆ Γ, (∀ K ∈ D, ∀ U ∈ Γ', K ∈ U → ∀ V ∈ Γ', K ∈ V) → Settleable R (fun K U => K ∈ U) Set.univ m Γ') :
    Settleable R (fun K U => K ∈ U) Set.univ (m + #D) Γ := by
  rw [← Finset.length_toList]
  exact settleable_add (Q := fun U (V : Set X) => ∀ K ∈ D, (K ∈ U) = (K ∈ V))
    (FreeAccess.settleable_readAll _ _ _ D.toList (by simp) Γ fun U _ =>
      ⟨U, fun _ _ h K hK => h K (by simpa using hK)⟩) fun V => h _ (Set.sep_subset ..)
        fun K hK U hU hKU W hW => (hW.2 K hK).mpr ((hU.2 K hK).mp hKU)

variable {α : Type} [Fintype α]

theorem settleable_upperSets_iff (m : ℕ) :
    Settleable (fun U y => U = y) (fun K U => K ∈ U) Set.univ m {U : Set (Finset α) | IsUpperSet U} ↔
      (Fintype.card α).choose (Fintype.card α / 2) + (Fintype.card α).choose (Fintype.card α / 2 + 1) ≤ m := by
  classical
  set n := Fintype.card α with hn
  constructor
  · rintro ⟨σ, hw, hσ⟩
    have h := (boundary_subset_asked hσ (SpernerBoundary.isUpperSet_threshold (α := α) (n / 2 + 1))).2.trans
      (branch_within _ _ σ m _ hw).1
    rwa [← SpernerBoundary.middle_threshold_eq (α := α)]
  · obtain ⟨b, h⟩ := exists_symmetricChains (univ : Finset α)
    simp only [subset_univ, true_and, forall_const, card_univ, ← hn] at h
    let w (T : Finset α) : Finset (Finset α) := {K ∈ ({K | #K = n / 2 ∨ #K = n / 2 + 1} : Finset _) | b K = T}
    have key (𝒯 : Finset (Finset α)) : ∀ Γ : Set (Set (Finset α)), (∀ U ∈ Γ, IsUpperSet U) →
        (∀ K, b K ∉ 𝒯 → ∀ U ∈ Γ, K ∈ U → ∀ V ∈ Γ, K ∈ V) →
          Settleable (fun U y => U = y) (fun K U => K ∈ U) Set.univ (∑ T ∈ 𝒯, #(w T)) Γ := by
      refine Finset.induction_on_max_value (fun T => #T) 𝒯 (fun Γ _ hc => ?_) fun T 𝒯 hT hmax ih Γ hΓ hc => ?_
      · rw [sum_empty, settleable_zero_iff]
        obtain rfl | ⟨U, hU⟩ := Γ.eq_empty_or_nonempty
        · exact ⟨∅, by simp⟩
        · exact ⟨U, fun V hV => Set.ext fun K =>
            ⟨fun h => hc K (by simp) V hV h U hU, fun h => hc K (by simp) U hU h V hV⟩⟩
      · let D : Finset (Finset α) := {K | b K = T ∧ (∃ U ∈ Γ, K ∈ U) ∧ ∃ V ∈ Γ, K ∉ V}
        have hD : #D ≤ #(w T) := by
          have three {K L M} (hK : K ∈ D) (hL : L ∈ D) (hM : M ∈ D) (hKL : #K < #L) (hLM : #L < #M) : False := by
            obtain ⟨-, rfl, ⟨U, hU, hKU⟩, -⟩ := mem_filter.1 hK
            obtain ⟨-, eL, -⟩ := mem_filter.1 hL
            obtain ⟨-, eM, -, V, hV, hMV⟩ := mem_filter.1 hM
            have hbK := card_le_card (h K).1.1
            have hM' := (h M).1.2
            rw [eM] at hM'
            obtain ⟨K', eK', cK'⟩ := (h K).2.2.1 (#L - 1) (by omega) (by omega)
            obtain ⟨M', eM', cM'⟩ := (h K).2.2.1 (#L + 1) (by omega) (by omega)
            have hN := (h K').2.2.2 L M' (eL.trans eK'.symm) (eM'.trans eK'.symm) (by omega) cM'
            have hN' : b (K' ∪ (M' \ L)) ∉ insert (b K) 𝒯 := fun hm => by
              rw [eK'] at hN
              rcases mem_insert.1 hm with e | hm
              · rw [e] at hN; omega
              · have := hmax _ hm; omega
            have h1 : K ⊆ K' ∪ (M' \ L) := ((h K).2.1 K' eK' (by omega)).trans subset_union_left
            have h2 : K' ∪ (M' \ L) ⊆ M :=
              (union_subset ((h K').2.1 M' (eM'.trans eK'.symm) (by omega)) sdiff_subset).trans
              ((h M').2.1 M (eM.trans eM'.symm) (by omega))
            exact hMV (hΓ V hV h2 (hc _ hN' U hU (hΓ U hU h1 hKU) V hV))
          obtain h0 | h0 := D.eq_empty_or_nonempty
          · simp [h0]
          obtain ⟨K, hK, hKm⟩ := exists_min_image D card h0
          obtain ⟨L, hL, hLm⟩ := exists_max_image D card h0
          have eK := (mem_filter.1 hK).2.1
          have eL := (mem_filter.1 hL).2.1
          have eq {M N} (hM : b M = T) (hN : b N = T) (e : #M = #N) : M = N :=
            eq_of_subset_of_card_le ((h M).2.1 N (hN.trans hM.symm) e.le) e.ge
          have hKL : D ⊆ {K, L} := fun M hM => by
            have eM := (mem_filter.1 hM).2.1
            have := hKm M hM; have := hLm M hM
            by_cases h1 : #K = #M
            · simp [eq eK eM h1]
            by_cases h2 : #M = #L
            · simp [eq eM eL h2]
            exact (three hK hM hL (by omega) (by omega)).elim
          have h1 := card_le_card (h K).1.1
          have h2 := (h L).1.2
          have hKL' := hKm L hL
          rw [eK] at h1
          rw [eL] at h2
          obtain ⟨A, eA, cA⟩ := (h K).2.2.1 (n / 2) (by rw [eK]; omega) (by rw [eK]; omega)
          by_cases hlt : #K = #L
          · rw [eq eK eL hlt, pair_eq_singleton] at hKL
            exact (card_le_card hKL).trans (card_pos.2 ⟨A, by simp [w, cA, eA, eK]⟩)
          · obtain ⟨B, eB, cB⟩ := (h K).2.2.1 (n / 2 + 1) (by rw [eK]; omega) (by rw [eK]; omega)
            have hAB : A ≠ B := fun e => by rw [e] at cA; omega
            exact (card_le_card hKL).trans (card_le_two.trans (card_pair hAB ▸ card_le_card (by
              simp [w, insert_subset_iff, cA, cB, eA, eB, eK])))
        rw [sum_insert hT, add_comm]
        refine settleable_mono _ _ subset_rfl (Nat.add_le_add_left hD _) subset_rfl
          (settleable_add_card D fun Γ' hs hD' => ih Γ' (fun U hU => hΓ U (hs hU)) fun K hK U hU hKU V hV => ?_)
        by_cases hKT : b K = T
        · by_contra hKV
          exact hKV (hD' K (by simpa [D] using ⟨hKT, ⟨U, hs hU, hKU⟩, V, hs hV, hKV⟩) U hU hKU V hV)
        · exact hc K (by simp [hKT, hK]) U (hs hU) hKU V (hs hV)
    intro hm
    refine settleable_mono _ _ subset_rfl (le_trans (le_of_eq ?_) hm) subset_rfl (key univ _ (fun _ h => h) (by simp))
    rw [← card_eq_sum_card_fiberwise (f := b) (fun _ _ => mem_univ _), filter_or, card_union_of_disjoint
      (disjoint_filter.2 fun K _ h h' => by omega), ← Fintype.card_finset_len, ← Fintype.card_finset_len,
      Fintype.card_subtype, Fintype.card_subtype]

theorem two_pow_choose_le_ncard (r : ℕ) :
    2 ^ (Fintype.card α).choose r ≤ {U : Set (Finset α) | IsUpperSet U}.ncard := by
  classical
  let f (𝒜 : Finset (Finset α)) : Set (Finset α) := {K | r < #K ∨ K ∈ 𝒜}
  have hf : Set.InjOn f ((powersetCard r univ).powerset : Finset (Finset (Finset α))) := fun 𝒜 h𝒜 ℬ hℬ e => by
    ext K
    have hK := Set.ext_iff.1 e K
    by_cases hr : #K = r
    · simpa [f, hr] using hK
    · exact iff_of_false (fun h => hr (mem_powersetCard.1 (mem_powerset.1 (mem_coe.1 h𝒜) h)).2)
        fun h => hr (mem_powersetCard.1 (mem_powerset.1 (mem_coe.1 hℬ) h)).2
  rw [← card_univ, ← card_powersetCard, ← card_powerset, ← Set.ncard_coe_finset, ← hf.ncard_image]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨𝒜, h𝒜, rfl⟩ K L hKL (hK | hK)
  · exact .inl (hK.trans_le (card_le_card hKL))
  · have hr := (mem_powersetCard.1 (mem_powerset.1 h𝒜 hK)).2
    rcases (card_le_card hKL).lt_or_eq with h | h
    exacts [.inl (hr ▸ h), .inr (eq_of_subset_of_card_le hKL h.ge ▸ hK)]

def ncard_upperSets_le : Cascade.Wanted :=
  ⟨∀ n : ℕ, {U : Set (Finset (Fin n)) | IsUpperSet U}.ncard ≤ 3 ^ n.choose (n / 2)⟩

theorem exists_boundary_lt_cost {X : Type} [PartialOrder X] [BoundedOrder X] [Nontrivial X] [Finite X]
    {σ : Tree X Prop (Set X)} (hσ : settles (fun U y => U = y) (fun K U => K ∈ U) σ {U | IsUpperSet U}) :
    ∃ U, IsUpperSet U ∧ (boundary U).ncard = 1 ∧ 2 ≤ (branch (fun K U => K ∈ U) σ U).length := by
  have h0 : boundary (∅ : Set X) = {⊤} := by
    ext x; simp [boundary, minimals, maximalsCompl, Minimal, maximal_true]
  have h1 : boundary (Set.univ : Set X) = {⊥} := by
    ext x; simp [boundary, minimals, maximalsCompl, Maximal, minimal_true]
  by_contra! hc
  have a0 := (boundary_subset_asked hσ isUpperSet_empty).1 (h0.symm.subset rfl)
  have a1 := (boundary_subset_asked hσ isUpperSet_univ).1 (h1.symm.subset rfl)
  have l0 := hc _ isUpperSet_empty (by simp [h0])
  have l1 := hc _ isUpperSet_univ (by simp [h1])
  cases σ with
  | done y => simp [asked, branch, Tree.path] at a0
  | ask i k =>
    have hnil {l : List X} (h : (i :: l).length < 2) : l = [] := List.length_eq_zero_iff.1 (by simpa using h)
    simp only [asked, branch, Tree.path] at a0 a1 l0 l1
    rw [hnil l0] at a0
    rw [hnil l1] at a1
    exact top_ne_bot ((List.mem_singleton.1 a0).trans (List.mem_singleton.1 a1).symm)

end Cascade.Family.UpperSets
