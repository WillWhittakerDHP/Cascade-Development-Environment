import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-!
# Symmetric chains with relative complements on shorter chains

The subsets of an `n`-set split into chains, each with one member of every size from some `r` to `n - r`, in such a way
that for consecutive `K ⊂ L ⊂ M` on a chain the relative complement `K ∪ (M \ L)` of `L` lies on a chain two shorter
(`exists_symmetricChains`).  There `b K` names the chain of `K`, a chain with one member of every size from `#(b K)` to
`n - #(b K)`.  The chains come from recursion: `C₀ ⊂ … ⊂ C_k` and a new point `x` give `C₀ ⊂ … ⊂ C_k ⊂ C_k ∪ {x}` and,
for `k ≥ 1`, `C₀ ∪ {x} ⊂ … ⊂ C_{k-1} ∪ {x}`.

However the subsets are split into such chains, `choose n p` of the chains have a member of size at most `p`, for
`p ≤ n/2` (`card_symmetricChains`): each of them has exactly one member of size `p`.  So `choose n p - choose n (p-1)`
chains have the `n - 2p + 1` members of sizes `p` to `n - p`, and there are `choose n (n/2)` in all.

`Cascade.Family.UpperSets.exists_symmetricChains`, with the count of `Cascade.Family.UpperSets.card_symmetricChains`, is
the Lemma of Hansel 1966 (SRC-0129), as reported by Ersek Uyanık (SRC-0154, arXiv 2611.13062v1, section 5.2, pp. 89-92).
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets

open Finset

variable {α : Type*} [DecidableEq α]

theorem exists_symmetricChains (S : Finset α) : ∃ b : Finset α → Finset α, ∀ K ⊆ S,
    (b K ⊆ K ∧ #K + #(b K) ≤ #S) ∧
    (∀ L ⊆ S, b L = b K → #K ≤ #L → K ⊆ L) ∧
    (∀ j, #(b K) ≤ j → j + #(b K) ≤ #S → ∃ L ⊆ S, b L = b K ∧ #L = j) ∧
    ∀ L ⊆ S, ∀ M ⊆ S, b L = b K → b M = b K → #L = #K + 1 → #M = #L + 1 → #(b (K ∪ (M \ L))) = #(b K) + 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | insert x S hx ih =>
    obtain ⟨b, h⟩ := ih
    let c (K : Finset α) : Finset α := if x ∈ K then
      if #(K.erase x) + #(b (K.erase x)) = #S then b (K.erase x) else insert x (b (K.erase x)) else b K
    have hn {K} (hK : K ⊆ S) : x ∉ K := fun h => hx (hK h)
    have hbn {K} (hK : K ⊆ S) : x ∉ b K := hn ((h K hK).1.1.trans hK)
    have c0 {K} (hK : K ⊆ S) : c K = b K := if_neg (hn hK)
    have c1 {K} (hK : K ⊆ S) (ht : #K + #(b K) = #S) : c (insert x K) = b K := by simp [c, hn hK, ht]
    have c2 {K} (hK : K ⊆ S) (ht : #K + #(b K) ≠ #S) : c (insert x K) = insert x (b K) := by simp [c, hn hK, ht]
    have hi {K L} (hK : K ⊆ S) (hL : L ⊆ S) (e : insert x (b K) = insert x (b L)) : b K = b L := by
      rw [← erase_insert (hbn hK), e, erase_insert (hbn hL)]
    have hne {K L} (hK : K ⊆ S) : b K ≠ insert x (b L) := fun e => hbn hK (e ▸ mem_insert_self _ _)
    have hc {K} (hK : K ⊆ S) : #(insert x K) = #K + 1 := card_insert_of_notMem (hn hK)
    have hcb {K} (hK : K ⊆ S) : #(insert x (b K)) = #(b K) + 1 := card_insert_of_notMem (hbn hK)
    have hS := card_insert_of_notMem hx
    have split {K} (hK : K ⊆ insert x S) : ∃ L ⊆ S, (K = L ∧ c K = b L) ∨
        (#L + #(b L) = #S ∧ K = insert x L ∧ c K = b L ∧ #K = #L + 1) ∨
          #L + #(b L) ≠ #S ∧ K = insert x L ∧ c K = insert x (b L) ∧ #K = #L + 1 := by
      by_cases hxK : x ∈ K
      · obtain ⟨L, hL, rfl⟩ : ∃ L ⊆ S, K = insert x L := ⟨_, subset_insert_iff.1 hK, (insert_erase hxK).symm⟩
        by_cases ht : #L + #(b L) = #S
        exacts [⟨L, hL, .inr (.inl ⟨ht, rfl, c1 hL ht, hc hL⟩)⟩, ⟨L, hL, .inr (.inr ⟨ht, rfl, c2 hL ht, hc hL⟩)⟩]
      · have := (subset_insert_iff_of_notMem hxK).1 hK
        exact ⟨K, this, .inl ⟨rfl, c0 this⟩⟩
    have hle {K} (hK : K ⊆ S) := (h K hK).1.2
    have sub {K L} (hK : K ⊆ S) (hL : L ⊆ S) := (h K hK).2.1 L hL
    have up {K} (hK : K ⊆ S) {j} (h1 : #(b K) ≤ j) (h2 : j + #(b K) ≤ #S + 1) :
        ∃ L ⊆ insert x S, c L = b K ∧ #L = j := by
      by_cases hj : j + #(b K) ≤ #S
      · obtain ⟨L, hL, e, e'⟩ := (h K hK).2.2.1 j h1 hj
        exact ⟨L, hL.trans (subset_insert _ _), (c0 hL).trans e, e'⟩
      · have := hle hK; have := card_le_card (h K hK).1.1
        obtain ⟨L, hL, e, e'⟩ := (h K hK).2.2.1 (j - 1) (by omega) (by omega)
        exact ⟨_, insert_subset_insert x hL, (c1 hL (by rw [e]; omega)).trans e, by rw [hc hL]; omega⟩
    refine ⟨c, fun K hK' => ⟨?_, fun L hL' => ?_, ?_, fun L hL' M hM' => ?_⟩⟩ <;>
      obtain ⟨K, hK, ⟨rfl, ck⟩ | ⟨tk, rfl, ck, nk⟩ | ⟨tk, rfl, ck, nk⟩⟩ := split hK' <;> rw [ck]
    · exact ⟨(h _ hK).1.1, by have := hle hK; omega⟩
    · exact ⟨(h K hK).1.1.trans (subset_insert _ _), by omega⟩
    · exact ⟨insert_subset_insert x (h K hK).1.1, by have := hle hK; rw [hcb hK]; omega⟩
    iterate 3
      obtain ⟨L, hL, ⟨rfl, cl⟩ | ⟨tl, rfl, cl, nl⟩ | ⟨tl, rfl, cl, nl⟩⟩ := split hL' <;> rw [cl] <;> intro e i
      · first
        | exact sub hK hL e i
        | (have := hle hL; rw [e] at this; omega)
        | exact absurd e (hne hL)
      · first
        | exact (sub hK hL e (by have := hle hK; rw [e] at tl; omega)).trans (subset_insert _ _)
        | exact insert_subset_insert x (sub hK hL e (by omega))
        | exact absurd e (hne hL)
      · first
        | exact absurd e.symm (hne hK)
        | exact insert_subset_insert x (sub hK hL (hi hL hK e) (by omega))
    · exact fun j => hS ▸ up hK
    · exact fun j => hS ▸ up hK
    · rw [hcb hK, hS]
      intro j h1 h2
      obtain ⟨L, hL, e, e'⟩ := (h K hK).2.2.1 (j - 1) (by omega) (by omega)
      exact ⟨_, insert_subset_insert x hL, by rw [c2 hL (by rw [e]; omega), e], by rw [hc hL]; omega⟩
    all_goals
      obtain ⟨L, hL, ⟨rfl, cl⟩ | ⟨tl, rfl, cl, nl⟩ | ⟨tl, rfl, cl, nl⟩⟩ := split hL' <;>
        obtain ⟨M, hM, ⟨rfl, cm⟩ | ⟨tm, rfl, cm, nm⟩ | ⟨tm, rfl, cm, nm⟩⟩ := split hM' <;>
        rw [cl, cm] <;> intro e e' i j <;>
        try first
        | exact absurd e (hne hL)
        | exact absurd e' (hne hM)
        | exact absurd e.symm (hne hK)
        | exact absurd e'.symm (hne hK)
        | (have := hle hK; have := hle hL; have := hle hM; have := congrArg card e; have := congrArg card e'; omega)
    · have hN := union_subset hK (sdiff_subset (t := L).trans hM)
      rw [c0 hN]; exact (h _ hK).2.2.2 L hL M hM e e' i j
    · have := congrArg card e; have := congrArg card e'
      have hLM := sub hL hM (e'.trans e.symm) (by omega)
      rw [eq_of_subset_of_card_le hLM (by omega), insert_sdiff_of_notMem _ (hn hM), _root_.sdiff_self,
        bot_eq_empty, insert_empty_eq,
        union_comm, ← insert_eq, c2 hK (by omega), hcb hK]
    · have e := hi hL hK e; have e' := hi hM hK e'
      have := congrArg card e'; have := hle hM
      have hKL := sub hK hL e (by omega); have hLM := sub hL hM (e'.trans e.symm) (by omega)
      have hN := union_subset hK (sdiff_subset (t := L).trans hM)
      have h1 := (h K hK).2.2.2 L hL M hM e e' (by omega) (by omega)
      have h2 : #(K ∪ M \ L) = #K + 1 := by
        rw [card_union_of_disjoint (disjoint_sdiff.mono_left hKL), card_sdiff_of_subset hLM]; omega
      rw [insert_sdiff_insert, sdiff_insert_of_notMem (hn hM), insert_union, c2 hN (by omega), hcb hN, hcb hK, h1]

theorem card_symmetricChains {S : Finset α} {b : Finset α → Finset α} (hle : ∀ K ⊆ S, #(b K) ≤ #K)
    (hinj : ∀ K ⊆ S, ∀ L ⊆ S, b K = b L → #K = #L → K = L)
    (hsurj : ∀ K ⊆ S, ∀ j, #(b K) ≤ j → j + #(b K) ≤ #S → ∃ L ⊆ S, b L = b K ∧ #L = j) {p : ℕ} (hp : 2 * p ≤ #S) :
    #{B ∈ S.powerset.image b | #B ≤ p} = (#S).choose p := by
  rw [← card_powersetCard]
  refine (card_bij (fun K _ => b K) (fun K hK => ?_) (fun K hK L hL e => ?_) fun B hB => ?_).symm
  · rw [mem_powersetCard] at hK
    exact mem_filter.2 ⟨mem_image_of_mem _ (mem_powerset.2 hK.1), hK.2 ▸ hle K hK.1⟩
  · rw [mem_powersetCard] at hK hL
    exact hinj K hK.1 L hL.1 e (hK.2.trans hL.2.symm)
  · obtain ⟨hB, hc⟩ := mem_filter.1 hB
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hB
    obtain ⟨L, hL, e, hj⟩ := hsurj K (mem_powerset.1 hK) p hc (by omega)
    exact ⟨L, mem_powersetCard.2 ⟨hL, hj⟩, e⟩

end Cascade.Family.UpperSets
