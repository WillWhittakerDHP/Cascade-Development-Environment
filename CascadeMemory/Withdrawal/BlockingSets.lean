import CascadeMemory.Withdrawal.SurvivalDepth
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Sum

/-!
# Blocking sets under at most `h` withdrawals

`SurvivalDepth.sameAtDepth_iff` compares two blocking sets of one case.  Applied at every case of a base, it says when
two records leave the same family after every withdrawal of at most `h` documents, a document holding any number of
sources (`family_upTo_iff`; with `doc = id` the sources themselves are withdrawn).  The comparison is then between sets
of blocking documents.

On a finite set of `n` sources there are `∑ j ≤ h, C(n, j)` classes of blocking sets, and one more when `h < n`
(`ncard_range_remains`).  `corrections_upTo_iff` compares cases that reopen when a set of at most `h` corrections
contains the ones the case needs (`A`) and misses the ones that block it (`A'`); with `A'` and `B'` empty this is
`sameAtDepth_iff`.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.SurvivalDepth

theorem survives_documents_iff {S P X D : Type*} [DecidableEq D] (doc : S → D) (R : Finset (S × P))
    (holds : P → X → Prop) (x : X) (W : Finset D) :
    (∀ e ∈ R, doc e.1 ∉ W → holds e.2 x) ↔ (blockers R holds x).image doc ⊆ W := by
  classical
  simp only [blockers, Finset.subset_iff, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro h _ ⟨_, ⟨e, ⟨he, hx⟩, rfl⟩, rfl⟩
    exact by_contra fun hW => hx (h e he hW)
  · exact fun h e he hW => by_contra fun hx => hW (h ⟨_, ⟨e, ⟨he, hx⟩, rfl⟩, rfl⟩)

theorem sep_subset_upTo_iff {S X : Type*} (h : ℕ) (Γ : Set X) (b b' : X → Finset S) :
    (∀ W : Finset S, W.card ≤ h → {x ∈ Γ | b x ⊆ W} = {x ∈ Γ | b' x ⊆ W}) ↔
      ∀ x ∈ Γ, b x = b' x ∨ (h < (b x).card ∧ h < (b' x).card) := by
  simp only [← sameAtDepth_iff, SameAtDepth, Set.ext_iff, Set.mem_sep_iff, and_congr_right_iff]
  exact ⟨fun H x hx W hW => H W hW x hx, fun H W hW x hx => H x hx W hW⟩

theorem family_upTo_iff {S P X D : Type*} [DecidableEq D] (doc : S → D) (R R' : Finset (S × P))
    (holds : P → X → Prop) (Γ : Set X) (h : ℕ) :
    (∀ W : Finset D, W.card ≤ h →
      {x ∈ Γ | ∀ e ∈ R, doc e.1 ∉ W → holds e.2 x} = {x ∈ Γ | ∀ e ∈ R', doc e.1 ∉ W → holds e.2 x}) ↔
    ∀ x ∈ Γ, (blockers R holds x).image doc = (blockers R' holds x).image doc ∨
      (h < ((blockers R holds x).image doc).card ∧ h < ((blockers R' holds x).image doc).card) := by
  simp only [survives_documents_iff, sep_subset_upTo_iff]

theorem corrections_upTo_iff {α : Type*} {A A' B B' : Finset α} (hA : Disjoint A A') (hB : Disjoint B B') (h : ℕ) :
    (∀ D : Finset α, D.card ≤ h → (A ⊆ D ∧ Disjoint D A' ↔ B ⊆ D ∧ Disjoint D B')) ↔
      (A = B ∧ A' = B') ∨ (h < A.card ∧ h < B.card) ∨ (A = B ∧ A.card = h) := by
  classical
  constructor
  · intro H
    by_cases ha : A.card ≤ h
    · have hBA := ((H A ha).1 ⟨subset_rfl, hA⟩).1
      obtain rfl := hBA.antisymm ((H B ((Finset.card_le_card hBA).trans ha)).2 ⟨subset_rfl, hB⟩).1
      rcases ha.eq_or_lt with e | hlt
      · exact .inr (.inr ⟨rfl, e⟩)
      refine .inl ⟨rfl, Finset.ext fun x => ?_⟩
      have := H (insert x B) ((Finset.card_insert_le _ _).trans hlt)
      simpa [Finset.disjoint_insert_left, hA, hB, not_iff_not] using this
    · refine .inr (.inl ⟨not_le.1 ha, not_le.1 fun hb => ha ?_⟩)
      exact (Finset.card_le_card ((H B hb).2 ⟨subset_rfl, hB⟩).1).trans hb
  · have small {A D : Finset α} (hD : D.card ≤ h) (hc : h < A.card) : ¬ A ⊆ D :=
      fun hs => (Finset.card_le_card hs).not_gt (hD.trans_lt hc)
    rintro (⟨rfl, rfl⟩ | ⟨ha, hb⟩ | ⟨rfl, e⟩) D hD
    · rfl
    · simp [small hD ha, small hD hb]
    · refine and_congr_right fun hs => ?_
      obtain rfl := Finset.eq_of_subset_of_card_le hs (hD.trans e.ge)
      exact iff_of_true hA hB

theorem ncard_range_remains (α : Type*) [Fintype α] (h : ℕ) :
    (Set.range fun (A : Finset α) (D : {D : Finset α // D.card ≤ h}) => ∃ i ∈ A, i ∉ D.1).ncard =
      ∑ j ∈ Finset.range (h + 1), (Fintype.card α).choose j + if h < Fintype.card α then 1 else 0 := by
  classical
  set f := fun (A : Finset α) (D : {D : Finset α // D.card ≤ h}) => ∃ i ∈ A, i ∉ D.1
  have hf (A B : Finset α) : f A = f B ↔ A = B ∨ (h < A.card ∧ h < B.card) := by
    rw [← sameAtDepth_iff]
    simp only [f, funext_iff, Subtype.forall, SameAtDepth, eq_iff_iff, ← Finset.not_subset, not_iff_not]
  let s := (Finset.range (h + 1)).biUnion fun j => Finset.powersetCard j (Finset.univ : Finset α)
  have hs {A : Finset α} : A ∈ s ↔ A.card ≤ h := by simp [s]
  have hc : (s.image f).card = ∑ j ∈ Finset.range (h + 1), (Fintype.card α).choose j := by
    rw [Finset.card_image_of_injOn fun A hA B _ e => ((hf A B).1 e).resolve_right fun k => k.1.not_ge (hs.1 hA),
      Finset.card_biUnion fun i _ j _ hij => Finset.pairwise_disjoint_powersetCard _ hij]
    simp
  split_ifs with hn
  · have hu : f Finset.univ ∉ s.image f := fun hm => by
      obtain ⟨A, hA, e⟩ := Finset.mem_image.1 hm
      rcases (hf _ _).1 e with rfl | k
      exacts [hn.not_ge (hs.1 hA), k.1.not_ge (hs.1 hA)]
    rw [← hc, ← Finset.card_insert_of_notMem hu, ← Set.ncard_coe_finset]
    congr 1
    ext g
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨A, rfl⟩
      by_cases hA : A.card ≤ h
      · exact .inr ⟨A, hs.2 hA, rfl⟩
      · exact .inl ((hf _ _).2 (.inr ⟨not_le.1 hA, hn⟩))
    · rintro (rfl | ⟨A, -, rfl⟩) <;> exact ⟨_, rfl⟩
  · rw [add_zero, ← hc, ← Set.ncard_coe_finset, Finset.coe_image, ← Set.image_univ]
    congr 2
    exact (Set.eq_univ_of_forall fun A => hs.2 (A.card_le_univ.trans (not_lt.1 hn))).symm

end Cascade.Withdrawal.SurvivalDepth
