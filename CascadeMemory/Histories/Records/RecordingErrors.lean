import CascadeMemory.Histories.Records.Alignments

/-!
# Records made with errors

A record that may omit up to `k` of the covered occurrences and contain up to `l` that did not occur cannot tell apart
two histories when each has at most `k + l` covered occurrences the other lacks, and tells apart any others
(`exists_common_record_iff`).  An empty record excludes the histories with more than `k` covered occurrences, and leaves
up to `k` covered occurrences possible in any region, besides all the uncovered ones (`silence_card_le_iff`); so for
`k > 0` it settles of no nonempty region that nothing occurred there (`silence_with_errors_settles_iff`).

In the example `Corroboration` of two reports, every case in which both are true remains possible whichever sources are
faulty (`cases_sub_fallible`), and if either source may be faulty the number of occurrences during `[0, 3]` can be any
number up to 4 (`count_field_fallible`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

variable {T : Type}

/-- `r` can be the record of `h`: it omits at most `k` of the occurrences in `Cov` and has at most `l` entries that are
not such occurrences.  Exact detection is `k = l = 0`; `k = ⊤` lets every occurrence be missed. -/
def MayRecord (Cov : Set T) (k l : ℕ∞) (h r : Set T) : Prop :=
  ((h ∩ Cov) \ r).encard ≤ k ∧ (r \ (h ∩ Cov)).encard ≤ l

theorem exists_split {A : Set T} {k l : ℕ∞} (h : A.encard ≤ k + l) :
    ∃ B ⊆ A, B.encard ≤ k ∧ (A \ B).encard ≤ l := by
  by_cases hk : A.encard ≤ k
  · exact ⟨A, subset_rfl, hk, by simp⟩
  obtain ⟨B, hB, e⟩ := Set.exists_subset_encard_eq (not_le.1 hk).le
  refine ⟨B, hB, e.le, ?_⟩
  rw [← Set.encard_diff_add_encard_of_subset hB, e, add_comm] at h
  exact (ENat.add_le_add_iff_left (ne_top_of_lt (not_le.1 hk))).1 h

theorem exists_common_record_iff {Cov : Set T} {k l : ℕ∞} {h h' : Set T} :
    (∃ r, MayRecord Cov k l h r ∧ MayRecord Cov k l h' r) ↔
      ((h ∩ Cov) \ h').encard ≤ k + l ∧ ((h' ∩ Cov) \ h).encard ≤ k + l := by
  have key : ∀ {h h' r : Set T}, MayRecord Cov k l h r → MayRecord Cov k l h' r →
      ((h ∩ Cov) \ h').encard ≤ k + l := fun {h h' r} a b =>
    (Set.encard_le_encard (t := (h ∩ Cov) \ r ∪ r \ (h' ∩ Cov)) fun x hx => by
      by_cases hr : x ∈ r
      · exact .inr ⟨hr, fun y => hx.2 y.1⟩
      · exact .inl ⟨hx.1, hr⟩).trans ((Set.encard_union_le _ _).trans (add_le_add a.1 b.2))
  refine ⟨fun ⟨r, a, b⟩ => ⟨key a b, key b a⟩, fun ⟨a, b⟩ => ?_⟩
  obtain ⟨A, hA, a₁, a₂⟩ := exists_split a
  obtain ⟨B, hB, b₁, b₂⟩ := exists_split b
  refine ⟨((h ∪ h') ∩ Cov) \ (A ∪ B), ⟨le_trans (Set.encard_le_encard ?_) a₁, le_trans (Set.encard_le_encard ?_) b₂⟩,
    le_trans (Set.encard_le_encard ?_) b₁, le_trans (Set.encard_le_encard ?_) a₂⟩
  all_goals
    intro x hx
    have ha := @hA x
    have hb := @hB x
    simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_union] at *
    tauto

theorem mayRecord_empty_iff {Cov : Set T} {k l : ℕ∞} {h : Set T} :
    MayRecord Cov k l h ∅ ↔ (h ∩ Cov).encard ≤ k := by
  simp [MayRecord]

theorem silence_card_le_iff {Cov S : Set T} {k l j : ℕ∞} :
    (∀ h, MayRecord Cov k l h ∅ → (h ∩ S).encard ≤ j) ↔ (S \ Cov).encard + min k (S ∩ Cov).encard ≤ j := by
  simp only [mayRecord_empty_iff]
  constructor
  · intro H
    obtain ⟨B, hB, e⟩ := Set.exists_subset_encard_eq (min_le_right k (S ∩ Cov).encard)
    have hd : Disjoint (S \ Cov) B := Set.disjoint_left.2 fun x hx hb => hx.2 (hB hb).2
    rw [← e, ← Set.encard_union_eq hd]
    refine le_of_eq_of_le (congrArg _ ?_) (H (S \ Cov ∪ B) ?_)
    · exact (Set.inter_eq_left.2 (Set.union_subset Set.sdiff_subset (hB.trans Set.inter_subset_left))).symm
    · exact (Set.encard_le_encard (s := (S \ Cov ∪ B) ∩ Cov) (t := B)
        fun x ⟨hx, hc⟩ => hx.elim (fun y => (y.2 hc).elim) id).trans (e.trans_le (min_le_left _ _))
  · intro H h hh
    refine le_trans ?_ H
    rw [← Set.encard_diff_add_encard_inter (h ∩ S) Cov]
    exact add_le_add (Set.encard_le_encard (Set.sdiff_subset_sdiff_left Set.inter_subset_right))
      (le_min ((Set.encard_le_encard (Set.inter_subset_inter_left _ Set.inter_subset_left)).trans hh)
        (Set.encard_le_encard (Set.inter_subset_inter_left _ Set.inter_subset_right)))

theorem silence_with_errors_settles_iff {Cov S : Set T} {k l : ℕ∞} :
    (∀ h, MayRecord Cov k l h ∅ → ∀ t ∈ S, t ∉ h) ↔ S ⊆ Cov ∧ (k = 0 ∨ S = ∅) := by
  simp only [mayRecord_empty_iff]
  constructor
  · refine fun H => ⟨fun t ht => by_contra fun hc => H {t} (by simp [hc]) t ht rfl, or_iff_not_imp_left.2 fun hk => ?_⟩
    refine Set.eq_empty_of_forall_notMem fun t ht => H {t} ?_ t ht rfl
    exact (Set.encard_le_encard Set.inter_subset_left).trans
      ((Set.encard_singleton t).trans_le (ENat.one_le_iff_ne_zero.2 hk))
  · rintro ⟨hS, rfl | rfl⟩ h hh t ht
    · exact fun hth => (Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 hh)).subset ⟨hth, hS ht⟩
    · exact ht.elim

namespace Examples.Corroboration

open Cascade.Answer

/-- The two reports of `cases`, each imposed only if its source is not faulty (`true`: faulty). -/
def fallible (rel : ℕ → ℕ → Prop) : Set (Hist × Bool × Bool) :=
  {p | ∃ a b, (p.2.1 = false → a ∈ p.1 ∧ a ≤ 2) ∧
    (p.2.2 = false → b ∈ p.1 ∧ 1 ≤ b ∧ b ≤ 3 ∧ ∀ t ∈ p.1, t ≤ 3 → t = a ∨ t = b) ∧ rel a b}

theorem cases_sub_fallible {rel : ℕ → ℕ → Prop} {h : Hist} (hh : h ∈ cases rel) (f : Bool × Bool) :
    (h, f) ∈ fallible rel :=
  let ⟨a, b, ha, ha2, hb, hb1, hb3, hr, hc⟩ := hh
  ⟨a, b, fun _ => ⟨ha, ha2⟩, fun _ => ⟨hb, hb1, hb3, hc⟩, hr⟩

theorem count_field_fallible {rel : ℕ → ℕ → Prop} (hr : ∃ a b, rel a b) :
    Field (fallible rel) (fun p => count p.1) = {k | k ≤ 4} := by
  obtain ⟨a, b, hr⟩ := hr
  ext k
  simp only [Field.mem_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact (Finset.card_le_card fun t ht => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 ht).2)).trans
      (Finset.card_range 4).le
  · intro hk
    refine ⟨(Finset.range k, true, true), ⟨a, b, by simp, by simp, hr⟩, ?_⟩
    rw [count, Finset.filter_true_of_mem fun t ht => by have := Finset.mem_range.1 ht; omega, Finset.card_range]

end Examples.Corroboration

end Cascade.Histories.Records
