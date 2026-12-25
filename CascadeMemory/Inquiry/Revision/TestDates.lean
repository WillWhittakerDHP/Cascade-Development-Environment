import Mathlib.Data.Finset.Max
import Mathlib.Order.SuccPred.Basic

/-!
# Finitely many dates that test a query

A query about a date depends only on how the date stands to the dates of a finite set `B`: before, at or after each.  In
a linear order with a least element and successors, such as `ℕ`, every date stands to `B` as one of the least element,
the dates of `B` and their successors (`exists_testDate`).  So the query takes all its values at these dates, whatever
kind of values it has (`range_eq_image_testDates`).  A query with values true and false holds at every date exactly when
it holds at these (`forall_iff_testDates`), and at some date exactly when at one of them (`exists_iff_testDates`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.TestDates

open Finset

variable {T : Type*} [LinearOrder T] [OrderBot T] [SuccOrder T]

/-- The least date, the dates of `B` and their successors. -/
def testDates (B : Finset T) : Finset T := insert ⊥ (B ∪ B.image Order.succ)

theorem exists_testDate (B : Finset T) (t : T) : ∃ r ∈ testDates B, ∀ b ∈ B, (r < b ↔ t < b) ∧ (b < r ↔ b < t) := by
  by_cases ht : t ∈ B
  · exact ⟨t, by simp [testDates, ht], fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  have ne : ∀ b ∈ B, b ≠ t := fun b hb e => ht (e ▸ hb)
  rcases (B.filter (· < t)).eq_empty_or_nonempty with h0 | h0
  · refine ⟨⊥, by simp [testDates], fun b hb => ?_⟩
    have h : t < b := (not_lt.1 fun h => notMem_empty b (h0 ▸ mem_filter.2 ⟨hb, h⟩)).lt_of_ne (ne b hb).symm
    exact ⟨iff_of_true (bot_le.trans_lt h) h, iff_of_false not_lt_bot h.not_gt⟩
  · obtain ⟨hmB, hmt⟩ := mem_filter.1 (max'_mem _ h0)
    set m := (B.filter (· < t)).max' h0
    have hle : ∀ b ∈ B, b < t → b ≤ m := fun b hb h => le_max' _ _ (mem_filter.2 ⟨hb, h⟩)
    have hs : m < Order.succ m := Order.lt_succ_of_not_isMax hmt.not_isMax
    have hst : Order.succ m ≤ t := Order.succ_le_of_lt hmt
    refine ⟨Order.succ m, by simp [testDates, mem_image_of_mem Order.succ hmB], fun b hb =>
      ⟨⟨fun h => ?_, hst.trans_lt⟩, fun h => h.trans_le hst, fun h => (hle b hb h).trans_lt hs⟩⟩
    exact (not_lt.1 fun h' => ((hle b hb h').trans_lt hs).not_gt h).lt_of_ne (ne b hb).symm

theorem range_eq_image_testDates {A : Type*} {B : Finset T} {f : T → A}
    (hf : ∀ t t', (∀ b ∈ B, (t < b ↔ t' < b) ∧ (b < t ↔ b < t')) → f t = f t') :
    Set.range f = f '' (testDates B : Set T) :=
  (Set.range_subset_iff.2 fun t => by
    obtain ⟨r, hr, e⟩ := exists_testDate B t
    exact ⟨r, hr, hf r t e⟩).antisymm (Set.image_subset_range f _)

variable {B : Finset T} {P : T → Prop}

theorem forall_iff_testDates (hP : ∀ t t', (∀ b ∈ B, (t < b ↔ t' < b) ∧ (b < t ↔ b < t')) → (P t ↔ P t')) :
    (∀ t, P t) ↔ ∀ t ∈ testDates B, P t :=
  ⟨fun h t _ => h t, fun h t => let ⟨r, hr, e⟩ := exists_testDate B t; (hP r t e).1 (h r hr)⟩

theorem exists_iff_testDates (hP : ∀ t t', (∀ b ∈ B, (t < b ↔ t' < b) ∧ (b < t ↔ b < t')) → (P t ↔ P t')) :
    (∃ t, P t) ↔ ∃ t ∈ testDates B, P t :=
  ⟨fun ⟨t, h⟩ => let ⟨r, hr, e⟩ := exists_testDate B t; ⟨r, hr, (hP r t e).2 h⟩, fun ⟨t, _, h⟩ => ⟨t, h⟩⟩

end Cascade.Inquiry.Revision.TestDates
