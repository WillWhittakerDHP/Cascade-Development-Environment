import Mathlib

/-!
# When some branch must have contributed in both of two intervals

Each of `k` branches passes at most `c > 0` in an interval.  A total `h` needs at least `⌈h / c⌉` contributing branches
(`ceil_le_card`), so totals `h₂` and `h₃` with `k < ⌈h₂ / c⌉ + ⌈h₃ / c⌉` force some branch to contribute in both
intervals (`exists_twice`).  Shares are not assumed nonnegative there.  If they are, as in `Shares`, and the totals are
nonnegative, the totals can be passed with no branch contributing in both intervals iff `⌈h₂ / c⌉ + ⌈h₃ / c⌉ ≤ k`
(`exists_none_twice_iff`).  So with three branches and `c = 1/3`, totals `1/2, 1/2` force a repeated contributor and
`1/3, 2/3` leave it open (`repeat_open`).
-/

set_option autoImplicit false

namespace Cascade.Balance.RecordedDifferences

/-- The ways `k` branches, each passing between `0` and `c`, pass `h` together. -/
def Shares {F : Type*} [Field F] [LinearOrder F] (k : ℕ) (c h : F) : Set (Fin k → F) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ c) ∧ ∑ j, x j = h}

section General

open Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {k : ℕ}

theorem card_contributors_bounds {a c h : F} {x : Fin k → F} (hx : x ∈ Shares k c h)
    (ha : ∀ j, 0 < x j → a ≤ x j) :
    #{j | 0 < x j} * a ≤ h ∧ h ≤ #{j | 0 < x j} * c := by
  rw [← hx.2, ← Finset.sum_filter_of_ne (p := fun j => 0 < x j) fun j _ h =>
    lt_of_le_of_ne (hx.1 j).1 h.symm, ← nsmul_eq_mul, ← nsmul_eq_mul]
  exact ⟨card_nsmul_le_sum _ _ _ fun j hj => ha j (mem_filter.1 hj).2,
    sum_le_card_nsmul _ _ _ fun j _ => (hx.1 j).2⟩

theorem equal_shares {a c h : F} (hc : 0 ≤ c) (hh : 0 ≤ h) {S : Finset (Fin k)} (h1 : #S * a ≤ h)
    (h2 : h ≤ #S * c) :
    ∃ x ∈ Shares k c h, (∀ j, 0 < x j → a ≤ x j) ∧ ∀ j, 0 < x j ↔ j ∈ S ∧ 0 < h := by
  have pos : ∀ j ∈ S, (0 : F) < #S := fun j hj => by exact_mod_cast card_pos.2 ⟨j, hj⟩
  refine ⟨fun j => if j ∈ S then h / #S else 0, ⟨fun j => ?_, ?_⟩, fun j hj => ?_, fun j => ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨div_nonneg hh (pos j hj).le, (div_le_iff₀ (pos j hj)).2 (by linarith)⟩
    · exact ⟨le_rfl, hc⟩
  · rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp at h2 ⊢; exact le_antisymm hh h2
    · exact mul_div_cancel₀ _ (pos j hj).ne'
  · by_cases hS : j ∈ S
    · simp only [hS, if_true]; exact (le_div_iff₀ (pos j hS)).2 (by linarith)
    · simp [hS] at hj
  · by_cases hS : j ∈ S
    · simp [hS, div_pos_iff_of_pos_right (pos j hS)]
    · simp [hS]

theorem ceil_le_card [FloorRing F] {c h : F} (hc : 0 < c) {x : Fin k → F} (hx : ∀ j, x j ≤ c) (hs : ∑ j, x j = h) :
    ⌈h / c⌉₊ ≤ #{j | 0 < x j} := by
  rw [Nat.ceil_le, div_le_iff₀ hc, ← hs, ← nsmul_eq_mul]
  refine le_trans ?_ (sum_le_card_nsmul _ _ c fun j _ => hx j)
  rw [sum_filter]
  exact sum_le_sum fun j _ => by split_ifs with h; exacts [le_rfl, not_lt.1 h]

theorem exists_twice [FloorRing F] {c h₂ h₃ : F} (hc : 0 < c) {x₂ x₃ : Fin k → F} (b₂ : ∀ j, x₂ j ≤ c)
    (b₃ : ∀ j, x₃ j ≤ c) (s₂ : ∑ j, x₂ j = h₂) (s₃ : ∑ j, x₃ j = h₃) (h : k < ⌈h₂ / c⌉₊ + ⌈h₃ / c⌉₊) :
    ∃ j, 0 < x₂ j ∧ 0 < x₃ j := by
  by_contra! H
  refine h.not_ge ((add_le_add (ceil_le_card hc b₂ s₂) (ceil_le_card hc b₃ s₃)).trans ?_)
  rw [← card_union_of_disjoint (disjoint_filter.2 fun j _ a => not_lt.2 (H j a))]
  exact (card_le_univ _).trans (by simp)

theorem exists_none_twice_iff [FloorRing F] {c h₂ h₃ : F} (hc : 0 < c) (hh₂ : 0 ≤ h₂) (hh₃ : 0 ≤ h₃) :
    (∃ x₂ ∈ Shares k c h₂, ∃ x₃ ∈ Shares k c h₃, ∀ j, ¬ (0 < x₂ j ∧ 0 < x₃ j)) ↔ ⌈h₂ / c⌉₊ + ⌈h₃ / c⌉₊ ≤ k := by
  constructor
  · rintro ⟨x₂, hx₂, x₃, hx₃, h⟩
    by_contra! hk
    exact (exists_twice hc (fun j => (hx₂.1 j).2) (fun j => (hx₃.1 j).2) hx₂.2 hx₃.2 hk).elim h
  · intro h
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := ⌈h₂ / c⌉₊)
      (by rw [card_univ, Fintype.card_fin]; omega)
    obtain ⟨S', hS', hc'⟩ := exists_subset_card_eq (s := Sᶜ) (n := ⌈h₃ / c⌉₊)
      (by rw [card_compl, hS, Fintype.card_fin]; omega)
    obtain ⟨x₂, hx₂, -, p₂⟩ := equal_shares (a := 0) (S := S) hc.le hh₂ (by simpa using hh₂)
      (by rw [hS, ← div_le_iff₀ hc]; exact Nat.le_ceil _)
    obtain ⟨x₃, hx₃, -, p₃⟩ := equal_shares (a := 0) (S := S') hc.le hh₃ (by simpa using hh₃)
      (by rw [hc', ← div_le_iff₀ hc]; exact Nat.le_ceil _)
    exact ⟨x₂, hx₂, x₃, hx₃, fun j ⟨a, b⟩ => mem_compl.1 (hS' ((p₃ j).1 b).1) ((p₂ j).1 a).1⟩

end General

theorem repeat_open :
    (∃ x₂ ∈ Shares 3 (1/3 : ℚ) (1/3), ∃ x₃ ∈ Shares 3 (1/3 : ℚ) (2/3), ∀ j, ¬ (0 < x₂ j ∧ 0 < x₃ j)) ∧
      ∃ x₂ ∈ Shares 3 (1/3 : ℚ) (1/3), ∃ x₃ ∈ Shares 3 (1/3 : ℚ) (2/3), ∃ j, 0 < x₂ j ∧ 0 < x₃ j := by
  refine ⟨(exists_none_twice_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), ?_⟩
  refine ⟨![1/3, 0, 0], ⟨?_, ?_⟩, ![1/3, 1/3, 0], ⟨?_, ?_⟩, 0, ?_⟩ <;>
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ]; norm_num

end Cascade.Balance.RecordedDifferences
