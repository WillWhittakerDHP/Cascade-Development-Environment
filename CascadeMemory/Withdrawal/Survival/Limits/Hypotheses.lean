import CascadeMemory.Withdrawal.Survival.Futures

/-!
# Hypotheses of the survival statements

Over the infinite catalogue `Cascade.Support.Infinite` every premise is irrelevant, so that withdrawing irrelevant
premises can lose the exclusion there (`irrelevant_withdraw_needs_finite`): on a complete catalogue it cannot
(`sameFuture_sdiff_of_irrelevant`).  That a single withdrawal keeps the exclusion iff the premise is not essential
(`single_withdraw_iff_not_essential`) needs the catalogue to exclude: withdrawing `0` from the empty catalogue does not
keep an exclusion, and `0` is not essential (`single_withdraw_needs_excludes`).
-/

namespace Cascade.Withdrawal.Survival.Limits
open Cascade.Support

theorem irrelevant_withdraw_needs_finite :
    (∀ p, ¬ Relevant Set.univ Infinite.prem Infinite.q Set.univ (Set.univ : Set ℕ) p) ∧
      Excludes Set.univ Infinite.prem Infinite.q Set.univ (Set.univ : Set ℕ) ∧
      ¬ Excludes Set.univ Infinite.prem Infinite.q Set.univ ((Set.univ : Set ℕ) \ Set.univ) := by
  refine ⟨fun p ⟨S, hS, _⟩ => Infinite.no_support S hS, Infinite.catalogue_excludes, ?_⟩
  rw [Set.sdiff_self]
  intro h
  obtain ⟨n, hn, -⟩ := (Infinite.excludes_iff ∅).1 h 0
  exact hn

theorem single_withdraw_needs_excludes :
    ¬ Excludes Set.univ Infinite.prem Infinite.q Set.univ ((∅ : Set ℕ) \ {0}) ∧
      ¬ Essential Set.univ Infinite.prem Infinite.q Set.univ (∅ : Set ℕ) 0 := by
  refine ⟨fun h => ?_, fun h => h.1⟩
  obtain ⟨n, hn, -⟩ := (Infinite.excludes_iff _).1 h 0
  exact hn.1

end Cascade.Withdrawal.Survival.Limits
