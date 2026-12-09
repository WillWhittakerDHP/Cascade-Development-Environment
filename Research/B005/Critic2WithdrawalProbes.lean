import Research.B005.WithdrawalSurvival

/-!
# B005 critic-2 probes on WithdrawalSurvival: which hypotheses are needed

Research Lean (not adopted), commission B005, participant critic-2.
-/

namespace B005.Critic2Withdrawal
open Cascade.Support

/-- **P6.** Finiteness is needed for "withdrawing irrelevant premises keeps the verdict": in the
release's infinite countermodel every premise of `ℕ` is irrelevant, `ℕ` excludes, yet withdrawing
all of them loses the exclusion. -/
theorem irrelevant_withdraw_needs_finite :
    (∀ p, ¬ Relevant Set.univ Infinite.prem Infinite.q Set.univ (Set.univ : Set ℕ) p) ∧
      Excludes Set.univ Infinite.prem Infinite.q Set.univ (Set.univ : Set ℕ) ∧
      ¬ Excludes Set.univ Infinite.prem Infinite.q Set.univ ((Set.univ : Set ℕ) \ Set.univ) := by
  refine ⟨fun p ⟨S, hS, _⟩ => Infinite.no_support S hS, Infinite.catalogue_excludes, ?_⟩
  rw [Set.sdiff_self]
  intro h
  obtain ⟨n, hn, -⟩ := (Infinite.excludes_iff ∅).1 h 0
  exact hn

/-- **P7.** "Single withdrawal keeps the exclusion iff `p` is not essential" needs `C` to exclude:
for the empty catalogue, withdrawing `0` does not keep an exclusion, and `0` is not essential. -/
theorem single_withdraw_needs_excludes :
    ¬ Excludes Set.univ Infinite.prem Infinite.q Set.univ ((∅ : Set ℕ) \ {0}) ∧
      ¬ Essential Set.univ Infinite.prem Infinite.q Set.univ (∅ : Set ℕ) 0 := by
  refine ⟨fun h => ?_, fun h => h.1⟩
  obtain ⟨n, hn, -⟩ := (Infinite.excludes_iff _).1 h 0
  exact hn.1

end B005.Critic2Withdrawal
