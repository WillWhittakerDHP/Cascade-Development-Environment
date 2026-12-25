import CascadeMemory.Language.PatternSummaries.Congruences

/-!
# What summaries and tests see after deletions

* Agreement of a summary `α` after every word of deletions fixes the count of each pattern `T` with `α {T} ≠ α 0`
  (`count_eq_of_agree`).  It fixes the whole description, for all pairs of descriptions, iff `α {T} ≠ α 0` for every `T`
  (`agree_delWord_iff`).
* For any family of tests on patterns, two descriptions answer alike after every word of deletions exactly when they
  have equal multiplicity at each pattern that satisfies some test (`exists_delWord_iff`).  The same holds if the tests
  ask for up to `r` instances, `0 < r` (`threshold_delWord_iff`).  For the marginals these are the nonempty patterns
  (`marg_delWord_iff`).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.Congruence

variable {F : Type} [Fintype F] [DecidableEq F]

theorem count_eq_of_agree {β : Type*} (α : Multiset (Finset F) → β) {M N : Multiset (Finset F)}
    (h : ∀ w, α (delWord w M) = α (delWord w N)) {T : Finset F} (hT : α {T} ≠ α 0) : M.count T = N.count T := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> obtain ⟨w, h0, h1⟩ := isolating_word hlt
  · exact hT (by rw [← h1, ← h0, h w])
  · exact hT (by rw [← h1, ← h0, h w])

theorem agree_delWord_iff {β : Type*} (α : Multiset (Finset F) → β) :
    (∀ M N, (∀ w, α (delWord w M) = α (delWord w N)) → M = N) ↔ ∀ T, α {T} ≠ α 0 := by
  refine ⟨fun h T hT => Multiset.singleton_ne_zero T (h _ _ fun w => ?_),
    fun h M N hw => Multiset.ext.2 fun T => count_eq_of_agree α hw (h T)⟩
  rw [delWord_eq_sub, delWord_eq_sub, zero_tsub]
  rcases Multiset.le_singleton.1 (tsub_le_self : ({T} : Multiset (Finset F)) - (w : Multiset _) ≤ {T}) with h0 | h0
    <;> rw [h0]
  exact hT

theorem exists_delWord_iff (Φ : Set (Finset F → Prop)) (M N : Multiset (Finset F)) :
    (∀ w, ∀ φ ∈ Φ, (∃ U ∈ delWord w M, φ U) ↔ ∃ U ∈ delWord w N, φ U) ↔
      ∀ T, (∃ φ ∈ Φ, φ T) → M.count T = N.count T := by
  constructor
  · rintro h T ⟨φ, hφ, hT⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> obtain ⟨w, h0, h1⟩ := isolating_word hlt
    · simpa [h0, h1, hT] using h w φ hφ
    · simpa [h0, h1, hT] using h w φ hφ
  · intro h w φ hφ
    refine exists_congr fun U => and_congr_left fun hU => ?_
    rw [delWord_eq_sub, delWord_eq_sub, ← Multiset.count_pos, ← Multiset.count_pos, Multiset.count_sub,
      Multiset.count_sub, h U ⟨φ, hφ, hU⟩]

/-- The marginal question "does some constituent have `f`?". -/
def marg (M : Multiset (Finset F)) (f : F) : Prop := ∃ U ∈ M, f ∈ U

theorem marg_delWord_iff (M N : Multiset (Finset F)) :
    (∀ (w : List (Finset F)) (f : F), marg (delWord w M) f ↔ marg (delWord w N) f) ↔
      ∀ T : Finset F, T.Nonempty → M.count T = N.count T := by
  simpa [marg, Finset.Nonempty] using exists_delWord_iff (Set.range fun (f : F) (U : Finset F) => f ∈ U) M N

open Classical in
theorem threshold_delWord_iff (Φ : Set (Finset F → Prop)) {r : ℕ} (hr : 0 < r) (M N : Multiset (Finset F)) :
    (∀ w, ∀ φ ∈ Φ, ∀ j ≤ r, j ≤ (delWord w M).countP φ ↔ j ≤ (delWord w N).countP φ) ↔
      ∀ T, (∃ φ ∈ Φ, φ T) → M.count T = N.count T := by
  constructor
  · intro h
    refine (exists_delWord_iff Φ M N).1 fun w φ hφ => ?_
    simpa only [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Multiset.countP_pos] using h w φ hφ 1 hr
  · intro h w φ hφ j _
    suffices (delWord w M).filter φ = (delWord w N).filter φ by
      rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter, this]
    ext T
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with hT
    · rw [delWord_eq_sub, delWord_eq_sub, Multiset.count_sub, Multiset.count_sub, h T ⟨φ, hφ, hT⟩]
    · rfl

end Cascade.Language.PatternSummaries.Congruence
