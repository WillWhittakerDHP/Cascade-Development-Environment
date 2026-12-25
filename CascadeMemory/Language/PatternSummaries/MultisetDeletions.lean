import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.UnionInter

/-!
# Counts fixed by a summary after deletions

If `N` has more copies of `t` than `M`, some word of deletions empties `M` and leaves exactly `t` of `N`
(`exists_isolating_word`).  So agreement of any summary `α` of finite multisets after every word of deletions fixes the
multiplicity of each `t` with `α {t} ≠ α 0` (`count_eq_of_agree_sub`).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.MultisetDeletions

variable {T : Type*} [DecidableEq T]

theorem exists_isolating_word {M N : Multiset T} {t : T} (hlt : M.count t < N.count t) :
    ∃ w : List T, M - (w : Multiset T) = 0 ∧ N - (w : Multiset T) = {t} := by
  refine ⟨(M ∪ N.erase t).toList, ?_, ?_⟩
  · rw [Multiset.coe_toList]; ext u
    rw [Multiset.count_sub, Multiset.count_union, Multiset.count_zero]; omega
  · rw [Multiset.coe_toList]
    ext U
    rw [Multiset.count_sub, Multiset.count_union, Multiset.count_singleton]
    split_ifs with h
    · subst h; rw [Multiset.count_erase_self]; omega
    · rw [Multiset.count_erase_of_ne h]; omega

theorem count_eq_of_agree_sub {β : Type*} (α : Multiset T → β) {M N : Multiset T}
    (h : ∀ w : List T, α (M - (w : Multiset T)) = α (N - (w : Multiset T))) {t : T} (ht : α {t} ≠ α 0) :
    M.count t = N.count t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> obtain ⟨w, h0, h1⟩ := exists_isolating_word hlt
  · exact ht (by rw [← h1, ← h0, h w])
  · exact ht (by rw [← h1, ← h0, h w])

end Cascade.Language.PatternSummaries.MultisetDeletions
