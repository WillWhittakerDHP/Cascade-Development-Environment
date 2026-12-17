import Research.B005.MeetFutures

/-!
# B005 critic-3: the G5 duality needs a finite carrier (maximal non-members side)

`infSets` (infinite subsets of `ℕ`) is upward closed and has no maximal non-member, so the
blocker form `mem_iff_forall_maxOut` fails at `∅` without `[Finite α]`.  (The minimal-member side
fails too, by `grounds_infSets`.)
-/

namespace B005.CriticDuality

open B005.MeetFutures
open Corpus.Withdrawal (infSets isUpperSet_infSets grounds_infSets)

theorem no_maxOut_infSets (M : Set ℕ) : ¬ IsMaxOut infSets M := by
  rintro ⟨hM, hmax⟩
  have hfin : M.Finite := by
    by_contra h; exact hM h
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  have := hmax (insert x M) (Set.ssubset_insert hx)
  exact this (hfin.insert x)

theorem maxOut_form_needs_finite :
    IsUpperSet infSets ∧ (∅ : Set ℕ) ∉ infSets ∧
      ∀ M, IsMaxOut infSets M → ((∅ : Set ℕ) ∩ Mᶜ).Nonempty :=
  ⟨isUpperSet_infSets, fun h => h Set.finite_empty, fun M hM => (no_maxOut_infSets M hM).elim⟩

end B005.CriticDuality
