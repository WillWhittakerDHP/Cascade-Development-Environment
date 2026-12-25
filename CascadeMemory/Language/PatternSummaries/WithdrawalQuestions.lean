import CascadeMemory.Language.PatternSummaries.DeletionQuotients

/-!
# What withdrawal and negative selection force a summary to keep

After every word of withdrawals, "does some constituent have a pattern in `φ`?" is answered alike exactly when the
patterns in `φ` have equal counts (`exists_delWord_iff`).  So a summary that answers it and is a congruence for every
withdrawal determines those counts (`count_eq_of_congr_del`): all counts if it determines the support, `coDown` or a
clip at `r ≥ 1` (`φ` true everywhere), those of nonempty patterns if it determines all marginals.  Selecting the
constituents that lack given properties makes the co-occurrence summary depend on the whole support
(`coDown_sel_disjoint_iff`).  A property constant on every portion does not make the co-occurrence summaries before and
after coarsening agree (`coDown_coarse_ne_fine_of_homogeneous`).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.Congruence

open Finset

variable {F : Type} [Fintype F] [DecidableEq F]

theorem count_eq_of_congr_del {β : Type*} {α : Multiset (Finset F) → β} (φ : Finset F → Prop)
    (hdel : ∀ T, Congr α (del T)) (hφ : ∀ M N, α M = α N → ((∃ U ∈ M, φ U) ↔ ∃ U ∈ N, φ U))
    {M N : Multiset (Finset F)} (h : α M = α N) (T : Finset F) (hT : φ T) : M.count T = N.count T := by
  refine (exists_delWord_iff {φ} M N).1 ?_ T ⟨φ, rfl, hT⟩
  rintro w _ rfl
  refine hφ _ _ ?_
  induction w generalizing M N with
  | nil => exact h
  | cons S w ih => exact ih (hdel S M N h)

theorem coDown_sel_disjoint_iff (M N : Multiset (Finset F)) :
    (∀ Q : Finset F, coDown (sel (Disjoint · Q) M) = coDown (sel (Disjoint · Q) N)) ↔
      M.toFinset = N.toFinset := by
  constructor
  · intro h
    have key (A B : Multiset (Finset F))
        (h : ∀ Q : Finset F, coDown (sel (Disjoint · Q) A) = coDown (sel (Disjoint · Q) B)) (T : Finset F)
        (hT : T ∈ A) : T ∈ B := by
      have : T ∈ coDown (sel (Disjoint · Tᶜ) B) :=
        h Tᶜ ▸ mem_coDown.2 ⟨T, Multiset.mem_filter.2 ⟨hT, disjoint_compl_right⟩, subset_rfl⟩
      obtain ⟨U, hU, hTU⟩ := mem_coDown.1 this
      obtain ⟨hU, hd⟩ := Multiset.mem_filter.1 hU
      rwa [subset_antisymm hTU (by simpa using disjoint_compl_right_iff.1 hd)]
    ext T
    simpa using ⟨key M N h T, key N M (fun Q => (h Q).symm) T⟩
  · intro h Q
    exact congrArg down (supp_congr_sel _ M N h)

theorem coDown_coarse_ne_fine_of_homogeneous :
    ∃ (P : Multiset (Multiset (Finset (Fin 3)))) (q : Fin 3),
      (∀ p ∈ P, ∀ U ∈ p, q ∈ U) ∧ coDown (coarse P) ≠ coDown (fine P) :=
  ⟨{{{0, 1}, {0, 2}}}, 0, by decide, by decide⟩

end Cascade.Language.PatternSummaries.Congruence
