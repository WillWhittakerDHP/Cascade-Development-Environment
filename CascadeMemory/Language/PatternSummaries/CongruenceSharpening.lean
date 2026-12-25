import Mathlib
import CascadeMemory.Language.PatternSummaries.Congruences
import CascadeMemory.Language.PatternSummaries.DeletionQuotients

/-!
# Which selections, deletions and coarsenings positive co-occurrence survives

* Positive co-occurrence `coDown` is a congruence for selection by `φ` iff `φ` is upward closed
  (`coDown_congr_sel_iff_upClosed`).
* Agreement of `coDown`, or of `clip r` with `r ≥ 1`, after every deletion word holds iff `M = N`, the count of the
  empty pattern included (`coDown_delWord_iff`, `clip_delWord_iff`), because both tell a single constituent from none
  (`agree_delWord_iff`).  At `r = 0`, `clip r` is a congruence for deletion (`clip_zero_congr_del`).  Restricted to
  nonempty conjunctions, co-occurrence after deletions fixes the counts of the nonempty patterns and no more
  (`coDownPos_delWord_iff`).
* If every property of a nonempty conjunction but one is constant on each portion, the conjunction has a witness after
  coarsening iff it has one before (`coarse_conj_iff_of_homogeneous_but_one`).  For the empty conjunction this fails at
  an empty portion (`coarse_empty_portion`).
-/

set_option linter.unusedSectionVars false

namespace Cascade.Language.PatternSummaries.Congruence.Sharpening

open PatternSummaries Congruence

variable {F : Type} [Fintype F] [DecidableEq F]

theorem coDown_congr_sel_iff_upClosed (φ : Finset F → Prop) [DecidablePred φ] :
    Congr coDown (sel φ) ↔ ∀ U V : Finset F, U ⊆ V → φ U → φ V := by
  constructor
  · intro h U V hUV hU
    by_contra hV
    have h0 : coDown ({V} : Multiset (Finset F)) = coDown (U ::ₘ {V}) := by
      ext S
      simp only [mem_coDown, Multiset.mem_cons, Multiset.mem_singleton]
      constructor
      · rintro ⟨W, rfl, hS⟩; exact ⟨W, Or.inr rfl, hS⟩
      · rintro ⟨W, (rfl | rfl), hS⟩
        · exact ⟨V, rfl, hS.trans hUV⟩
        · exact ⟨W, rfl, hS⟩
    have h1 := h _ _ h0
    have hmem : U ∈ coDown (sel φ (U ::ₘ {V})) := by
      rw [mem_coDown]
      exact ⟨U, by simp [sel, Multiset.mem_filter, hU], le_refl _⟩
    rw [← h1, mem_coDown] at hmem
    obtain ⟨W, hW, _⟩ := hmem
    simp only [sel, Multiset.mem_filter, Multiset.mem_singleton] at hW
    obtain ⟨rfl, hW⟩ := hW
    exact hV hW
  · intro hup M N h
    have key : ∀ (X : Multiset (Finset F)) (S : Finset F),
        S ∈ coDown (sel φ X) ↔ ∃ U ∈ coDown X, φ U ∧ S ⊆ U := by
      intro X S
      rw [mem_coDown]
      simp only [sel, Multiset.mem_filter]
      constructor
      · rintro ⟨U, ⟨hU, hφ⟩, hS⟩
        exact ⟨U, mem_coDown.2 ⟨U, hU, le_refl _⟩, hφ, hS⟩
      · rintro ⟨U, hU, hφ, hS⟩
        obtain ⟨V, hV, hUV⟩ := mem_coDown.1 hU
        exact ⟨V, ⟨hV, hup U V hUV hφ⟩, hS.trans hUV⟩
    ext S
    rw [key, key, h]

theorem coDown_delWord_iff (M N : Multiset (Finset F)) :
    (∀ w : List (Finset F), coDown (delWord w M) = coDown (delWord w N)) ↔ M = N :=
  ⟨(agree_delWord_iff coDown).2 (fun T h => by simpa [mem_coDown] using Finset.ext_iff.1 h ∅) M N,
    fun h _ => h ▸ rfl⟩

theorem clip_delWord_iff (r : ℕ) (hr : 0 < r) (M N : Multiset (Finset F)) :
    (∀ w : List (Finset F), clip r (delWord w M) = clip r (delWord w N)) ↔ M = N :=
  ⟨(agree_delWord_iff (clip r)).2 (fun T h => by have := congrFun h T; simp [clip] at this; omega) M N,
    fun h _ => h ▸ rfl⟩

theorem coDownPos_delWord_iff (M N : Multiset (Finset F)) :
    (∀ (w : List (Finset F)) (S : Finset F), S.Nonempty →
        (S ∈ coDown (delWord w M) ↔ S ∈ coDown (delWord w N))) ↔
      ∀ T : Finset F, T.Nonempty → M.count T = N.count T := by
  have h := exists_delWord_iff ((fun S U : Finset F => S ⊆ U) '' {S | S.Nonempty}) M N
  simp only [Set.forall_mem_image, Set.exists_mem_image, Set.mem_setOf_eq] at h
  simp only [mem_coDown]
  exact h.trans (forall_congr' fun T => imp_congr_left
    ⟨fun ⟨_, hS, hST⟩ => hS.mono hST, fun hT => ⟨T, hT, subset_rfl⟩⟩)

theorem clip_zero_congr_del (S : Finset F) : Congr (clip 0) (del S) := by
  intro M N _; funext U; simp [clip]

theorem coarse_conj_iff_of_homogeneous_but_one (P : Multiset (Multiset (Finset F)))
    (S : Finset F) (a : F) (hS : S.Nonempty)
    (hq : ∀ p ∈ P, ∀ U ∈ p, ∀ V ∈ p, ∀ s ∈ S, s ≠ a → (s ∈ U ↔ s ∈ V)) :
    (∃ C ∈ coarse P, S ⊆ C) ↔ (∃ U ∈ fine P, S ⊆ U) := by
  constructor
  · rintro ⟨C, hC, hSC⟩
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hC
    -- pick a fine constituent of `p` carrying `a` if `a ∈ S`, else any element of `S`
    have hb : ∃ b ∈ S, (a ∈ S → b = a) := by
      by_cases ha : a ∈ S
      · exact ⟨a, ha, fun _ => rfl⟩
      · obtain ⟨b, hb⟩ := hS; exact ⟨b, hb, fun h => absurd h ha⟩
    obtain ⟨b, hbS, hba⟩ := hb
    obtain ⟨U, hU, hbU⟩ := (mem_sup_iff p b).1 (hSC hbS)
    refine ⟨U, Multiset.mem_join.2 ⟨p, hp, hU⟩, fun s hs => ?_⟩
    by_cases hsa : s = a
    · subst hsa; rw [hba hs] at hbU; exact hbU
    · obtain ⟨V, hV, hsV⟩ := (mem_sup_iff p s).1 (hSC hs)
      exact (hq p hp U hU V hV s hs hsa).2 hsV
  · rintro ⟨U, hU, hSU⟩
    obtain ⟨p, hp, hUp⟩ := Multiset.mem_join.1 hU
    exact ⟨p.sup, Multiset.mem_map_of_mem _ hp, hSU.trans (Multiset.le_sup hUp)⟩

theorem coarse_empty_portion :
    (∃ C ∈ coarse ({0} : Multiset (Multiset (Finset (Fin 1)))), (∅ : Finset (Fin 1)) ⊆ C) ∧
      ¬ (∃ U ∈ fine ({0} : Multiset (Multiset (Finset (Fin 1)))), (∅ : Finset (Fin 1)) ⊆ U) := by
  refine ⟨⟨∅, by simp [coarse], le_refl _⟩, ?_⟩
  rintro ⟨U, hU, _⟩
  simp [fine] at hU

end Cascade.Language.PatternSummaries.Congruence.Sharpening
