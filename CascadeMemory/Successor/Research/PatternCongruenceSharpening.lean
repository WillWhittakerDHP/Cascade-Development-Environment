import Mathlib
import Research.PatternLadderCongruence

/-!
# Sharpenings of the pattern-summary congruence table

Critic probe (B021, critic-3) on `Research.PatternLadder.Congruence`.

1. Positive co-occurrence `coDown` is a congruence for selection by `φ` **iff** `φ` is upward
   closed (so: every positive condition, including disjunctions such as "has P or has Q", not
   only conjunctions "has all of A").
2. The open question "least deletion-congruence refining positive co-occurrence / threshold
   agreement" is settled for the summaries as defined: agreement of `coDown`, or of `clip r`
   with `r ≥ 1`, after every deletion word holds iff `M = N` (full multiplicity, the empty
   pattern included), because `∅ ∈ coDown X ↔ X ≠ 0` and `clip r` sees the support.
   Restricting co-occurrence to nonempty conjunctions gives exactly equal counts of nonempty
   patterns.
-/

set_option linter.unusedSectionVars false

namespace Research.PatternLadder.Congruence.Sharpening

open Research.PatternLadder Research.PatternLadder.Congruence

variable {F : Type} [Fintype F] [DecidableEq F]

/-- Selection-congruence of positive co-occurrence is exactly upward closure of the condition. -/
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

/-- The empty conjunction is in the co-occurrence summary iff the description is nonempty. -/
lemma empty_mem_coDown_iff (X : Multiset (Finset F)) : (∅ : Finset F) ∈ coDown X ↔ X ≠ 0 := by
  rw [mem_coDown]
  constructor
  · rintro ⟨U, hU, _⟩ h0; rw [h0] at hU; simp at hU
  · intro h
    obtain ⟨U, hU⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨U, hU, Finset.empty_subset _⟩

/-- Nonemptiness after every deletion word already forces equality of multisets. -/
theorem nonempty_delWord_iff (M N : Multiset (Finset F)) :
    (∀ w : List (Finset F), (delWord w M = 0 ↔ delWord w N = 0)) ↔ M = N := by
  constructor
  · intro h
    have le_of : ∀ A B : Multiset (Finset F),
        (∀ w : List (Finset F), (delWord w A = 0 ↔ delWord w B = 0)) → B ≤ A := by
      intro A B hAB
      have := (hAB A.toList).1 (by
        rw [delWord_eq_sub, Multiset.coe_toList]; exact tsub_self A)
      rw [delWord_eq_sub, Multiset.coe_toList] at this
      exact tsub_eq_zero_iff_le.1 this
    exact le_antisymm (le_of N M fun w => (h w).symm) (le_of M N h)
  · rintro rfl w; rfl

/-- **Least deletion-congruence for positive co-occurrence (as `coDown`) is full multiplicity.** -/
theorem coDown_delWord_iff (M N : Multiset (Finset F)) :
    (∀ w : List (Finset F), coDown (delWord w M) = coDown (delWord w N)) ↔ M = N := by
  constructor
  · intro h
    refine (nonempty_delWord_iff M N).1 fun w => ?_
    have := congrArg (fun D => (∅ : Finset F) ∈ D) (h w)
    simp only [empty_mem_coDown_iff] at this
    exact not_iff_not.1 (Iff.of_eq this)
  · rintro rfl w; rfl

/-- **Least deletion-congruence for clipped multiplicity (`r ≥ 1`) is full multiplicity.** -/
theorem clip_delWord_iff (r : ℕ) (hr : 0 < r) (M N : Multiset (Finset F)) :
    (∀ w : List (Finset F), clip r (delWord w M) = clip r (delWord w N)) ↔ M = N := by
  constructor
  · intro h
    refine (supp_delWord_iff M N).1 fun w => ?_
    ext T
    have hT := congrFun (h w) T
    simp only [clip] at hT
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, ← Multiset.count_pos, ← Multiset.count_pos]
    omega
  · rintro rfl w; rfl

/-- Restricted to nonempty conjunctions, positive co-occurrence after every deletion word fixes
exactly the counts of nonempty patterns (the conjecture of ebm524zz, at this restricted reading). -/
theorem coDownPos_delWord_iff (M N : Multiset (Finset F)) :
    (∀ (w : List (Finset F)) (S : Finset F), S.Nonempty →
        (S ∈ coDown (delWord w M) ↔ S ∈ coDown (delWord w N))) ↔
      ∀ T : Finset F, T.Nonempty → M.count T = N.count T := by
  rw [← marg_delWord_iff]
  constructor
  · intro h w f
    have := h w {f} (Finset.singleton_nonempty f)
    simp only [mem_coDown, Finset.singleton_subset_iff] at this
    exact this
  · intro h w S hS
    have hc := (marg_delWord_iff M N).1 h
    rw [mem_coDown, mem_coDown, delWord_eq_sub, delWord_eq_sub]
    constructor
    · rintro ⟨U, hU, hSU⟩
      refine ⟨U, ?_, hSU⟩
      rw [← Multiset.count_pos, Multiset.count_sub] at hU ⊢
      rw [← hc U (hS.mono hSU)]; exact hU
    · rintro ⟨U, hU, hSU⟩
      refine ⟨U, ?_, hSU⟩
      rw [← Multiset.count_pos, Multiset.count_sub] at hU ⊢
      rw [hc U (hS.mono hSU)]; exact hU

/-- `clip 0` is constant, hence trivially a congruence for deletion: "every clipped summary
fails deletion" needs `r ≥ 1`. -/
theorem clip_zero_congr_del (S : Finset F) : Congr (clip 0) (del S) := by
  intro M N _; funext U; simp [clip]

/-- **Longer conjunctions under coarsening (the Open conjecture of ebm524zz).** If every
property of `S` other than `a` is constant on each portion, the conjunction `S` has a coarse
witness iff it has a fine one, provided `S` is nonempty. -/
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

/-- The nonemptiness hypothesis is needed: an empty portion has a coarse constituent with the
empty pattern but no fine constituent. -/
theorem coarse_empty_portion :
    (∃ C ∈ coarse ({0} : Multiset (Multiset (Finset (Fin 1)))), (∅ : Finset (Fin 1)) ⊆ C) ∧
      ¬ (∃ U ∈ fine ({0} : Multiset (Multiset (Finset (Fin 1)))), (∅ : Finset (Fin 1)) ⊆ U) := by
  refine ⟨⟨∅, by simp [coarse], le_refl _⟩, ?_⟩
  rintro ⟨U, hU, _⟩
  simp [fine] at hU

end Research.PatternLadder.Congruence.Sharpening
