import CascadeMemory.Support.Comparisons.Menus

/-!
# Menus compared, and the search for a least one

Over all upper sets of a partial order one menu separates every pair that another does iff it contains it
(`subset_iff_agree_imp`).  On three premises, deletions of exactly one premise, deletions of exactly two and
whole-source comparisons are pairwise incomparable (`exact_menus_incomparable`).

A menu settles a decision exactly when it meets, for each pair of rivals decided differently, the set of comparisons
that separate them (`settles_iff_separates`), so its minimal settling menus are the minimal transversals of those sets
and there may be several (`settles_UaUb_iff`).  Every family of nonempty sets occurs, with rivals that are upper sets: a
menu settles the decision iff its singletons meet each member of the family (`settles_nontrivialOr_iff`).
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

theorem subset_iff_agree_imp {X : Type} [PartialOrder X] {M N : Set X} :
    M ⊆ N ↔ ∀ U V, IsUpperSet U → IsUpperSet V → Agree N U V → Agree M U V :=
  ⟨fun h _ _ _ _ hA => hA.mono h, fun h K hK => (settles_upper_mem_iff N K).1 fun U hU V hV hA =>
    propext (h U V hU hV hA K hK)⟩

theorem exact_menus_incomparable :
    let one : Set F3 := {K | Kᶜ.card = 1}
    let two : Set F3 := {K | Kᶜ.card = 2}
    let source := Set.range retEx
    (¬ one ⊆ two ∧ ¬ two ⊆ one) ∧ (¬ one ⊆ source ∧ ¬ source ⊆ one) ∧ ¬ two ⊆ source ∧ ¬ source ⊆ two := by
  simp only [Set.subset_def, Set.mem_setOf_eq, Set.mem_range]
  decide

theorem settles_UaUb_iff {D : Type} {M : Set F3} {d : Set F3 → D} (hd : d Ua ≠ d Ub) :
    Settles {Ua, Ub} M d ↔ {0, 1} ∈ M ∨ {0, 2} ∈ M := by
  have key : ∀ K : F3, ¬ (({0, 1} : F3) ⊆ K ↔ ({0, 2} : F3) ⊆ K) ↔ K = {0, 1} ∨ K = {0, 2} := by decide
  have h : (∃ K ∈ M, ¬ (K ∈ Ua ↔ K ∈ Ub)) ↔ {0, 1} ∈ M ∨ {0, 2} ∈ M := by
    simp only [Ua, Ub, Set.mem_setOf_eq, key, and_or_left, exists_or, exists_eq_right]
  rw [settles_iff_separates, ← h]
  simp [hd, hd.symm, iff_comm]

/-- The sets with at least two elements, and the singletons of `F`. -/
def nontrivialOr {E : Type} (F : Set E) : Set (Set E) := {K | K.Nontrivial ∨ ∃ x ∈ F, K = {x}}

theorem isUpperSet_nontrivialOr {E : Type} (F : Set E) : IsUpperSet (nontrivialOr F) := by
  rintro K L hle (hK | ⟨x, hx, rfl⟩)
  · exact .inl (hK.mono hle)
  · exact (Set.eq_singleton_or_nontrivial (hle rfl)).elim (fun e => .inr ⟨x, hx, e⟩) .inl

theorem settles_nontrivialOr_iff {E : Type} {𝓕 : Set (Set E)} (h0 : ∅ ∉ 𝓕) {M : Set (Set E)} :
    Settles (insert (nontrivialOr ∅) (nontrivialOr '' 𝓕)) M (· = nontrivialOr ∅) ↔
      ∀ F ∈ 𝓕, ∃ x ∈ F, {x} ∈ M := by
  have hs (F : Set E) (x : E) : {x} ∈ nontrivialOr F ↔ x ∈ F := by simp [nontrivialOr]
  have sep {F : Set E} : (∃ K ∈ M, ¬ (K ∈ nontrivialOr ∅ ↔ K ∈ nontrivialOr F)) ↔ ∃ x ∈ F, {x} ∈ M := by
    constructor
    · rintro ⟨K, hK, h⟩
      by_cases hn : K.Nontrivial
      · exact absurd (iff_of_true (.inl hn) (.inl hn)) h
      · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ F, K = {x} := by simpa [nontrivialOr, hn] using h
        exact ⟨x, hx, hK⟩
    · exact fun ⟨x, hx, hM⟩ => ⟨_, hM, by simp [hs, hx]⟩
  have hne {F : Set E} (hF : F ∈ 𝓕) : nontrivialOr F ≠ nontrivialOr ∅ := fun e => by
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 fun e : F = ∅ => h0 (e ▸ hF)
    exact ((hs ∅ x).1 (e ▸ (hs F x).2 hx)).elim
  rw [settles_iff_separates]
  constructor
  · exact fun h F hF => sep.1 (h _ (.inl rfl) _ (.inr ⟨F, hF, rfl⟩) (by simp [hne hF]))
  · rintro h _ (rfl | ⟨F, hF, rfl⟩) _ (rfl | ⟨G, hG, rfl⟩) hd
    · simp at hd
    · exact sep.2 (h G hG)
    · simpa only [iff_comm] using sep.2 (h F hF)
    · simp [hne hF, hne hG] at hd

end Cascade.Support.Comparisons
