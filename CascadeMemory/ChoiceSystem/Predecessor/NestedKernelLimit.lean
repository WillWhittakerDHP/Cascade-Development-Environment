import CascadeMemory.ChoiceSystem.Predecessor.NestedKernel

/-!
# Finite menus do not validate the outer limit of the recurrent-progress kernel

A line of states, the `i`-th of which may move on or enter a countdown of length `i`, with progress
made only in the countdowns.  Every state has finitely many enabled choices, each with one response, so
the finite-witness condition holds everywhere (`fw`).  The intersection of the outer iterates is the whole
line (`iInter_recurIter_eq`), and the kernel is empty (`recur_eq_empty`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor.Examples.LineOfCountdowns

/-- `inl i` steps to `inl (i + 1)` and to `inr i`, and `inr (j + 1)` to `inr j`. -/
def M : ChoiceSys (ℕ ⊕ ℕ) (ℕ ⊕ ℕ) where
  adm := Set.univ
  en
    | .inl i, t => t = .inl (i + 1) ∨ t = .inr i
    | .inr j, t => ∃ k, j = k + 1 ∧ t = .inr k
  resp _ t := {t}

theorem finite_menu : ∀ s, {t | M.en s t}.Finite
  | .inl i => (Set.toFinite {.inl (i + 1), .inr i}).subset fun _ h => h
  | .inr j => (Set.finite_singleton (.inr (j - 1))).subset fun _ ⟨_, h, h'⟩ => by simp [h, h']

theorem fw (s : ℕ ⊕ ℕ) : FW M s :=
  fw_of_finiteBasis M ⟨(finite_menu s).toFinset, by simp, fun c hc => ⟨c, by simpa, subset_rfl⟩⟩

theorem recurIter_eq (n : ℕ) :
    recurIter M (Set.range .inr) n = {s | ∀ j, s = .inr j → n ≤ j} := by
  induction n with
  | zero => simp [recurIter]
  | succ n ih =>
    rw [recurIter, Function.iterate_succ_apply', ← recurIter, ih]
    apply Set.Subset.antisymm
    · refine OrderHom.lfp_le _ ?_
      rintro _ (⟨⟨j, rfl⟩, -, _, ⟨k, rfl, rfl⟩, h⟩ | ⟨-, c, hc, h⟩) i hi
      · cases hi
        exact Nat.succ_le_succ (h rfl k rfl)
      · subst hi
        obtain ⟨k, rfl, rfl⟩ := hc
        exact (h rfl k rfl).trans k.le_succ
    · set Y := visit M (Set.range .inr) {s | ∀ j, s = .inr j → n ≤ j}
      have hp : progress M (Set.range .inr) {s | ∀ j, s = .inr j → n ≤ j} Y ⊆ Y :=
        (progress M _ _).map_lfp.le
      have step : ∀ s t, M.en s t → t ∈ Y → s ∈ Y := fun s t h ht =>
        hp (.inr ⟨trivial, t, h, Set.singleton_subset_iff.2 ht⟩)
      have hr : ∀ j, n + 1 ≤ j → .inr j ∈ Y := by
        rintro (_ | j) hj
        · omega
        · refine hp (.inl ⟨⟨_, rfl⟩, trivial, _, ⟨j, rfl, rfl⟩, Set.singleton_subset_iff.2 ?_⟩)
          rintro _ ⟨⟩
          omega
      have hl : ∀ k i, n + 1 ≤ i + k → .inl i ∈ Y := by
        intro k
        induction k with
        | zero => exact fun i hi => step _ _ (.inr rfl) (hr i hi)
        | succ k ih => exact fun i hi => step _ _ (.inl rfl) (ih (i + 1) (by omega))
      rintro (i | j) h
      · exact hl (n + 1) i (by omega)
      · exact hr j (h j rfl)

theorem iInter_recurIter_eq : ⋂ n, recurIter M (Set.range .inr) n = Set.range .inl := by
  simp only [recurIter_eq]
  ext (i | j)
  · simp
  · simpa using ⟨j + 1, by omega⟩

theorem recur_eq_empty : recur M (Set.range .inr) = ∅ := by
  have hi : ∀ n, recur M (Set.range .inr) ⊆ recurIter M (Set.range .inr) n := fun n => by
    induction n with
    | zero => exact Set.subset_univ _
    | succ n ih =>
      rw [recurIter, Function.iterate_succ_apply', recur, ← OrderHom.map_gfp]
      exact (visit M _).mono ih
  have hl := iInter_recurIter_eq ▸ Set.subset_iInter hi
  rw [recur, ← OrderHom.map_gfp, ← Set.subset_empty_iff]
  refine OrderHom.lfp_le _ ?_
  rintro _ (⟨⟨j, rfl⟩, -, _, ⟨k, rfl, rfl⟩, h⟩ | ⟨-, c, -, h⟩)
  · obtain ⟨_, h⟩ := hl (h rfl)
    cases h
  · exact (Set.singleton_subset_iff.1 h).elim

end Cascade.ChoiceSystem.Predecessor.Examples.LineOfCountdowns
