import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts

/-!
# Strategies replaced by lists, with no greatest list

When reading the mode also clears the bit, one of the lists "test `j`, then the mode" tells apart all that a given
strategy does (`exists_list_refines`). With at least two modes no single list does this for all lists, on either
instrument (`no_greatest_list`). So on the first instrument every strategy is refined by a list and no list is
greatest.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Modes

theorem exists_list_refines (n : ℕ) [NeZero n] (t : Tree (Test n) (Fin n ⊕ Bool)) : ∃ j, ∀ x x',
    (inst n true).run (preset [.T j, .M]) x = (inst n true).run (preset [.T j, .M]) x' →
      (inst n true).run t x = (inst n true).run t x' := by
  cases t with
  | done => exact ⟨0, fun _ _ _ => rfl⟩
  | ask e k =>
    cases e with
    | M =>
      refine ⟨0, fun ⟨i, b⟩ ⟨i', b'⟩ h => ?_⟩
      obtain rfl : i = i' := by simpa [Model.run, preset, inst] using (List.cons.inj h).2
      rfl
    | T j =>
      refine ⟨j, fun ⟨i, b⟩ ⟨i', b'⟩ h => ?_⟩
      obtain rfl : i = i' := by simpa [Model.run, preset, inst] using (List.cons.inj h).2
      have h := (List.cons.inj h).1
      simp only [Model.run, h]
      rfl

theorem no_greatest_list (n : ℕ) (destroy : Bool) : ¬ ∃ w, ∀ w' x x',
    (inst (n + 2) destroy).run (preset w) x = (inst (n + 2) destroy).run (preset w) x' →
      (inst (n + 2) destroy).run (preset w') x = (inst (n + 2) destroy).run (preset w') x' := by
  rintro ⟨w, hw⟩
  obtain ⟨i, hi⟩ := collapse (n + 2) destroy w
  simpa [Model.run, preset, inst, (other_ne i).symm] using hw [.T (other i)] _ _ hi

end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Modes
