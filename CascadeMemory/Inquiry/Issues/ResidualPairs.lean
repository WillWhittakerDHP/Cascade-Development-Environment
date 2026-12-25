import CascadeMemory.Family.Expansion.ConsequentialRefinement
import CascadeMemory.Inquiry.Issues.MentionSome

/-!
# Confused pairs are the in-cell obstructions of the partition issue

`Family.Expansion.Refinement.Confused Γ s q x y`: the situations `x, y` of `Γ` have the same value of `s` and
different answers to `q`.  When there is an answer, the obstructions of `partIssue q` inside one cell of `s` on `Γ`
are the confused pairs (`obstruction_in_cell_iff_confused`); with no situations and no answers, `∅` is an obstruction
(`partIssue_empty_obstruction`).
-/

namespace Cascade.Inquiry.Issues.ResidualPairs

open _root_.Inquiry.Resolution MentionSome Family.Expansion.Refinement

variable {M A B : Type}

theorem pair_obstruction_iff (q : M → A) (x y : M) :
    IsObstruction (partIssue q) {x, y} ↔ q x ≠ q y := by
  constructor
  · rintro ⟨h, -⟩ hq
    exact h ⟨q x, fun w hw => by rcases hw with rfl | rfl; exacts [rfl, hq.symm]⟩
  · intro hq
    exact partIssue_pair_obstruction q hq

theorem confused_iff_obstruction (Γ : Set M) (s : M → B) (q : M → A) (x y : M) :
    Confused Γ s q x y ↔
      x ∈ Γ ∧ y ∈ Γ ∧ s x = s y ∧ IsObstruction (partIssue q) {x, y} := by
  rw [pair_obstruction_iff]; rfl

theorem obstruction_in_cell_iff_confused [Nonempty A] (Γ : Set M) (s : M → B) (q : M → A)
    (S : Set M) :
    (S ⊆ Γ ∧ IsObstruction (partIssue q) S ∧ ∃ b, ∀ w ∈ S, s w = b) ↔
      ∃ x y, Confused Γ s q x y ∧ S = {x, y} := by
  constructor
  · rintro ⟨hSΓ, hS, b, hb⟩
    obtain ⟨x, y, hq, rfl⟩ := (partIssue_obstruction_iff q _).1 hS
    exact ⟨x, y, ⟨hSΓ (by simp), hSΓ (by simp), (hb x (by simp)).trans (hb y (by simp)).symm, hq⟩,
      rfl⟩
  · rintro ⟨x, y, ⟨hx, hy, hs, hq⟩, rfl⟩
    refine ⟨Set.insert_subset hx (Set.singleton_subset_iff.2 hy),
      (pair_obstruction_iff q x y).2 hq, s x, fun w hw => ?_⟩
    rcases hw with rfl | rfl
    · rfl
    · exact hs.symm

theorem obstruction_in_family_iff_confused [Nonempty A] (Γ : Set M) (q : M → A) (S : Set M) :
    (S ⊆ Γ ∧ IsObstruction (partIssue q) S) ↔
      ∃ x y, Confused Γ (fun _ => ()) q x y ∧ S = {x, y} := by
  rw [← obstruction_in_cell_iff_confused]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, (), fun _ _ => rfl⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

theorem no_confused_iff_cells [Nonempty A] (Γ : Set M) (s : M → B) (q : M → A) :
    (∀ x y, ¬ Confused Γ s q x y) ↔ ∀ b, Γ ∩ s ⁻¹' {b} ∈ partIssue q :=
  resolves_iff_no_confused.symm.trans (resolves_iff_cells_partIssue q s Γ)

end Cascade.Inquiry.Issues.ResidualPairs
