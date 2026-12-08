import Research.B003.Refinement
import Research.B004.OverlapResolution

/-!
# B004 Target E — B003's residual pairs are the in-cell obstructions of the partition issue

Research Lean (not adopted), commission B004, participant formalizer-1.  `Research/B003/Refinement.lean`
is a verbatim copy of the B003 source at commit 93b31b5cb5d5a925035b866e713638918372d969 (same
sha256 8c3a8f5c…), checked unchanged on build 1.0.1+lean4.36.0.
-/

namespace B004.ResidualCorrespondence

open Inquiry.Resolution B004.OverlapResolution B003.Refinement

variable {M A B : Type}

/-- A pair is an obstruction of the partition issue iff its two answers differ (no hypothesis). -/
theorem pair_obstruction_iff (q : M → A) (x y : M) :
    IsObstruction (partIssue q) {x, y} ↔ q x ≠ q y := by
  constructor
  · rintro ⟨h, -⟩ hq
    exact h ⟨q x, fun w hw => by rcases hw with rfl | rfl; exacts [rfl, hq.symm]⟩
  · intro hq
    exact partIssue_pair_obstruction q hq

/-- **E, pointwise.** `x, y` are confused by `s` for `q` on `Γ` (B003) iff both lie in `Γ`, in one
`s`-cell, and `{x, y}` is an obstruction of `partIssue q`. -/
theorem confused_iff_obstruction (Γ : Set M) (s : M → B) (q : M → A) (x y : M) :
    Confused Γ s q x y ↔
      x ∈ Γ ∧ y ∈ Γ ∧ s x = s y ∧ IsObstruction (partIssue q) {x, y} := by
  rw [pair_obstruction_iff]; rfl

/-- **E, set level.** The obstructions of `partIssue q` that lie inside `Γ` and inside one `s`-cell
are exactly the sets `{x, y}` for B003-confused pairs.  (`Nonempty A` excludes the degenerate
`M = A = ∅`, where `∅` is an obstruction: `partIssue_empty_obstruction`.) -/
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

/-- **E, no distinctions.** With no available distinctions (`s` constant), the residual pairs of
`q` on `Γ` are exactly the obstructions of `partIssue q` inside `Γ`. -/
theorem obstruction_in_family_iff_confused [Nonempty A] (Γ : Set M) (q : M → A) (S : Set M) :
    (S ⊆ Γ ∧ IsObstruction (partIssue q) S) ↔
      ∃ x y, Confused Γ (fun _ => ()) q x y ∧ S = {x, y} := by
  rw [← obstruction_in_cell_iff_confused]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, (), fun _ _ => rfl⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

/-- **E, resolution.** B003's `resolves_iff_no_confused` and B004's cell form agree: `s` resolves `q`
on `Γ` iff every `s`-cell of `Γ` is in `partIssue q`. -/
theorem no_confused_iff_cells [Nonempty A] (Γ : Set M) (s : M → B) (q : M → A) :
    (∀ x y, ¬ Confused Γ s q x y) ↔ ∀ b, Γ ∩ s ⁻¹' {b} ∈ partIssue q :=
  resolves_iff_no_confused.symm.trans (resolves_iff_cells_partIssue q s Γ)

end B004.ResidualCorrespondence
