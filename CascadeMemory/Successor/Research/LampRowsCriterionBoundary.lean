import Research.LampRowsBounding

/-!
# Critic probe (B065, critic-1): the row-cover hypothesis of `exists_common_iff_bounded`

The family of all inspections with no full rows has unbounded segment lengths, yet the
all-dark assignment is allowed at every member. So "a family refutes a whole exactly when its
segment lengths are unbounded mod finite" needs the hypothesis that the family's full rows
cover (infinitely many) rows.
-/

namespace B065.LampRows.Critic

open Filter

/-- The all-dark assignment is allowed at every inspection with no full rows. -/
theorem dark_allowed_of_F_empty (I : Inspection) (h : I.F = ∅) :
    Allowed I (fun _ => false) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro r c c' _ _ h1 _; simp at h1
  · intro r hr; simp [h] at hr

/-- The family `{(∅, ℓ) | ℓ}` has no eventual upper bound ... -/
theorem rowless_unbounded :
    ¬ ∃ p : ℕ → ℕ, ∀ I ∈ {I : Inspection | I.F = ∅}, I.ℓ ≤ᶠ[atTop] p := by
  rintro ⟨p, hp⟩
  have h := hp ⟨∅, fun r => p r + 1⟩ rfl
  obtain ⟨r, hr⟩ := h.exists
  simp at hr

/-- ... yet it does not refute a whole for that family: one assignment passes every member. -/
theorem rowless_not_refuting :
    ∃ g : ℕ × ℕ → Bool, ∀ I ∈ {I : Inspection | I.F = ∅}, Allowed I g :=
  ⟨fun _ => false, fun I hI => dark_allowed_of_F_empty I hI⟩

/-- So the unconditional reading of the title criterion fails. -/
theorem title_criterion_needs_row_cover :
    ¬ ∀ J : Set Inspection,
      ((∃ g, ∀ I ∈ J, Allowed I g) ↔ ∃ p : ℕ → ℕ, ∀ I ∈ J, I.ℓ ≤ᶠ[atTop] p) := by
  intro h
  exact rowless_unbounded ((h _).1 rowless_not_refuting)

end B065.LampRows.Critic
