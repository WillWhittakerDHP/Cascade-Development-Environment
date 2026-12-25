import CascadeMemory.DutyAssignment.Rules.TwoComponents

/-!
# The two-route service

Histories `Bool × Bool` (did route A deliver, did route B deliver); no existing duties (`L = univ`); the service
succeeds when either route delivers: `10`, `01`, `11` succeed, `00` fails.

* `not_separable`: no separate local assignment is exact, so every jointly sufficient one rejects a success
  (`JointlySufficient.rejects_success`).
* `suff_iff`: a separate assignment is sufficient iff it does not excuse both components at `false`.
* `suff_A`, `suff_B`, `suff_le_A_or_B`, `A_B_incomparable`, `no_greatest_suff`: `({true}, univ)` and `(univ, {true})`
  are sufficient and incomparable; every sufficient assignment lies below one of them; there is no greatest one.
* `accepted_fst`, `accepted_snd`: each component's weakest individually sufficient rule is `{true}`.
* `not_fst_rule`: the service is not a predicate of A's own bit.
* `G_eq_condA`: the conditional duty "A delivers if B did not" (judged on the pair) is exactly `G`.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.TwoRoutes

open DutyAssignment

/-- Histories: (route A delivered, route B delivered). -/
abbrev Hist := Bool × Bool

/-- The service: some route delivered. -/
def G : Set Hist := {h | h.1 = true ∨ h.2 = true}

/-- Joint sufficiency of a separate local assignment, for this service, with `L = univ`. -/
abbrev Suff (SA SB : Set Bool) : Prop := JointlySufficient Set.univ TwoRoutes.G Prod.fst Prod.snd SA SB

theorem not_separable : ¬ ∃ SA SB, JointlyExact Set.univ TwoRoutes.G Prod.fst Prod.snd SA SB := by
  rw [product_separable_iff_mixing]
  intro hmix
  have := hmix (false, true) (Or.inr rfl) (true, false) (Or.inl rfl)
  simp [TwoRoutes.G] at this

theorem suff_iff (SA SB : Set Bool) : Suff SA SB ↔ ¬ (false ∈ SA ∧ false ∈ SB) := by
  constructor
  · rintro hs ⟨hA, hB⟩
    have := hs (false, false) trivial hA hB
    simp [TwoRoutes.G] at this
  · rintro hn ⟨x, y⟩ _ hx hy
    cases x <;> cases y
    · exact (hn ⟨hx, hy⟩).elim
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

theorem suff_A : Suff {true} Set.univ := by
  rw [suff_iff]; rintro ⟨h, _⟩; simp at h

theorem suff_B : Suff Set.univ {true} := by
  rw [suff_iff]; rintro ⟨_, h⟩; simp at h

theorem suff_le_A_or_B (SA SB : Set Bool) (hs : Suff SA SB) :
    (SA ⊆ {true} ∧ SB ⊆ Set.univ) ∨ (SA ⊆ Set.univ ∧ SB ⊆ {true}) := by
  rw [suff_iff] at hs
  by_cases hf : false ∈ SA
  · right
    refine ⟨Set.subset_univ _, fun y hy => ?_⟩
    cases y
    · exact (hs ⟨hf, hy⟩).elim
    · rfl
  · left
    refine ⟨fun x hx => ?_, Set.subset_univ _⟩
    cases x
    · exact (hf hx).elim
    · rfl

theorem A_B_incomparable :
    ¬ (({true} : Set Bool) ⊆ Set.univ ∧ (Set.univ : Set Bool) ⊆ {true}) ∧
    ¬ ((Set.univ : Set Bool) ⊆ {true} ∧ ({true} : Set Bool) ⊆ Set.univ) := by
  have h : ¬ (Set.univ : Set Bool) ⊆ {true} := fun h => by
    have := h (Set.mem_univ false); simp at this
  exact ⟨fun hh => h hh.2, fun hh => h hh.1⟩

theorem no_greatest_suff :
    ¬ ∃ SA SB, Suff SA SB ∧ ∀ SA' SB', Suff SA' SB' → SA' ⊆ SA ∧ SB' ⊆ SB := by
  rintro ⟨SA, SB, hs, hgr⟩
  have h1 := (hgr _ _ suff_A).2
  have h2 := (hgr _ _ suff_B).1
  exact (suff_iff SA SB).1 hs ⟨h2 trivial, h1 trivial⟩

theorem accepted_fst : accepted Set.univ TwoRoutes.G Prod.fst = {true} := by
  ext v
  cases v
  · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
    intro hv
    have := hv (false, false) trivial rfl
    simp [TwoRoutes.G] at this
  · simp only [Set.mem_singleton_iff, iff_true]
    rintro _ - hh
    exact Or.inl hh

theorem accepted_snd : accepted Set.univ TwoRoutes.G Prod.snd = {true} := by
  ext v
  cases v
  · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
    intro hv
    have := hv (false, false) trivial rfl
    simp [TwoRoutes.G] at this
  · simp only [Set.mem_singleton_iff, iff_true]
    rintro _ - hh
    exact Or.inr hh

theorem not_fst_rule : ¬ ∃ s : Set Bool, TwoRoutes.G = {h | h.1 ∈ s} := by
  rintro ⟨s, hs⟩
  have h1 : ((false, true) : Hist) ∈ TwoRoutes.G := Or.inr rfl
  rw [hs] at h1
  have h2 : ((false, false) : Hist) ∈ TwoRoutes.G := by rw [hs]; exact h1
  simp [TwoRoutes.G] at h2

theorem G_eq_condA : TwoRoutes.G = {h : Hist | h.2 = false → h.1 = true} := by
  ext ⟨x, y⟩
  cases x <;> cases y <;> simp [TwoRoutes.G]

end Cascade.DutyAssignment.TwoRoutes
