import Research.DutyAssignment.TwoComponents

/-!
# Duty assignment III: the two-route service (B056, item 3)

Histories `Bool × Bool` (did route A deliver, did route B deliver); no existing duties
(`L = univ`); the service succeeds when either route delivers: `10`, `01`, `11` succeed, `00` fails.

* `not_separable`, `not_rect` : no separate local assignment is exact; `G` is not a rectangle.
* `sufficient_rejects_success` : every jointly sufficient separate assignment rejects a success.
* `suff_iff` : a separate assignment is sufficient iff it does not let both components off at `0`.
* `suff_A`, `suff_B`, `maximal_A`, `maximal_B`, `suff_le_A_or_B`, `A_B_incomparable`,
  `no_greatest_suff` : the two maximal sufficient separate assignments are
  `({true}, univ)` and `(univ, {true})`; they are incomparable; every sufficient assignment lies
  below one of them; there is no greatest one.
* `accepted_fst`, `accepted_snd` : each component's weakest individually sufficient rule is `{true}`.
* `not_fst_rule`, `not_snd_rule` : the service is not a predicate of either component's own bit.
* `G_eq_condA` : the conditional duty "A delivers if B did not" (judged on the pair) is exactly `G`.
* `pair_passes`, `pair_accepted` : the pair duty (judged on the whole history) is exactly `G`.
-/

set_option autoImplicit false

namespace Duty.TwoRoutes

open Duty

/-- Histories: (route A delivered, route B delivered). -/
abbrev Hist := Bool × Bool

/-- The service: some route delivered. -/
def G : Set Hist := {h | h.1 = true ∨ h.2 = true}

/-- Joint sufficiency of a separate local assignment, for this service, with `L = univ`. -/
abbrev Suff (SA SB : Set Bool) : Prop := JointlySufficient Set.univ G Prod.fst Prod.snd SA SB

/-- (3a) No separate local assignment is exactly the service. -/
theorem not_separable : ¬ ∃ SA SB, JointlyExact Set.univ G Prod.fst Prod.snd SA SB := by
  rw [product_separable_iff_mixing]
  intro hmix
  have := hmix (false, true) (Or.inr rfl) (true, false) (Or.inl rfl)
  simp [G] at this

/-- (3a) The service is not a rectangle. -/
theorem not_rect : ¬ ∃ s t : Set Bool, G = s ×ˢ t := by
  rw [← product_separable_iff_rect]; exact not_separable

/-- (3b) Every jointly sufficient separate assignment rejects some success. -/
theorem sufficient_rejects_success (SA SB : Set Bool) (hs : Suff SA SB) :
    ∃ h ∈ G, ¬ (h.1 ∈ SA ∧ h.2 ∈ SB) := by
  by_contra hc
  apply not_separable
  refine ⟨SA, SB, fun h _ => ⟨fun hG => ?_, fun hab => hs h trivial hab.1 hab.2⟩⟩
  by_contra hn
  exact hc ⟨h, hG, hn⟩

/-- A separate assignment is sufficient iff it does not excuse both components at `false`. -/
theorem suff_iff (SA SB : Set Bool) : Suff SA SB ↔ ¬ (false ∈ SA ∧ false ∈ SB) := by
  constructor
  · rintro hs ⟨hA, hB⟩
    have := hs (false, false) trivial hA hB
    simp [G] at this
  · rintro hn ⟨x, y⟩ _ hx hy
    cases x <;> cases y
    · exact (hn ⟨hx, hy⟩).elim
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

/-- (3c) `({true}, univ)`: A must deliver, B is free. -/
theorem suff_A : Suff {true} Set.univ := by
  rw [suff_iff]; rintro ⟨h, _⟩; simp at h

/-- (3c) `(univ, {true})`: B must deliver, A is free. -/
theorem suff_B : Suff Set.univ {true} := by
  rw [suff_iff]; rintro ⟨_, h⟩; simp at h

/-- (3c) `({true}, univ)` is maximal among sufficient separate assignments. -/
theorem maximal_A (SA SB : Set Bool) (hs : Suff SA SB) (hA : {true} ⊆ SA)
    (hB : Set.univ ⊆ SB) : SA = {true} ∧ SB = Set.univ := by
  rw [suff_iff] at hs
  have hBu : SB = Set.univ := Set.eq_univ_of_univ_subset hB
  refine ⟨Set.ext fun x => ?_, hBu⟩
  cases x
  · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
    exact fun hf => hs ⟨hf, hB trivial⟩
  · simp only [Set.mem_singleton_iff, iff_true]
    exact hA rfl

/-- (3c) `(univ, {true})` is maximal among sufficient separate assignments. -/
theorem maximal_B (SA SB : Set Bool) (hs : Suff SA SB) (hA : Set.univ ⊆ SA)
    (hB : {true} ⊆ SB) : SA = Set.univ ∧ SB = {true} := by
  rw [suff_iff] at hs
  have hAu : SA = Set.univ := Set.eq_univ_of_univ_subset hA
  refine ⟨hAu, Set.ext fun y => ?_⟩
  cases y
  · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
    exact fun hf => hs ⟨hA trivial, hf⟩
  · simp only [Set.mem_singleton_iff, iff_true]
    exact hB rfl

/-- (3c) Every sufficient separate assignment lies below one of the two. -/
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

/-- (3c) The two maximal assignments are incomparable. -/
theorem A_B_incomparable :
    ¬ (({true} : Set Bool) ⊆ Set.univ ∧ (Set.univ : Set Bool) ⊆ {true}) ∧
    ¬ ((Set.univ : Set Bool) ⊆ {true} ∧ ({true} : Set Bool) ⊆ Set.univ) := by
  have h : ¬ (Set.univ : Set Bool) ⊆ {true} := fun h => by
    have := h (Set.mem_univ false); simp at this
  exact ⟨fun hh => h hh.2, fun hh => h hh.1⟩

/-- (3c) There is no greatest sufficient separate assignment: the designation is open. -/
theorem no_greatest_suff :
    ¬ ∃ SA SB, Suff SA SB ∧ ∀ SA' SB', Suff SA' SB' → SA' ⊆ SA ∧ SB' ⊆ SB := by
  rintro ⟨SA, SB, hs, hgr⟩
  have h1 := (hgr _ _ suff_A).2
  have h2 := (hgr _ _ suff_B).1
  exact (suff_iff SA SB).1 hs ⟨h2 trivial, h1 trivial⟩

/-- Each maximal sufficient assignment rejects a success: `({true}, univ)` rejects `01`. -/
theorem A_rejects : ((false, true) : Hist) ∈ G ∧ ¬ (false ∈ ({true} : Set Bool)) :=
  ⟨Or.inr rfl, by simp⟩

/-- A's weakest individually sufficient rule is `{true}`. -/
theorem accepted_fst : accepted Set.univ G Prod.fst = {true} := by
  ext v
  cases v
  · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
    intro hv
    have := hv (false, false) trivial rfl
    simp [G] at this
  · simp only [Set.mem_singleton_iff, iff_true]
    rintro _ - hh
    exact Or.inl hh

/-- B's weakest individually sufficient rule is `{true}`. -/
theorem accepted_snd : accepted Set.univ G Prod.snd = {true} := by
  ext v
  cases v
  · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
    intro hv
    have := hv (false, false) trivial rfl
    simp [G] at this
  · simp only [Set.mem_singleton_iff, iff_true]
    rintro _ - hh
    exact Or.inr hh

/-- (3d) The service is not a predicate of A's own bit. -/
theorem not_fst_rule : ¬ ∃ s : Set Bool, G = {h | h.1 ∈ s} := by
  rintro ⟨s, hs⟩
  have h1 : ((false, true) : Hist) ∈ G := Or.inr rfl
  rw [hs] at h1
  have h2 : ((false, false) : Hist) ∈ G := by rw [hs]; exact h1
  simp [G] at h2

/-- (3d) Nor of B's own bit. -/
theorem not_snd_rule : ¬ ∃ s : Set Bool, G = {h | h.2 ∈ s} := by
  rintro ⟨s, hs⟩
  have h1 : ((true, false) : Hist) ∈ G := Or.inl rfl
  rw [hs] at h1
  have h2 : ((false, false) : Hist) ∈ G := by rw [hs]; exact h1
  simp [G] at h2

/-- (3d) The conditional duty of A — deliver if B did not, judged on the pair
(`h.2 = false → h.1 = true`) — with B unconstrained, recovers the service exactly. -/
theorem G_eq_condA : G = {h : Hist | h.2 = false → h.1 = true} := by
  ext ⟨x, y⟩
  cases x <;> cases y <;> simp [G]

/-- (3d) Hence A's conditional duty is not a predicate of A's own bit. -/
theorem condA_not_fst_rule :
    ¬ ∃ s : Set Bool, {h : Hist | h.2 = false → h.1 = true} = {h | h.1 ∈ s} := by
  rw [← G_eq_condA]; exact not_fst_rule

/-- (3e) The pair duty: judged on the whole history, the weakest sufficient rule is the service. -/
theorem pair_accepted : accepted Set.univ G id = G := by
  ext h
  exact ⟨fun hh => hh h trivial rfl, fun hG h' _ hh => by subst hh; exact hG⟩

/-- (3e) The pair duty passes exactly the successes. -/
theorem pair_passes : passes Set.univ G id = G := by
  rw [passes_id, Set.univ_inter]

end Duty.TwoRoutes
