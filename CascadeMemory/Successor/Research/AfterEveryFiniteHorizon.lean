import Research.ChoicePredecessor.FiniteWitness

/-!
# What the entire sequence of finite survival sets can miss

Transcribed unchanged (apart from this provenance note) from the Cascade Lab
workspace `horizons-and-infinite-runs` (branch lab/horizons-and-infinite-runs,
created 2026-12-12, unpublished), file `Research/AfterEveryFiniteHorizon.lean`,
for commission B068. Its import `Research.ChoicePredecessor.FiniteWitness` is
the file of WillWhittakerDHP/Cascade-Development-Environment at commit
c357979846dc3fd459562162ad2a0451ac5ca0ae, on Cascade 1.0.1 with Lean 4.36.0.

Give each original state the option of entering any finite countdown.
All original admitted states now survive every finite horizon. At the
intersection the countdowns are gone and the original problem starts again.
-/

set_option autoImplicit false

namespace AfterEveryFiniteHorizon

open B040.ChoicePredecessor

variable {S C : Type} (M : ChoiceSys S C)

/-- Original choices have their original responses. An extra choice names
a countdown. Once started it has only the step from k+1 to k. -/
def extend : ChoiceSys (S ⊕ ℕ) (C ⊕ ℕ) where
  adm := {z | match z with
    | .inl s => s ∈ M.adm
    | .inr _ => True}
  en
    | .inl s, .inl c => M.en s c
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr k, .inr j => k = j + 1
  resp
    | .inl s, .inl c => Sum.inl '' M.resp s c
    | .inl _, .inr j => {Sum.inr j}
    | .inr _, .inl _ => ∅
    | .inr _, .inr j => {Sum.inr j}

/-- The horizon sets are independent of the original transition law. -/
def stage (A : Set S) (n : ℕ) : Set (S ⊕ ℕ) :=
  {z | match z with
    | .inl s => s ∈ A
    | .inr k => n ≤ k}

theorem stages (n : ℕ) : iter (extend M) n = stage M.adm n := by
  induction n with
  | zero =>
    ext z
    cases z with
    | inl s => exact Iff.rfl
    | inr k => exact iff_of_true trivial (Nat.zero_le k)
  | succ n ih =>
    rw [iter, ih]
    ext z
    cases z with
    | inl s =>
      constructor
      · exact fun h => h.1
      · intro hs
        exact ⟨hs, .inr n, trivial, Set.singleton_subset_iff.mpr (le_refl n)⟩
    | inr k =>
      change _ ↔ n + 1 ≤ k
      constructor
      · rintro ⟨_, c, hc, hr⟩
        cases c with
        | inl c => exact False.elim hc
        | inr j =>
          change k = j + 1 at hc
          have hj : n ≤ j := hr (Set.mem_singleton (Sum.inr j))
          exact hc.symm ▸ Nat.succ_le_succ hj
      · intro h
        cases k with
        | zero => exact False.elim (Nat.not_succ_le_zero n h)
        | succ j =>
          exact ⟨trivial, .inr j, rfl, Set.singleton_subset_iff.mpr (Nat.le_of_succ_le_succ h)⟩

theorem atLimit : L (extend M) = Sum.inl '' M.adm := by
  ext z
  simp only [L, Set.mem_iInter, stages]
  cases z with
  | inl s => simp [stage]
  | inr k =>
    constructor
    · intro h
      exact False.elim (Nat.not_succ_le_self k (h (k+1)))
    · simp

/-- On sets of original states the extended predecessor is the old one. -/
theorem recover (D : Set S) :
    P (extend M) (Sum.inl '' D) = Sum.inl '' P M D := by
  ext z
  cases z with
  | inl s =>
    simp only [Set.mem_image, Sum.inl.injEq, exists_eq_right]
    constructor
    · rintro ⟨ha, b, hb, hr⟩
      cases b with
      | inl c =>
        refine ⟨ha, c, hb, ?_⟩
        intro t ht
        have h : Sum.inl t ∈ (Sum.inl '' D : Set (S ⊕ ℕ)) := hr ⟨t, ht, rfl⟩
        simpa using h
      | inr j =>
        have h : Sum.inr j ∈ (Sum.inl '' D : Set (S ⊕ ℕ)) :=
          hr (Set.mem_singleton (Sum.inr j))
        simp at h
    · rintro ⟨ha, c, hc, hr⟩
      exact ⟨ha, .inl c, hc, Set.image_mono hr⟩
  | inr k =>
    constructor
    · rintro ⟨_, b, hb, hr⟩
      cases b with
      | inl c => exact False.elim hb
      | inr j =>
        have h : Sum.inr j ∈ (Sum.inl '' D : Set (S ⊕ ℕ)) :=
          hr (Set.mem_singleton (Sum.inr j))
        simp at h
    · simp

/-- The first n further predecessor steps after the limit are exactly
the first n stages of the original system, in the left summand. -/
theorem restart (n : ℕ) :
    (P (extend M))^[n] (L (extend M)) = Sum.inl '' iter M n := by
  induction n with
  | zero => exact atLimit M
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, recover, iter]

/-- Extending by arbitrary countdowns preserves the whole viability kernel. -/
theorem kernel : V (extend M) = Sum.inl '' V M := by
  let D : Set S := Sum.inl ⁻¹' V (extend M)
  have hD : V (extend M) = Sum.inl '' D := by
    apply Set.Subset.antisymm
    · intro z hz
      have h := V_sub_L (extend M) hz
      rw [atLimit] at h
      obtain ⟨s, _, rfl⟩ := h
      exact ⟨s, hz, rfl⟩
    · exact Set.image_preimage_subset _ _
  apply Set.Subset.antisymm
  · have hp : D ⊆ P M D := by
      intro s hs
      have h : Sum.inl s ∈ P (extend M) (V (extend M)) := (P (extend M)).map_gfp.ge hs
      rw [hD, recover] at h
      simpa using h
    rw [hD]
    exact Set.image_mono ((P M).le_gfp hp)
  · refine (P (extend M)).le_gfp ?_
    rw [recover, show P M (V M) = V M from (P M).map_gfp]

/-- A base system that can hold precisely on B within A. -/
def hold (A B : Set S) : ChoiceSys S Unit where
  adm := A
  en s _ := s ∈ B
  resp s _ := {s}

/-- Fix A and hence the entire sequence of finite stages. Every subset
of A is possible as the viable part of the original states. -/
theorem arbitraryKernel (A B : Set S) (h : B ⊆ A) :
    ∃ N : ChoiceSys (S ⊕ ℕ) (Unit ⊕ ℕ),
      (∀ n, iter N n = stage A n) ∧ V N = Sum.inl '' B := by
  have hV : V (hold A B) = B := by
    apply Set.Subset.antisymm
    · intro s hs
      obtain ⟨_, c, hc, _⟩ := (P (hold A B)).map_gfp.ge hs
      exact hc
    · apply OrderHom.le_gfp
      intro s hs
      exact ⟨h hs, (), hs, Set.singleton_subset_iff.mpr hs⟩
  exact ⟨extend (hold A B), stages (hold A B), by rw [kernel, hV]⟩

end AfterEveryFiniteHorizon
