import CascadeMemory.Observation.Filtering.SetMembership

/-!
# Smoothing and fixed lag for possible states

Later readings revise which states were possible at an earlier time.  On any carrier, finite or not, the states
possible at time `j` given the readings up to `j + d` are those the filter leaves at `j` from which some course meets
the readings at `j, …, j + d` (`consistent_eq_filt_inter_ahead`).  A lag `d` suffices for every family of candidates
at `j` and every longer record that can occur exactly when it suffices against one further reading
(`lag_sufficient_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering

variable {M O : Type} {R : M → M → Prop} {Obs : M → O → Prop}

/-- The states from which some course of `d` steps meets the readings `y 0, …, y d`. -/
def ahead (R : M → M → Prop) (Obs : M → O → Prop) : ℕ → (ℕ → O) → Set M
  | 0, y => {m | Obs m (y 0)}
  | d + 1, y => {m | Obs m (y 0) ∧ ∃ m', R m m' ∧ m' ∈ ahead R Obs d fun i => y (i + 1)}

theorem mem_ahead {d : ℕ} {y : ℕ → O} {m : M} : m ∈ ahead R Obs d y ↔
    ∃ x : ℕ → M, x 0 = m ∧ (∀ i < d, R (x i) (x (i + 1))) ∧ ∀ i ≤ d, Obs (x i) (y i) := by
  induction d generalizing y m with
  | zero => exact ⟨fun h => ⟨fun _ => m, rfl, by simp, fun i hi => by rw [Nat.le_zero.1 hi]; exact h⟩,
    by rintro ⟨x, rfl, -, h⟩; exact h 0 le_rfl⟩
  | succ d ih =>
    constructor
    · rintro ⟨h, m', hR, hm⟩
      obtain ⟨x, rfl, hx, ho⟩ := ih.1 hm
      refine ⟨fun i => i.casesOn m x, rfl, ?_, ?_⟩
      · rintro (_ | i) hi
        exacts [hR, hx i (by omega)]
      · rintro (_ | i) hi
        exacts [h, ho i (by omega)]
    · rintro ⟨x, rfl, hx, ho⟩
      exact ⟨ho 0 (by omega), x 1, hx 0 (by omega), ih.2 ⟨fun i => x (i + 1), rfl, fun i hi => hx _ (by omega),
        fun i hi => ho _ (by omega)⟩⟩

theorem consistent_eq_filt_inter_ahead (Γ₀ : Set M) (y : ℕ → O) (j d : ℕ) :
    {m | ∃ x : ℕ → M, x 0 ∈ Γ₀ ∧ (∀ i < j + d, R (x i) (x (i + 1))) ∧ (∀ i ≤ j + d, Obs (x i) (y i)) ∧ x j = m} =
      filt R Obs Γ₀ y j ∩ ahead R Obs d fun i => y (j + i) := by
  rw [← consistent_eq_filt]
  ext m
  constructor
  · rintro ⟨x, h0, hR, ho, rfl⟩
    exact ⟨⟨x, h0, fun i hi => hR i (by omega), fun i hi => ho i (by omega), rfl⟩,
      mem_ahead.2 ⟨fun i => x (j + i), rfl, fun i hi => hR _ (by omega), fun i hi => ho _ (by omega)⟩⟩
  · rintro ⟨⟨x, h0, hR, ho, rfl⟩, hm⟩
    obtain ⟨z, hz, hR', ho'⟩ := mem_ahead.1 hm
    refine ⟨fun i => if i ≤ j then x i else z (i - j), by simpa using h0, fun i hi => ?_, fun i hi => ?_, by simp⟩
    · rcases lt_trichotomy i j with h | rfl | h
      · simpa [h.le, Nat.succ_le_of_lt h] using hR i h
      · simpa [hz] using hR' 0 (by omega)
      · simpa [show ¬ i ≤ j by omega, show ¬ i + 1 ≤ j by omega, show i + 1 - j = i - j + 1 by omega]
          using hR' (i - j) (by omega)
    · by_cases h : i ≤ j
      · simpa [h] using ho i h
      · simpa [h, show j + (i - j) = i by omega] using ho' (i - j) (by omega)

theorem lag_sufficient_iff (d : ℕ) :
    (∀ (Γ : Set M) (y : ℕ → O) (e : ℕ), (Γ ∩ ahead R Obs (d + e) y).Nonempty →
      Γ ∩ ahead R Obs d y = Γ ∩ ahead R Obs (d + e) y) ↔
    ∀ (m m' : M) (y : ℕ → O), m ∈ ahead R Obs d y → m' ∈ ahead R Obs (d + 1) y → m ∈ ahead R Obs (d + 1) y := by
  constructor
  · intro h m m' y hm hm'
    exact ((h {m, m'} y 1 ⟨m', by simp, hm'⟩).le ⟨by simp, hm⟩).2
  · intro h Γ y e
    have mono {k l : ℕ} (hkl : k ≤ l) {m : M} {y : ℕ → O} (hm : m ∈ ahead R Obs l y) : m ∈ ahead R Obs k y := by
      obtain ⟨x, hx, hR, ho⟩ := mem_ahead.1 hm
      exact mem_ahead.2 ⟨x, hx, fun i hi => hR i (by omega), fun i hi => ho i (by omega)⟩
    have step (e : ℕ) : ∀ (m m' : M) (y : ℕ → O), m ∈ ahead R Obs (d + e) y → m' ∈ ahead R Obs (d + e + 1) y →
        m ∈ ahead R Obs (d + e + 1) y := by
      induction e with
      | zero => exact h
      | succ e ih =>
        rintro m m' y ⟨ho, n, hn, hm⟩ ⟨-, n', -, hm'⟩
        exact ⟨ho, n, hn, ih n n' _ hm hm'⟩
    rintro ⟨m', hm'Γ, hm'⟩
    refine Set.Subset.antisymm (fun m hm => ⟨hm.1, ?_⟩) fun m hm => ⟨hm.1, mono (by omega) hm.2⟩
    induction e with
    | zero => exact hm.2
    | succ e ih => exact step e m m' y (ih (mono (by omega) hm')) hm'

end Cascade.Observation.Filtering
