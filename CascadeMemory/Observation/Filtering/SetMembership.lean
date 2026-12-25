import Cascade.Sufficiency
import Organization.Incidence
import Mathlib.Tactic

/-!
# Recursive updating of possible states and of selected answers

A step relation `R` and an observation relation `Obs` on an arbitrary carrier.  The successor family of `Γ` is the
existential image `Organization.Incidence.exImg R Γ`: the states some member of `Γ` steps to.  The recursion is the
filtering case of Bertsekas & Rhodes (1971), IEEE TAC 16, 117–128, with instantaneous constraints (SRC-0299, not read
here).

* `consistent_eq_filt`: the states at time `k` reached by a trajectory that starts in the initial family, takes admitted
  steps and is compatible with the readings up to `k` are computed by alternating successor and restriction.
* `post_image_update_iff`: the image of the successor family under a view is a function of the image of the family, for
  every family in `D`, iff states of `D` with the same view have successor sets with the same view (the view is
  *lumpable* for the step).
* `view_filter_of`: lumpability and recognition of the readings from the view give an exact one-step filter of the view,
  and of any question factoring through it.
* `energy_record_insufficient`: with a summed disturbance budget the possible positions do not determine the possible
  positions one step later; `post_a` and `post_b` give two families with one position and different budgets left.
* `outer_inconclusive`: an outer approximation can leave open what the family settles.
* `estimate_outside_family`: the mean of the possible states `{0, 2}` is not a possible state.
-/

namespace Cascade.Observation.Filtering

open Cascade.Answer Cascade.Family Cascade.Sufficiency
open _root_.Organization.Incidence (exImg img_gc)

variable {M O V A : Type}

/-! ## 1. Possible states under a record -/

/-- The recursive filter: restrict, then alternate successor and restriction. -/
def filt (R : M → M → Prop) (Obs : M → O → Prop) (Γ₀ : Set M) (y : ℕ → O) : ℕ → Set M
  | 0 => restrict Γ₀ (fun m => Obs m (y 0))
  | k + 1 => restrict (exImg R (filt R Obs Γ₀ y k)) (fun m => Obs m (y (k + 1)))

theorem consistent_eq_filt (R : M → M → Prop) (Obs : M → O → Prop) (Γ₀ : Set M) (y : ℕ → O) :
    ∀ k, {m | ∃ x : ℕ → M, x 0 ∈ Γ₀ ∧ (∀ i < k, R (x i) (x (i + 1))) ∧
      (∀ i ≤ k, Obs (x i) (y i)) ∧ x k = m} = filt R Obs Γ₀ y k := by
  intro k
  induction k with
  | zero =>
    ext m; constructor
    · rintro ⟨x, h0, -, hobs, rfl⟩; exact ⟨h0, hobs 0 le_rfl⟩
    · rintro ⟨hm, ho⟩
      exact ⟨fun _ => m, hm, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun i hi => by rw [Nat.le_zero.1 hi]; exact ho, rfl⟩
  | succ k ih =>
    ext m; constructor
    · rintro ⟨x, h0, hR, hobs, rfl⟩
      refine ⟨⟨x k, ?_, hR k (Nat.lt_succ_self k)⟩, hobs (k + 1) le_rfl⟩
      rw [← ih]
      exact ⟨x, h0, fun i hi => hR i (Nat.lt_succ_of_lt hi),
        fun i hi => hobs i (Nat.le_succ_of_le hi), rfl⟩
    · rintro ⟨⟨m₀, hm₀, hr⟩, ho⟩
      rw [← ih] at hm₀
      obtain ⟨x, h0, hR, hobs, rfl⟩ := hm₀
      refine ⟨fun i => if i = k + 1 then m else x i, ?_, ?_, ?_, by simp⟩
      · simpa using h0
      · intro i hi
        by_cases hik : i = k
        · subst hik; simpa using hr
        · have hi' : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) hik
          simp only [show i ≠ k + 1 by omega, show i + 1 ≠ k + 1 by omega, ite_false]
          exact hR i hi'
      · intro i hi
        by_cases hik : i = k + 1
        · subst hik; simpa using ho
        · simp only [hik, ite_false]; exact hobs i (by omega)

/-! ## 2. When a view of the possible states updates by itself -/

theorem post_image_update_iff (D : Set M) (R : M → M → Prop) (α : M → V) :
    (∃ Φ : Set V → Set V, ∀ Γ ⊆ D, Φ (α '' Γ) = α '' exImg R Γ) ↔
      ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → α '' exImg R {m} = α '' exImg R {m'} := by
  constructor
  · rintro ⟨Φ, hΦ⟩ m hm m' hm' hα
    rw [← hΦ {m} (Set.singleton_subset_iff.2 hm), ← hΦ {m'} (Set.singleton_subset_iff.2 hm'),
      Set.image_singleton, Set.image_singleton, hα]
  · intro h
    refine ⟨fun S => {v' | ∃ m ∈ D, α m ∈ S ∧ v' ∈ α '' exImg R {m}}, fun Γ hΓ => ?_⟩
    ext v'; constructor
    · rintro ⟨m, hm, ⟨m₀, hm₀, hα⟩, hv⟩
      rw [h m hm m₀ (hΓ hm₀) hα.symm] at hv
      obtain ⟨n, ⟨p, hp, hr⟩, rfl⟩ := hv
      rw [Set.mem_singleton_iff] at hp; subst hp
      exact ⟨n, ⟨p, hm₀, hr⟩, rfl⟩
    · rintro ⟨n, ⟨m, hm, hr⟩, rfl⟩
      exact ⟨m, hΓ hm, ⟨m, hm, rfl⟩, n, ⟨m, rfl, hr⟩, rfl⟩

theorem view_filter_of (D D' : Set M) (R : M → M → Prop) (Obs : M → O → Prop) (α : M → V)
    (q : M → A) (q' : V → A)
    (hlump : ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → α '' exImg R {m} = α '' exImg R {m'})
    (hpost : exImg R D ⊆ D') (hrec : ∀ y, Recognizes D' α (fun m => Obs m y))
    (hq : SuffOn D' q α q') :
    ∃ Ψ : Set V → O → Set V, ∀ Γ ⊆ D, ∀ y,
      Ψ (α '' Γ) y = α '' restrict (exImg R Γ) (fun m => Obs m y) ∧
      Field (restrict (exImg R Γ) (fun m => Obs m y)) q = q' '' Ψ (α '' Γ) y := by
  obtain ⟨Φ, hΦ⟩ := (post_image_update_iff D R α).2 hlump
  have hU := fun y => (image_update_iff D' α (fun m => Obs m y)).2 (hrec y)
  refine ⟨fun S y => Classical.choose (hU y) (Φ S), fun Γ hΓ y => ?_⟩
  have hsub : exImg R Γ ⊆ D' := ((img_gc R).monotone_l hΓ).trans hpost
  have h1 : Classical.choose (hU y) (Φ (α '' Γ)) =
      α '' restrict (exImg R Γ) (fun m => Obs m y) := by
    rw [hΦ Γ hΓ]; exact Classical.choose_spec (hU y) _ hsub
  refine ⟨h1, ?_⟩
  rw [updated_field_view hq hsub]
  exact congrArg (q' '' ·) h1.symm

/-! ## 3. A summed disturbance budget: the state set is not a sufficient record

Carrier `ℤ × ℕ`: position and remaining budget.  Each step either stays (free) or moves by one
(costs one unit, if any remains).  The reading is the exact position. -/

/-- One step under a summed budget. -/
def Rb (m m' : ℤ × ℕ) : Prop :=
  (m'.1 = m.1 ∧ m'.2 = m.2) ∨ (1 ≤ m.2 ∧ (m'.1 = m.1 + 1 ∨ m'.1 = m.1 - 1) ∧ m'.2 = m.2 - 1)

/-- Exact reading of the position. -/
def Ob (m : ℤ × ℕ) (y : ℤ) : Prop := m.1 = y

theorem post_a : restrict (exImg Rb (restrict {((0 : ℤ), (1 : ℕ))} (fun m => Ob m 0)))
    (fun m => Ob m 1) = {((1 : ℤ), (0 : ℕ))} := by
  ext ⟨x, b⟩
  simp only [restrict, exImg, Rb, Ob, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨m, ⟨hm, -⟩, hr⟩, hx⟩
    subst hm
    simp only at hr hx
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨(0, 1), ⟨rfl, rfl⟩, Or.inr ⟨le_rfl, Or.inl (by norm_num), rfl⟩⟩, rfl⟩

theorem post_b : restrict (exImg Rb (restrict {((1 : ℤ), (1 : ℕ))} (fun m => Ob m 1)))
    (fun m => Ob m 1) = {((1 : ℤ), (1 : ℕ))} := by
  ext ⟨x, b⟩
  simp only [restrict, exImg, Rb, Ob, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨m, ⟨hm, -⟩, hr⟩, hx⟩
    subst hm
    simp only at hr hx
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨(1, 1), ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩

theorem energy_record_insufficient :
    Prod.fst '' {((1 : ℤ), (0 : ℕ))} = Prod.fst '' {((1 : ℤ), (1 : ℕ))} ∧
      Prod.fst '' exImg Rb {((1 : ℤ), (0 : ℕ))} ≠ Prod.fst '' exImg Rb {((1 : ℤ), (1 : ℕ))} ∧
      ¬ ∃ Φ : Set ℤ → Set ℤ, ∀ Γ : Set (ℤ × ℕ), Φ (Prod.fst '' Γ) = Prod.fst '' exImg Rb Γ := by
  have hne : Prod.fst '' exImg Rb {((1 : ℤ), (0 : ℕ))} ≠ Prod.fst '' exImg Rb {((1 : ℤ), (1 : ℕ))} := by
    intro h
    have h2 : (2 : ℤ) ∈ Prod.fst '' exImg Rb {((1 : ℤ), (1 : ℕ))} :=
      ⟨(2, 0), ⟨(1, 1), rfl, Or.inr ⟨le_rfl, Or.inl (by norm_num), rfl⟩⟩, rfl⟩
    rw [← h] at h2
    obtain ⟨⟨x, b⟩, ⟨m, hm, hr⟩, hx⟩ := h2
    rw [Set.mem_singleton_iff] at hm; subst hm
    simp only [Rb] at hr hx
    omega
  refine ⟨by simp, hne, fun hΦ => ?_⟩
  have := (post_image_update_iff Set.univ Rb Prod.fst).1
    (let ⟨Φ, h⟩ := hΦ; ⟨Φ, fun Γ _ => h Γ⟩) (1, 0) trivial (1, 1) trivial rfl
  exact hne this

/-! ## 4. Outer approximations and point estimates -/

theorem outer_inconclusive :
    let Γ : Set (Fin 3) := {0}
    let Γp : Set (Fin 3) := {0, 1}
    let q : Fin 3 → Bool := fun m => decide (m = 0)
    Γ ⊆ Γp ∧ Field Γ q ⊆ {true} ∧ ¬ Field Γp q ⊆ {true} := by
  intro Γ Γp q
  refine ⟨by simp [Γ, Γp], ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩; simp only [Γ, Set.mem_singleton_iff] at hm; subst hm; rfl
  · intro h
    have := h ⟨1, by simp [Γp], rfl⟩
    simp [q] at this

theorem estimate_outside_family :
    let Γ : Set ℚ := {0, 2}
    ((0 : ℚ) + 2) / 2 ∉ Γ ∧ Field Γ (fun x => decide (x = 1)) = {false} := by
  intro Γ
  refine ⟨by norm_num [Γ], ?_⟩
  ext b; constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  · intro hb; rw [Set.mem_singleton_iff] at hb; subst hb
    exact ⟨0, by simp [Γ], by norm_num⟩

end Cascade.Observation.Filtering
