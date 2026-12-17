import B050.Remedy

/-!
# B050 — certifying failure at a deadline without listing strategies

An *adversary system* for allowance `n` is a graded family `F k` (k ≤ n) of parts of the live
family: every member is unwarranted (no common acceptable response), and for every member of
`F (k+1)` and every accessible test, some outcome cell is a member of `F k`. It names no strategy:
it says how the cases can keep answering so that no question asked ends the inquiry in time.

* `not_settleable_of_adversary`: an adversary system with `Γ ∈ F n` refutes settling within `n`.
* `adversary_of_not_settleable`: conversely the unsettleable parts form one (complete).
* `not_settleable_iff_adversary`.

The cell kept may depend on the test asked: a single part of Γ need not certify (cf. the breaker-set
describability criterion); the adversary system is the strategy-independent form that always exists.
-/

namespace B050.Remedy

open A009.Settle

variable {X Y ι O : Type}

/-- An adversary system for `Γ` within `n` readings with access `A`. -/
def Adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (F : ℕ → Set (Set X)) : Prop :=
  (∀ k, ∀ S ∈ F k, ¬ ∃ y, ∀ x ∈ S, R x y) ∧
  (∀ k, ∀ S ∈ F (k + 1), ∀ i ∈ A, ∃ o, cell t S i o ∈ F k)

theorem not_settles_of_adversary {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {F : ℕ → Set (Set X)} (hF : Adversary R t A F) :
    ∀ (σ : Strat ι O Y) (k : ℕ) (S : Set X), σ.Within A k → S ∈ F k → ¬ settles R t σ S
  | .stop y, k, S, _, hS, hs => hF.1 k S hS ⟨y, hs⟩
  | .ask i c, 0, _, hw, _, _ => hw
  | .ask i c, k + 1, S, hw, hS, hs => by
      obtain ⟨o, ho⟩ := hF.2 k S hS i hw.1
      exact not_settles_of_adversary hF (c o) k _ (hw.2 o) ho (hs o)

theorem not_settleable_of_adversary {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} {F : ℕ → Set (Set X)} (hF : Adversary R t A F) (hΓ : Γ ∈ F n) :
    ¬ Settleable R t A n Γ := by
  rintro ⟨σ, hw, hs⟩; exact not_settles_of_adversary hF σ n Γ hw hΓ hs

/-- Bellman recursion, restated for this file. -/
theorem settleable_succ_iff (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) :
    Settleable R t A (n + 1) Γ ↔
      (∃ y, ∀ x ∈ Γ, R x y) ∨ ∃ i ∈ A, ∀ o, Settleable R t A n (cell t Γ i o) := by
  constructor
  · rintro ⟨σ, hw, hs⟩
    cases σ with
    | stop y => exact Or.inl ⟨y, hs⟩
    | ask i k => exact Or.inr ⟨i, hw.1, fun o => ⟨k o, hw.2 o, hs o⟩⟩
  · rintro (⟨y, hy⟩ | ⟨i, hi, h⟩)
    · exact ⟨.stop y, trivial, hy⟩
    · choose k hk using h
      exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem settleable_zero_iff (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X) :
    Settleable R t A 0 Γ ↔ ∃ y, ∀ x ∈ Γ, R x y := by
  constructor
  · rintro ⟨σ, hw, hs⟩
    cases σ with
    | stop y => exact ⟨y, hs⟩
    | ask i k => exact hw.elim
  · rintro ⟨y, hy⟩; exact ⟨.stop y, trivial, hy⟩

/-- Completeness: the parts not settleable within `k` form an adversary system. -/
theorem adversary_unsettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    Adversary R t A (fun k => {S | ¬ Settleable R t A k S}) := by
  refine ⟨fun k S hS hw => ?_, fun k S hS i hi => ?_⟩
  · cases k with
    | zero => exact hS ((settleable_zero_iff R t A S).2 hw)
    | succ k => exact hS ((settleable_succ_iff R t A k S).2 (Or.inl hw))
  · by_contra h
    push_neg at h
    exact hS ((settleable_succ_iff R t A k S).2 (Or.inr ⟨i, hi, fun o => not_not.1 (h o)⟩))

theorem not_settleable_iff_adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) :
    ¬ Settleable R t A n Γ ↔ ∃ F : ℕ → Set (Set X), Adversary R t A F ∧ Γ ∈ F n :=
  ⟨fun h => ⟨_, adversary_unsettleable R t A, h⟩,
   fun ⟨_, hF, hΓ⟩ => not_settleable_of_adversary hF hΓ⟩

/-! ## Every affordable report fails

A menu of reports `f j` (j : J). Every report fails within `n` iff for each `j` some fibre carries an
adversary system. The fibre and the system may depend on `j`: the certificate is a function of the
remedy tried, as the adversary's cell is a function of the test asked. -/

theorem all_reports_fail_iff {J : Type} {β : J → Type} (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) (n : ℕ) (Γ : Set X) (f : (j : J) → X → β j) :
    (∀ j, ¬ ReportSuffices R t A n Γ (f j)) ↔
      ∀ j, ∃ b, ∃ F : ℕ → Set (Set X), Adversary R t A F ∧ fibre (f j) Γ b ∈ F n := by
  refine forall_congr' fun j => ?_
  unfold ReportSuffices
  push_neg
  exact exists_congr fun b => not_settleable_iff_adversary R t A n _

end B050.Remedy
