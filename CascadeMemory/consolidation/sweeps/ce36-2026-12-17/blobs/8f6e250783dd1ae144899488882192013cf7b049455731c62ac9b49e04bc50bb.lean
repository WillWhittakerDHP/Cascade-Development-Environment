import Inquiry.Resolution
import Mathlib

/-!
# A009 — settling strategies: knowing how to settle before knowing the answer

`R x y`: response `y` is acceptable in situation `x`. `t i x : O` is the outcome of test `i` in `x`
(deterministic, non-disturbing: the situation does not change). A strategy asks tests adaptively and
finally gives a response. `settles σ Γ`: on every branch of `Γ`, the response reached is acceptable
throughout that branch's cell. This is the *strategic* crossing, distinct from the *warrant* crossing
`Γ ∈ mentionSome R` (a single response acceptable throughout `Γ`).
-/

namespace A009.Settle

open Inquiry.Resolution

variable {X Y ι O : Type}

/-- An adaptive investigation: stop with a response, or ask test `i` and continue by outcome. -/
inductive Strat (ι O Y : Type) where
  | stop : Y → Strat ι O Y
  | ask : ι → (O → Strat ι O Y) → Strat ι O Y

/-- `σ` asks only tests in `A`, and at most `n` of them along any branch. -/
def Strat.Within (A : Set ι) : Strat ι O Y → ℕ → Prop
  | .stop _, _ => True
  | .ask _ _, 0 => False
  | .ask i k, n + 1 => i ∈ A ∧ ∀ o, Strat.Within A (k o) n

/-- The cell of `Γ` where test `i` gives `o`. -/
def cell (t : ι → X → O) (Γ : Set X) (i : ι) (o : O) : Set X := {x | x ∈ Γ ∧ t i x = o}

/-- Uniform success: every branch ends in a response acceptable throughout its cell. -/
def settles (R : X → Y → Prop) (t : ι → X → O) : Strat ι O Y → Set X → Prop
  | .stop y, Γ => ∀ x ∈ Γ, R x y
  | .ask i k, Γ => ∀ o, settles R t (k o) (cell t Γ i o)

/-- Success at one case `x`: the branch `x` follows ends in a response acceptable throughout its cell. -/
def settlesAt (R : X → Y → Prop) (t : ι → X → O) : Strat ι O Y → Set X → X → Prop
  | .stop y, Γ, _ => ∀ x' ∈ Γ, R x' y
  | .ask i k, Γ, x => settlesAt R t (k (t i x)) (cell t Γ i (t i x)) x

/-- We know how to settle `Γ` with tests from `A` within `n` readings. -/
def Settleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  ∃ σ : Strat ι O Y, σ.Within A n ∧ settles R t σ Γ

/-- Each case admits some successful course (the course may depend on the case). -/
def PointSettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∃ σ : Strat ι O Y, σ.Within A n ∧ settlesAt R t σ Γ x

theorem mem_mentionSome_iff (R : X → Y → Prop) (Γ : Set X) :
    Γ ∈ mentionSome R ↔ ∃ y, ∀ x ∈ Γ, R x y := Iff.rfl

theorem settleable_zero_iff (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X) :
    Settleable R t A 0 Γ ↔ Γ ∈ mentionSome R := by
  rw [mem_mentionSome_iff]
  constructor
  · rintro ⟨σ, hw, hs⟩
    cases σ with
    | stop y => exact ⟨y, hs⟩
    | ask i k => exact hw.elim
  · rintro ⟨y, hy⟩
    exact ⟨.stop y, trivial, hy⟩

theorem settleable_succ_iff (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) :
    Settleable R t A (n + 1) Γ ↔
      Γ ∈ mentionSome R ∨ ∃ i ∈ A, ∀ o, Settleable R t A n (cell t Γ i o) := by
  rw [mem_mentionSome_iff]
  constructor
  · rintro ⟨σ, hw, hs⟩
    cases σ with
    | stop y => exact Or.inl ⟨y, hs⟩
    | ask i k => exact Or.inr ⟨i, hw.1, fun o => ⟨k o, hw.2 o, hs o⟩⟩
  · rintro (⟨y, hy⟩ | ⟨i, hi, h⟩)
    · exact ⟨.stop y, trivial, hy⟩
    · choose k hk using h
      exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

/-- Every test in `A` takes one value on `Δ`. -/
def Inseparable (t : ι → X → O) (A : Set ι) (Δ : Set X) : Prop :=
  ∀ i ∈ A, ∀ x ∈ Δ, ∀ x' ∈ Δ, t i x = t i x'

end A009.Settle
