import Inquiry.Resolution
import Mathlib

/-!
# A009 — settling strategies: knowing how to settle before knowing the answer

(From workspace `a009-settle-c`, file `A009/Settle.lean`; the one home of the settling framework.
B050's remedies, the Choice files and the critics' probes all import it.)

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

/-- The warrant crossing is the zero-reading case of the strategic one. -/
theorem settles_stop_iff (R : X → Y → Prop) (t : ι → X → O) (y : Y) (Γ : Set X) :
    settles R t (Strat.stop (ι := ι) (O := O) y) Γ ↔ ∀ x ∈ Γ, R x y := Iff.rfl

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

theorem settles_mono (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (σ : Strat ι O Y) {Γ Γ' : Set X}, Γ' ⊆ Γ → settles R t σ Γ → settles R t σ Γ'
  | .stop _, _, _, h, hs => fun x hx => hs x (h hx)
  | .ask i k, _, _, h, hs => fun o =>
      settles_mono R t (k o)
        (fun x (hx : x ∈ _ ∧ t i x = o) => (⟨h hx.1, hx.2⟩ : x ∈ _ ∧ t i x = o)) (hs o)

theorem within_mono {A A' : Set ι} (hA : A ⊆ A') :
    ∀ (σ : Strat ι O Y) {n n' : ℕ}, n ≤ n' → σ.Within A n → σ.Within A' n'
  | .stop _, _, _, _, _ => trivial
  | .ask _ _, 0, _, _, h => h.elim
  | .ask _ _, _ + 1, 0, hn, _ => by omega
  | .ask _ k, n + 1, n' + 1, hn, ⟨hi, hk⟩ =>
      ⟨hA hi, fun o => within_mono hA (k o) (by omega) (hk o)⟩

/-- Settleability is monotone in every supply: confinement of `Γ`, access `A`, allowance `n`. -/
theorem settleable_mono (R : X → Y → Prop) (t : ι → X → O) {A A' : Set ι} {n n' : ℕ}
    {Γ Γ' : Set X} (hA : A ⊆ A') (hn : n ≤ n') (hΓ : Γ' ⊆ Γ) :
    Settleable R t A n Γ → Settleable R t A' n' Γ' := by
  rintro ⟨σ, hw, hs⟩
  exact ⟨σ, within_mono hA σ hn hw, settles_mono R t σ hΓ hs⟩

/-- Bellman form: with one more reading, either we already can settle, or some accessible test
splits `Γ` into cells each settleable with the remaining allowance. -/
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

/-- Uniform success is success at every case. -/
theorem settles_iff_forall_settlesAt (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (σ : Strat ι O Y) (Γ : Set X), settles R t σ Γ ↔ ∀ x ∈ Γ, settlesAt R t σ Γ x
  | .stop y, Γ => by
      constructor
      · intro h x _; exact h
      · intro h x hx; exact h x hx x hx
  | .ask i k, Γ => by
      constructor
      · intro h x hx
        exact (settles_iff_forall_settlesAt R t (k (t i x)) _).1 (h _) x ⟨hx, rfl⟩
      · intro h o
        refine (settles_iff_forall_settlesAt R t (k o) _).2 ?_
        rintro x ⟨hx, rfl⟩
        exact h x hx

theorem settleable_pointSettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) : Settleable R t A n Γ → PointSettleable R t A n Γ := by
  rintro ⟨σ, hw, hs⟩ x hx
  exact ⟨σ, hw, (settles_iff_forall_settlesAt R t σ Γ).1 hs x hx⟩

/-! ## The allowance gap: each case has a course, no single course serves all -/

namespace Gap

/-- Three live cases, each acceptable response names the case exactly; test `i` asks "is it `i`?". -/
def R (x y : Fin 3) : Prop := x = y
def t (i x : Fin 3) : Bool := decide (x = i)

theorem point : PointSettleable R t Set.univ 1 (Set.univ : Set (Fin 3)) := by
  intro x _
  refine ⟨.ask x (fun _ => .stop x), ⟨trivial, fun _ => trivial⟩, ?_⟩
  rintro x' ⟨-, h⟩
  simpa [t, R] using h

theorem not_uniform : ¬ Settleable R t Set.univ 1 (Set.univ : Set (Fin 3)) := by
  rintro ⟨σ, hw, hs⟩
  cases σ with
  | stop y =>
      -- two different cases cannot share a response
      have h0 := hs 0 trivial; have h1 := hs 1 trivial
      simp [R] at h0 h1; omega
  | ask i k =>
      obtain ⟨-, hk⟩ := hw
      -- the `false` cell keeps two cases
      have hf := hs false
      cases hkf : k false with
      | ask j k' => have := hk false; rw [hkf] at this; exact this
      | stop y =>
        rw [hkf] at hf
        simp only [settles, cell, t] at hf
        fin_cases i <;> simp [R] at hf <;>
          (first
            | (have a := hf 1 (by decide); have b := hf 2 (by decide); omega)
            | (have a := hf 0 (by decide); have b := hf 2 (by decide); omega)
            | (have a := hf 0 (by decide); have b := hf 1 (by decide); omega))

theorem uniform_two : Settleable R t Set.univ 2 (Set.univ : Set (Fin 3)) := by
  refine ⟨.ask 0 (fun b => if b then .stop 0 else
      .ask 1 (fun c => if c then .stop 1 else .stop 2)), ?_, ?_⟩
  · refine ⟨trivial, fun b => ?_⟩
    cases b
    · exact ⟨trivial, fun c => by cases c <;> trivial⟩
    · trivial
  · intro b
    cases b
    · intro c
      cases c <;> simp [settles, cell, t, R] <;> intro x <;> fin_cases x <;> simp
    · simp [settles, cell, t, R]

end Gap

end A009.Settle
