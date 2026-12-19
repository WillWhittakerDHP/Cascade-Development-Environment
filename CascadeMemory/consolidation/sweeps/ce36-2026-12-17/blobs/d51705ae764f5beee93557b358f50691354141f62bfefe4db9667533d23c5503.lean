import Inquiry.Resolution
import Mathlib

namespace A009.Settle

open Inquiry.Resolution

variable {X Y ι O : Type}

inductive Strat (ι O Y : Type) where
  | stop : Y → Strat ι O Y
  | ask : ι → (O → Strat ι O Y) → Strat ι O Y

def Strat.Within (A : Set ι) : Strat ι O Y → ℕ → Prop
  | .stop _, _ => True
  | .ask _ _, 0 => False
  | .ask i k, n + 1 => i ∈ A ∧ ∀ o, Strat.Within A (k o) n

def cell (t : ι → X → O) (Γ : Set X) (i : ι) (o : O) : Set X := {x | x ∈ Γ ∧ t i x = o}

def settles (R : X → Y → Prop) (t : ι → X → O) : Strat ι O Y → Set X → Prop
  | .stop y, Γ => ∀ x ∈ Γ, R x y
  | .ask i k, Γ => ∀ o, settles R t (k o) (cell t Γ i o)

def settlesAt (R : X → Y → Prop) (t : ι → X → O) : Strat ι O Y → Set X → X → Prop
  | .stop y, Γ, _ => ∀ x' ∈ Γ, R x' y
  | .ask i k, Γ, x => settlesAt R t (k (t i x)) (cell t Γ i (t i x)) x

def Settleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  ∃ σ : Strat ι O Y, σ.Within A n ∧ settles R t σ Γ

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

theorem settleable_mono (R : X → Y → Prop) (t : ι → X → O) {A A' : Set ι} {n n' : ℕ}
    {Γ Γ' : Set X} (hA : A ⊆ A') (hn : n ≤ n') (hΓ : Γ' ⊆ Γ) :
    Settleable R t A n Γ → Settleable R t A' n' Γ' := by
  rintro ⟨σ, hw, hs⟩
  exact ⟨σ, within_mono hA σ hn hw, settles_mono R t σ hΓ hs⟩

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

end A009.Settle
