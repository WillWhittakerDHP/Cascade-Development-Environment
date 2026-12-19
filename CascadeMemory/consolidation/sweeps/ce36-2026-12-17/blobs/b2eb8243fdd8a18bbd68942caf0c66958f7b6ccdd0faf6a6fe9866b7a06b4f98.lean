import Inquiry.Resolution
import Mathlib

/-!
Verbatim excerpt (definitions and the theorems used) of A009/Settle.lean, A009/Obstruct.lean,
A009/FreeAccess.lean and A009/Characterize.lean from workspace a009-settle-c (branch
lab/a009-settle-c), copied by B011 critic-1 so that the A009 settling notions and
Choice.Transversal can be imported together. Only the import lines and the gathering into one
namespace differ.
-/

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

def Settleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  ∃ σ : Strat ι O Y, σ.Within A n ∧ settles R t σ Γ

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

/-- From A009/Obstruct.lean. -/
def Inseparable (t : ι → X → O) (A : Set ι) (Δ : Set X) : Prop :=
  ∀ i ∈ A, ∀ x ∈ Δ, ∀ x' ∈ Δ, t i x = t i x'

theorem warrant_of_settles_inseparable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    ∀ (σ : Strat ι O Y) (n : ℕ) {Γ Δ : Set X}, σ.Within A n → settles R t σ Γ →
      Δ ⊆ Γ → Δ.Nonempty → Inseparable t A Δ → Δ ∈ mentionSome R
  | .stop y, _, _, _, _, hs, hΔ, _, _ => ⟨y, fun x hx => hs x (hΔ hx)⟩
  | .ask _ _, 0, _, _, hw, _, _, _, _ => hw.elim
  | .ask i k, n + 1, Γ, Δ, hw, hs, hΔ, ⟨d, hd⟩, hsep => by
      refine warrant_of_settles_inseparable R t A (k (t i d)) n (hw.2 _) (hs (t i d)) ?_ ⟨d, hd⟩ hsep
      intro x hx
      exact (⟨hΔ hx, hsep i hw.1 x hx d hd⟩ : x ∈ Γ ∧ t i x = t i d)

theorem not_settleable_of_obstruction (R : X → Y → Prop) (t : ι → X → O) (A : Set ι)
    {Γ Δ : Set X} (hΔ : Δ ⊆ Γ) (hne : Δ.Nonempty) (hsep : Inseparable t A Δ)
    (hno : Δ ∉ mentionSome R) (n : ℕ) : ¬ Settleable R t A n Γ := by
  rintro ⟨σ, hw, hs⟩
  exact hno (warrant_of_settles_inseparable R t A σ n hw hs hΔ hne hsep)

/-- From A009/FreeAccess.lean (namespace there: A009.FreeAccess). -/
theorem settleable_readAll [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι)
    (L : List ι) : (∀ i ∈ L, i ∈ A) → ∀ (Γ : Set X),
      (∀ x ∈ Γ, ∃ y, ∀ x' ∈ Γ, (∀ i ∈ L, t i x' = t i x) → R x' y) →
      Settleable R t A L.length Γ := by
  induction L with
  | nil =>
    intro _ Γ h
    rw [List.length_nil, settleable_zero_iff, mem_mentionSome_iff]
    rcases Γ.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact ⟨Classical.arbitrary Y, fun x hx => by rw [he] at hx; exact hx.elim⟩
    · obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, fun x' hx' => hy x' hx' (fun i hi => (List.not_mem_nil hi).elim)⟩
  | cons i L ih =>
    intro hL Γ h
    rw [List.length_cons, settleable_succ_iff]
    right
    refine ⟨i, hL i List.mem_cons_self, fun o => ?_⟩
    apply ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))
    rintro x ⟨hx, hxo⟩
    obtain ⟨y, hy⟩ := h x hx
    refine ⟨y, fun x' hx' hag => hy x' hx'.1 ?_⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [hx'.2, hxo]
    · exact hag j hj

/-- From A009/Characterize.lean, verbatim proof. -/
theorem settleable_iff_no_obstruction [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑A : Set ι) n Γ) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t (↑A : Set ι) Δ → Δ ∈ mentionSome R := by
  constructor
  · rintro ⟨n, hn⟩ Δ hΔ hne hsep
    by_contra hno
    exact not_settleable_of_obstruction R t _ hΔ hne hsep hno n hn
  · intro h
    refine ⟨A.toList.length, settleable_readAll R t (↑A : Set ι) A.toList
      (fun i hi => Finset.mem_coe.2 (Finset.mem_toList.1 hi)) Γ ?_⟩
    intro x hx
    obtain ⟨y, hy⟩ := h {x' | x' ∈ Γ ∧ ∀ i ∈ A.toList, t i x' = t i x}
      (fun x' hx' => hx'.1) ⟨x, hx, fun _ _ => rfl⟩
      (fun i hi a ha b hb => by
        rw [ha.2 i (Finset.mem_toList.2 (Finset.mem_coe.1 hi)),
          hb.2 i (Finset.mem_toList.2 (Finset.mem_coe.1 hi))])
    exact ⟨y, fun x' hx' hag => hy x' ⟨hx', hag⟩⟩

namespace Gap

def R (x y : Fin 3) : Prop := x = y
def t (i x : Fin 3) : Bool := decide (x = i)

end Gap

end A009.Settle
