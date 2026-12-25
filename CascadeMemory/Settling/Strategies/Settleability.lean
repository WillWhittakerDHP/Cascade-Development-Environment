import Inquiry.Resolution
import Mathlib
import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance

/-!
# Settling strategies

`R x y` says that response `y` is acceptable in case `x`, and `t i x : O` is the outcome of test `i` in `x`; reading a
test does not change the case.  A strategy, a `Tree ι O Y`, asks tests adaptively and ends with a response.  It settles
`Γ` when on every branch the response reached is acceptable throughout that branch's cell (`settles`), equivalently when
in every case of `Γ` it ends with a response acceptable in that case (`settles_iff_run`).

With no reading, `Γ` is settleable iff some response is acceptable throughout it (`settleable_zero_iff`); with one more
reading, iff that holds or some accessible test has all its cells settleable with the remaining allowance
(`settleable_succ_iff`).  If `k` readings settle a first question, and `n` further ones settle `R` among the cases
where any one response to it is acceptable, then `n + k` settle `R` (`settleable_add`).  Settleability is monotone in
the access and the allowance and antitone in the family (`settleable_mono`).  It implies that each case has a
successful strategy (`settleable_pointSettleable`), and not conversely at the same allowance
(`Examples.PointVersusUniform.point`, `Examples.PointVersusUniform.not_uniform`).
-/

namespace Cascade.Settling

open _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

/-- The cell of `Γ` where test `i` gives `o`. -/
def cell (t : ι → X → O) (Γ : Set X) (i : ι) (o : O) : Set X := {x | x ∈ Γ ∧ t i x = o}

/-- Uniform success: every branch ends in a response acceptable throughout its cell. -/
def settles (R : X → Y → Prop) (t : ι → X → O) : Tree ι O Y → Set X → Prop
  | .done y, Γ => ∀ x ∈ Γ, R x y
  | .ask i k, Γ => ∀ o, settles R t (k o) (cell t Γ i o)

/-- Success at one case `x`: the branch `x` follows ends in a response acceptable throughout its cell. -/
def settlesAt (R : X → Y → Prop) (t : ι → X → O) : Tree ι O Y → Set X → X → Prop
  | .done y, Γ, _ => ∀ x' ∈ Γ, R x' y
  | .ask i k, Γ, x => settlesAt R t (k (t i x)) (cell t Γ i (t i x)) x

/-- One strategy settles every case of `Γ` with tests from `A` within `n` readings: the search problem of `R` restricted
to the promise domain `Γ` has a decision tree over the queries `A` of depth at most `n`.  Whether a response
"undetermined" is acceptable is part of `R`. -/
def Settleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  ∃ σ : Tree ι O Y, σ.Within A n ∧ settles R t σ Γ

/-- Each case has a successful strategy, which may depend on the case. -/
def PointSettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : Prop :=
  ∀ x ∈ Γ, ∃ σ : Tree ι O Y, σ.Within A n ∧ settlesAt R t σ Γ x

theorem mem_mentionSome_iff (R : X → Y → Prop) (Γ : Set X) :
    Γ ∈ mentionSome R ↔ ∃ y, ∀ x ∈ Γ, R x y := Iff.rfl

theorem settles_done_iff (R : X → Y → Prop) (t : ι → X → O) (y : Y) (Γ : Set X) :
    settles R t (.done y : Tree ι O Y) Γ ↔ ∀ x ∈ Γ, R x y := Iff.rfl

theorem settleable_zero_iff (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X) :
    Settleable R t A 0 Γ ↔ Γ ∈ mentionSome R := by
  rw [mem_mentionSome_iff]
  constructor
  · rintro ⟨σ, hw, hs⟩
    cases σ with
    | done y => exact ⟨y, hs⟩
    | ask i k => exact hw.elim
  · rintro ⟨y, hy⟩
    exact ⟨.done y, trivial, hy⟩

theorem settles_iff_run (R : X → Y → Prop) (t : ι → X → O) (σ : Tree ι O Y) (Γ : Set X) :
    settles R t σ Γ ↔ ∀ x ∈ Γ, R x (σ.run (fun x i => t i x) x) := by
  induction σ generalizing Γ with
  | done => rfl
  | ask i k ih =>
    simp only [settles, ih, Tree.run]
    exact ⟨fun h x hx => h _ x ⟨hx, rfl⟩, by rintro h _ x ⟨hx, rfl⟩; exact h x hx⟩

theorem settles_mono (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (σ : Tree ι O Y) {Γ Γ' : Set X}, Γ' ⊆ Γ → settles R t σ Γ → settles R t σ Γ'
  | .done _, _, _, h, hs => fun x hx => hs x (h hx)
  | .ask i k, _, _, h, hs => fun o =>
      settles_mono R t (k o)
        (fun x (hx : x ∈ _ ∧ t i x = o) => (⟨h hx.1, hx.2⟩ : x ∈ _ ∧ t i x = o)) (hs o)

theorem within_mono {A A' : Set ι} (hA : A ⊆ A') :
    ∀ (σ : Tree ι O Y) {n n' : ℕ}, n ≤ n' → σ.Within A n → σ.Within A' n'
  | .done _, _, _, _, _ => trivial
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
    | done y => exact Or.inl ⟨y, hs⟩
    | ask i k => exact Or.inr ⟨i, hw.1, fun o => ⟨k o, hw.2 o, hs o⟩⟩
  · rintro (⟨y, hy⟩ | ⟨i, hi, h⟩)
    · exact ⟨.done y, trivial, hy⟩
    · choose k hk using h
      exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem settleable_add {Z : Type} {Q : X → Z → Prop} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n k : ℕ}
    {Γ : Set X} (hQ : Settleable Q t A k Γ) (h : ∀ z, Settleable R t A n {x ∈ Γ | Q x z}) :
    Settleable R t A (n + k) Γ := by
  induction k generalizing Γ with
  | zero =>
    obtain ⟨z, hz⟩ := (settleable_zero_iff ..).1 hQ
    exact settleable_mono R t subset_rfl le_rfl (by exact fun x hx => ⟨hx, hz x hx⟩) (h z)
  | succ k ih =>
    obtain ⟨z, hz⟩ | ⟨i, hi, hc⟩ := (settleable_succ_iff ..).1 hQ
    · exact settleable_mono R t subset_rfl (Nat.le_add_right ..) (by exact fun x hx => ⟨hx, hz x hx⟩) (h z)
    · exact (settleable_succ_iff ..).2 (.inr ⟨i, hi, fun o => ih (hc o) fun z =>
        settleable_mono R t subset_rfl le_rfl (by exact fun _ hx => ⟨hx.1.1, hx.2⟩) (h z)⟩)

theorem settles_iff_forall_settlesAt (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (σ : Tree ι O Y) (Γ : Set X), settles R t σ Γ ↔ ∀ x ∈ Γ, settlesAt R t σ Γ x
  | .done y, Γ => by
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

/-! ## A strategy for each case and none for all -/

namespace Examples.PointVersusUniform

/-- Three cases; the acceptable response names the case, and test `i` asks "is it `i`?". -/
def R (x y : Fin 3) : Prop := x = y
def t (i x : Fin 3) : Bool := decide (x = i)

theorem point : PointSettleable R t Set.univ 1 (Set.univ : Set (Fin 3)) := by
  intro x _
  refine ⟨.ask x (fun _ => .done x), ⟨trivial, fun _ => trivial⟩, ?_⟩
  rintro x' ⟨-, h⟩
  simpa [t, R] using h

theorem not_uniform : ¬ Settleable R t Set.univ 1 (Set.univ : Set (Fin 3)) := by
  rintro ⟨σ, hw, hs⟩
  cases σ with
  | done y =>
      -- two different cases cannot share a response
      have h0 := hs 0 trivial; have h1 := hs 1 trivial
      simp [R] at h0 h1; omega
  | ask i k =>
      obtain ⟨-, hk⟩ := hw
      -- the `false` cell keeps two cases
      have hf := hs false
      cases hkf : k false with
      | ask j k' => have := hk false; rw [hkf] at this; exact this
      | done y =>
        rw [hkf] at hf
        simp only [settles, cell, t] at hf
        fin_cases i <;> simp [R] at hf <;>
          (first
            | (have a := hf 1 (by decide); have b := hf 2 (by decide); omega)
            | (have a := hf 0 (by decide); have b := hf 2 (by decide); omega)
            | (have a := hf 0 (by decide); have b := hf 1 (by decide); omega))

end Examples.PointVersusUniform

end Cascade.Settling
