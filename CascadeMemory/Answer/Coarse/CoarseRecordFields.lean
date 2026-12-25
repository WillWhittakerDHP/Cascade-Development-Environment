import BookI.Families
import Cascade.Relational
import Mathlib.Tactic

/-!
# Coarse records, reachable readings, exclusions, and hold and slip sets

1. The answers at a coarse record value are the union of the answers at the fine values over it (`field_coarse_iff`).
2. A record resolves the set-valued question "which output readings are reachable" iff the back condition holds
   *between members of the family* (`resolves_outs_iff`); on the whole carrier this is `Cascade.Relational.RightSat`.
3. Exclusion of a union of answer sets is the conjunction of the exclusions (`excludes_union_iff`).
4. Hold and slip sets of series and parallel port relations.  The hold set of a series pair and the slip set of a
   parallel pair are Minkowski sums, by the definitions of `series` and `parallel`; if the second member of
   a series pair holds only `0`, the pair holds what the first does (`hold_series_of_zero`).  The hold set of a
   parallel pair and the slip set of a series pair are intersections if both relations are sign-passive over a linearly
   ordered commutative ring (`hold_parallel`, `slip_series`), as proportionality, no flow and no drop are
   (`signPassive_basic`), and a circulating flow shows that this can fail otherwise (`circulating_hold`).
-/

namespace Cascade.Answer.Coarse
open Cascade.Answer Cascade.Family

/-! ## 1. Answers at a record value -/
section Fibres
variable {M O O' A : Type}

theorem field_coarse_iff (Γ : Set M) (fine : M → O) (π : O → O') (q : M → A) (b : O') (a : A) :
    a ∈ Field (restrict Γ fun m => π (fine m) = b) q ↔
      ∃ o, π o = b ∧ a ∈ Field (restrict Γ fun m => fine m = o) q := by
  constructor
  · rintro ⟨m, ⟨hm, hb⟩, rfl⟩
    exact ⟨fine m, hb, m, ⟨hm, rfl⟩, rfl⟩
  · rintro ⟨o, ho, m, ⟨hm, rfl⟩, rfl⟩
    exact ⟨m, ⟨hm, ho⟩, rfl⟩

end Fibres

/-! ## 2. Reachable output readings and the back condition -/
section Middle
variable {X Y B A : Type}

/-- The output readings reachable from `x`. -/
def outs (R : X → Y → Prop) (q : Y → A) (x : X) : Set A := {a | ∃ y, R x y ∧ q y = a}

theorem resolves_outs_iff (Γ : Set X) (R : X → Y → Prop) (r : X → B) (q : Y → A) :
    Cascade.Observation.Resolves Γ r (outs R q) ↔
      ∀ x ∈ Γ, ∀ x' ∈ Γ, r x = r x' → ∀ y', R x' y' → ∃ y, R x y ∧ q y = q y' := by
  constructor
  · intro h x hx x' hx' he y' hy'
    have e : outs R q x = outs R q x' := h x hx x' hx' he
    have h2 : q y' ∈ outs R q x' := ⟨y', hy', rfl⟩
    rw [← e] at h2
    exact h2
  · intro h x hx x' hx' he
    apply Set.ext
    intro a
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y2, hy2, e⟩ := h x' hx' x hx he.symm y hy
      exact ⟨y2, hy2, e⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y2, hy2, e⟩ := h x hx x' hx' he y hy
      exact ⟨y2, hy2, e⟩

theorem resolves_outs_univ_iff_rightSat (R : X → Y → Prop) (r : X → B) (q : Y → A) :
    Cascade.Observation.Resolves Set.univ r (outs R q) ↔
      Cascade.Relational.RightSat r (fun x a => a ∈ outs R q x) := by
  constructor
  · intro h m m' c he hc
    have e : outs R q m = outs R q m' := h m trivial m' trivial he
    show c ∈ outs R q m
    rw [e]
    exact hc
  · intro h x _ x' _ he
    apply Set.ext
    intro a
    exact ⟨fun ha => h x' x a he.symm ha, fun ha => h x x' a he ha⟩

end Middle

/-! ## 3. Exclusion of a union -/
section Labels
open Cascade.Support
variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A)

theorem excludes_union_iff (X' : Set A) (T : Set P) :
    Excludes base prem q (X ∪ X') T ↔ Excludes base prem q X T ∧ Excludes base prem q X' T := by
  constructor
  · intro h
    exact ⟨fun m hm hx => h m hm (Or.inl hx), fun m hm hx => h m hm (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ m hm hx
    rcases hx with hx | hx
    · exact h1 m hm hx
    · exact h2 m hm hx

end Labels

/-! ## 4. Hold and slip sets -/
section Sums
variable {K : Type}

def series [Add K] (L₁ L₂ : K → K → Prop) (v i : K) : Prop := ∃ v₁ v₂, v = v₁ + v₂ ∧ L₁ v₁ i ∧ L₂ v₂ i
def parallel [Add K] (L₁ L₂ : K → K → Prop) (v i : K) : Prop := ∃ i₁ i₂, i = i₁ + i₂ ∧ L₁ v i₁ ∧ L₂ v i₂

theorem hold_series_of_zero [AddZeroClass K] {L₁ L₂ : K → K → Prop} (h : ∀ v, L₂ v 0 ↔ v = 0) (v : K) :
    series L₁ L₂ v 0 ↔ L₁ v 0 := by
  simp [series, h]

end Sums

section HoldSlip
variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `L v i`: the port relation allows drop `v` with flow `i`.  Hold set `{v | L v 0}`, slip set `{i | L 0 i}`.
Sign-passive: the state `(0, 0)` is allowed, and no allowed drop and flow have opposite signs. -/
def SignPassive (L : K → K → Prop) : Prop := L 0 0 ∧ ∀ v i, L v i → 0 ≤ v * i

theorem signPassive_basic :
    SignPassive (fun v i : K => i = v) ∧ SignPassive (fun _ i : K => i = 0) ∧ SignPassive fun v _ : K => v = 0 :=
  ⟨⟨rfl, fun v _ h => h ▸ mul_self_nonneg v⟩, ⟨rfl, fun v _ h => by simp [h]⟩, ⟨rfl, fun _ i h => by simp [h]⟩⟩

private theorem split_zero {a b c : K} (hc : c ≠ 0) (e : 0 = a + b) (pa : 0 ≤ c * a) (pb : 0 ≤ c * b) :
    a = 0 ∧ b = 0 := by
  have hb : b = -a := by linear_combination (-1 : K) * e
  have hz : c * a = 0 := by
    apply le_antisymm _ pa
    have h3 : c * b = -(c * a) := by rw [hb]; ring
    rw [h3] at pb
    exact neg_nonneg.mp pb
  have ha : a = 0 := (mul_eq_zero.mp hz).resolve_left hc
  exact ⟨ha, by rw [hb, ha, neg_zero]⟩

theorem hold_parallel {L₁ L₂ : K → K → Prop} (h₁ : SignPassive L₁) (h₂ : SignPassive L₂) (v : K) :
    parallel L₁ L₂ v 0 ↔ L₁ v 0 ∧ L₂ v 0 := by
  constructor
  · rintro ⟨i₁, i₂, e, a₁, a₂⟩
    by_cases hv : v = 0
    · subst hv; exact ⟨h₁.1, h₂.1⟩
    · obtain ⟨z₁, z₂⟩ := split_zero hv e (h₁.2 v i₁ a₁) (h₂.2 v i₂ a₂)
      subst z₁; subst z₂; exact ⟨a₁, a₂⟩
  · rintro ⟨a₁, a₂⟩; exact ⟨0, 0, (add_zero 0).symm, a₁, a₂⟩

theorem slip_series {L₁ L₂ : K → K → Prop} (h₁ : SignPassive L₁) (h₂ : SignPassive L₂) (i : K) :
    series L₁ L₂ 0 i ↔ L₁ 0 i ∧ L₂ 0 i :=
  hold_parallel (L₁ := flip L₁) (L₂ := flip L₂) ⟨h₁.1, fun v i h => mul_comm i v ▸ h₁.2 i v h⟩
    ⟨h₂.1, fun v i h => mul_comm i v ▸ h₂.2 i v h⟩ i

end HoldSlip

theorem circulating_hold :
    parallel (fun v i : ℤ => v = 1 ∧ i = 1) (fun v i : ℤ => v = 1 ∧ i = -1) 1 0 ∧
      ¬ (fun v i : ℤ => v = 1 ∧ i = 1) 1 0 ∧ ¬ (fun v i : ℤ => v = 1 ∧ i = -1) 1 0 := by
  refine ⟨⟨1, -1, by norm_num, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨_, h⟩; exact absurd h (by norm_num)
  · rintro ⟨_, h⟩; exact absurd h (by norm_num)

end Cascade.Answer.Coarse
