import BookI.Families
import Cascade.Relational
import Mathlib.Tactic

/-!
# Gen 9 recovery, file D (later books) — small checks over Version N

1. (D-48) answers at a coarse record value are the union of the answers at the fine values over it.
2. (D-51) a record resolves the set-valued question "which output readings are reachable" iff the
   back condition holds *between members of the family*; on the whole carrier this is N's `RightSat`.
3. (D-36) a de Kleer label member is exactly an N support whose admitted family is inhabited;
   exclusion of a union of answer sets is the conjunction of the exclusions.
4. (D-25) hold and slip sets of series and parallel port relations over a linearly ordered
   commutative ring: Minkowski sums with no hypothesis, intersections under sign-passivity, and the
   circulating-flow counterexample without it.  No N declaration is used in part 4.
-/

namespace Gen9Recovery.LaterBooks
open Cascade.Answer Cascade.Family

/-! ## 1. Answers at a record value (D-48) -/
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

/-! ## 2. Reachable output readings and the back condition (D-51) -/
section Middle
variable {X Y B A : Type}

/-- The output readings reachable from `x`. -/
def outs (R : X → Y → Prop) (q : Y → A) (x : X) : Set A := {a | ∃ y, R x y ∧ q y = a}

/-- Family-relative form: `r` resolves the reachable readings on `Γ` iff every step out of a member
with the same record is matched by a step out of *this* member with the same output reading. -/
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

/-- On the whole carrier this is N's right saturation (the back condition). -/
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

/-! ## 3. Labels and supports (D-36) -/
section Labels
open Cascade.Support
variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A)

/-- A de Kleer label member for the exclusion of `X`: a consistent environment that excludes `X`
and is minimal among the consistent environments that do. -/
def IsLabel (C S : Set P) : Prop :=
  S ⊆ C ∧ (fam base prem S).Nonempty ∧ Excludes base prem q X S ∧
    ∀ T, T ⊂ S → (fam base prem T).Nonempty → ¬ Excludes base prem q X T

theorem isLabel_iff (C S : Set P) :
    IsLabel base prem q X C S ↔ IsSupport base prem q X C S ∧ (fam base prem S).Nonempty := by
  constructor
  · rintro ⟨hSC, hne, hx, hmin⟩
    exact ⟨⟨hSC, hx, fun T hT => hmin T hT (hne.mono (fam_anti hT.1))⟩, hne⟩
  · rintro ⟨⟨hSC, hx, hmin⟩, hne⟩
    exact ⟨hSC, hne, hx, fun T hT _ => hmin T hT⟩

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

/-! ## 4. Hold and slip sets (D-25; no N declaration used) -/
section HoldSlip
variable {K : Type} [CommRing K]

variable [LinearOrder K] [IsStrictOrderedRing K] in
/-- `L v i`: the port relation allows drop `v` with flow `i`.  Hold set `{v | L v 0}`, slip set `{i | L 0 i}`. -/
def SignPassive (L : K → K → Prop) : Prop := L 0 0 ∧ ∀ v i, L v i → 0 ≤ v * i

def series (L₁ L₂ : K → K → Prop) (v i : K) : Prop := ∃ v₁ v₂, v = v₁ + v₂ ∧ L₁ v₁ i ∧ L₂ v₂ i
def parallel (L₁ L₂ : K → K → Prop) (v i : K) : Prop := ∃ i₁ i₂, i = i₁ + i₂ ∧ L₁ v i₁ ∧ L₂ v i₂

/-- (a) The hold set of a series pair is the Minkowski sum of the hold sets. -/
theorem hold_series (L₁ L₂ : K → K → Prop) (v : K) :
    series L₁ L₂ v 0 ↔ ∃ v₁ v₂, L₁ v₁ 0 ∧ L₂ v₂ 0 ∧ v = v₁ + v₂ := by
  constructor
  · rintro ⟨v₁, v₂, e, h₁, h₂⟩; exact ⟨v₁, v₂, h₁, h₂, e⟩
  · rintro ⟨v₁, v₂, h₁, h₂, e⟩; exact ⟨v₁, v₂, e, h₁, h₂⟩

/-- (a) The slip set of a parallel pair is the Minkowski sum of the slip sets. -/
theorem slip_parallel (L₁ L₂ : K → K → Prop) (i : K) :
    parallel L₁ L₂ 0 i ↔ ∃ i₁ i₂, L₁ 0 i₁ ∧ L₂ 0 i₂ ∧ i = i₁ + i₂ := by
  constructor
  · rintro ⟨i₁, i₂, e, h₁, h₂⟩; exact ⟨i₁, i₂, h₁, h₂, e⟩
  · rintro ⟨i₁, i₂, h₁, h₂, e⟩; exact ⟨i₁, i₂, e, h₁, h₂⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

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

/-- (b) Under sign-passivity a parallel pair holds exactly the drops both members hold. -/
theorem hold_parallel {L₁ L₂ : K → K → Prop} (h₁ : SignPassive L₁) (h₂ : SignPassive L₂) (v : K) :
    parallel L₁ L₂ v 0 ↔ L₁ v 0 ∧ L₂ v 0 := by
  constructor
  · rintro ⟨i₁, i₂, e, a₁, a₂⟩
    by_cases hv : v = 0
    · subst hv; exact ⟨h₁.1, h₂.1⟩
    · obtain ⟨z₁, z₂⟩ := split_zero hv e (h₁.2 v i₁ a₁) (h₂.2 v i₂ a₂)
      subst z₁; subst z₂; exact ⟨a₁, a₂⟩
  · rintro ⟨a₁, a₂⟩; exact ⟨0, 0, (add_zero 0).symm, a₁, a₂⟩

/-- (b) Under sign-passivity a series pair slips exactly the flows both members slip. -/
theorem slip_series {L₁ L₂ : K → K → Prop} (h₁ : SignPassive L₁) (h₂ : SignPassive L₂) (i : K) :
    series L₁ L₂ 0 i ↔ L₁ 0 i ∧ L₂ 0 i := by
  constructor
  · rintro ⟨v₁, v₂, e, a₁, a₂⟩
    by_cases hi : i = 0
    · subst hi; exact ⟨h₁.1, h₂.1⟩
    · have p₁ : 0 ≤ i * v₁ := by rw [mul_comm]; exact h₁.2 v₁ i a₁
      have p₂ : 0 ≤ i * v₂ := by rw [mul_comm]; exact h₂.2 v₂ i a₂
      obtain ⟨z₁, z₂⟩ := split_zero hi e p₁ p₂
      subst z₁; subst z₂; exact ⟨a₁, a₂⟩
  · rintro ⟨a₁, a₂⟩; exact ⟨0, 0, (add_zero 0).symm, a₁, a₂⟩

end HoldSlip

/-- (c) Without sign-passivity: `{(1, 1)}` and `{(1, -1)}` in parallel hold drop `1` by a circulating
flow, and neither holds it alone. -/
theorem circulating_hold :
    parallel (fun v i : ℤ => v = 1 ∧ i = 1) (fun v i : ℤ => v = 1 ∧ i = -1) 1 0 ∧
      ¬ (fun v i : ℤ => v = 1 ∧ i = 1) 1 0 ∧ ¬ (fun v i : ℤ => v = 1 ∧ i = -1) 1 0 := by
  refine ⟨⟨1, -1, by norm_num, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨_, h⟩; exact absurd h (by norm_num)
  · rintro ⟨_, h⟩; exact absurd h (by norm_num)

end Gen9Recovery.LaterBooks

#print axioms Gen9Recovery.LaterBooks.field_coarse_iff
#print axioms Gen9Recovery.LaterBooks.resolves_outs_iff
#print axioms Gen9Recovery.LaterBooks.resolves_outs_univ_iff_rightSat
#print axioms Gen9Recovery.LaterBooks.isLabel_iff
#print axioms Gen9Recovery.LaterBooks.hold_parallel
#print axioms Gen9Recovery.LaterBooks.slip_series
#print axioms Gen9Recovery.LaterBooks.circulating_hold
