import Cascade.Language.Polarity
import CascadeMemory.Dynamics.Bisimulation.PositiveModalFormulas
import CascadeMemory.Language.Preservation.FiniteConverses

/-!
# Formulas over assignments as positive modal formulas

Formulas of the many-sorted language, with named variables and partial names, are positive modal formulas over the
system of assignments: giving a variable a value of a sort is a step, and the literals are the atoms and their
negations.  The translations `toModal` and `ofModal` keep the meaning (`holds_toModal`, `sat_ofModal`) and the depth of
nested quantifiers (`depth_toModal`, `depth_ofModal`), for any signature and any domains.  So for a finite set `F` of
literals and a finite set `B` of variables with sorts, the formulas over `F` and `B` of depth at most `n` are carried
from one assignment to another iff `n` directed rounds over `F` and `B` are possible (`carries_over_iff_rounds`).
-/

set_option autoImplicit false

namespace Cascade.Language

/-- The nesting depth of quantifiers. -/
def Formula.depth {σ : Signature} : Formula σ → ℕ
  | .tt | .ff | .rel _ _ | .eq _ _ => 0
  | .not φ => depth φ
  | .and φ ψ | .or φ ψ => max (depth φ) (depth ψ)
  | .ex _ _ φ | .all _ _ φ => depth φ + 1

namespace BoundedRounds

open Function Dynamics.Bisimulation

variable {σ : Signature} {E E' : Type}

/-- Assignments, with a step labelled `(x, s)` for each value of sort `s` given to the variable `x`. -/
def assignments (I : Interp σ E) : LTS (Assign E) (ℕ × σ.sort) :=
  ⟨fun a ρ ρ' => ∃ e ∈ I.dom a.2, ρ' = update ρ a.1 (some e)⟩

theorem exists_step {I : Interp σ E} {a : ℕ × σ.sort} {ρ : Assign E} {p : Assign E → Prop} :
    (∃ ρ', (assignments I).step a ρ ρ' ∧ p ρ') ↔ ∃ e ∈ I.dom a.2, p (update ρ a.1 (some e)) :=
  ⟨fun ⟨_, ⟨e, he, rfl⟩, h⟩ => ⟨e, he, h⟩, fun ⟨e, he, h⟩ => ⟨_, ⟨e, he, rfl⟩, h⟩⟩

theorem forall_step {I : Interp σ E} {a : ℕ × σ.sort} {ρ : Assign E} {p : Assign E → Prop} :
    (∀ ρ', (assignments I).step a ρ ρ' → p ρ') ↔ ∀ e ∈ I.dom a.2, p (update ρ a.1 (some e)) :=
  ⟨fun h e he => h _ ⟨e, he, rfl⟩, fun h _ ⟨e, he, h'⟩ => h' ▸ h e he⟩

variable (σ) in
/-- Relation atoms and equalities; the second component is `false` for their negations. -/
abbrev Lit := (σ.rel × List Term ⊕ Term × Term) × Bool

/-- The atom of a literal, without the sign. -/
def Lit.atom : Lit σ → Formula σ
  | (.inl (r, ts), _) => .rel r ts
  | (.inr (t, u), _) => .eq t u

/-- The assignments that satisfy a literal. -/
def val (I : Interp σ E) (l : Lit σ) : Set (Assign E) := {ρ | sat I ρ l.atom ↔ l.2 = true}

/-- The literals whose symbol, if any, is in `P` for an atom and in `N` for a negated atom. -/
def lits (P N : Set σ.rel) : Set (Lit σ) :=
  {l | match l with
    | (.inl (r, _), true) => r ∈ P
    | (.inl (r, _), false) => r ∈ N
    | (.inr _, _) => True}

/-- The positive modal formula for `φ`, or for its negation if the second argument is `false`. -/
def toModal : Formula σ → Bool → PositiveModal.Formula (Lit σ) (ℕ × σ.sort)
  | .tt, true | .ff, false => .tt
  | .tt, false | .ff, true => .ff
  | .not φ, b => toModal φ !b
  | .and φ ψ, true => .and (toModal φ true) (toModal ψ true)
  | .and φ ψ, false => .or (toModal φ false) (toModal ψ false)
  | .or φ ψ, true => .or (toModal φ true) (toModal ψ true)
  | .or φ ψ, false => .and (toModal φ false) (toModal ψ false)
  | .rel r ts, b => .lit (.inl (r, ts), b)
  | .eq t u, b => .lit (.inr (t, u), b)
  | .ex x s φ, true => .dia (x, s) (toModal φ true)
  | .ex x s φ, false => .box (x, s) (toModal φ false)
  | .all x s φ, true => .box (x, s) (toModal φ true)
  | .all x s φ, false => .dia (x, s) (toModal φ false)

theorem holds_toModal (I : Interp σ E) (φ : Formula σ) (b : Bool) (ρ : Assign E) :
    (toModal φ b).Holds (assignments I) (val I) ρ ↔ (sat I ρ φ ↔ b = true) := by
  induction φ generalizing b ρ with
  | rel | eq => rfl
  | tt | ff => cases b <;> simp [toModal, PositiveModal.Formula.Holds, sat]
  | not φ ih => cases b <;> simp [toModal, ih, sat]
  | and φ ψ ih ih' | or φ ψ ih ih' =>
    cases b <;> simp [toModal, PositiveModal.Formula.Holds, sat, ih, ih', imp_iff_not_or]
  | ex x s φ ih | all x s φ ih =>
    cases b <;> simp [toModal, PositiveModal.Formula.Holds, sat, exists_step, forall_step, ih]

/-- The formula of the language that says what a positive modal formula says of an assignment. -/
def ofModal : PositiveModal.Formula (Lit σ) (ℕ × σ.sort) → Formula σ
  | .lit l => if l.2 then l.atom else .not l.atom
  | .tt => .tt
  | .ff => .ff
  | .and φ ψ => .and (ofModal φ) (ofModal ψ)
  | .or φ ψ => .or (ofModal φ) (ofModal ψ)
  | .dia a φ => .ex a.1 a.2 (ofModal φ)
  | .box a φ => .all a.1 a.2 (ofModal φ)

theorem sat_ofModal (I : Interp σ E) (φ : PositiveModal.Formula (Lit σ) (ℕ × σ.sort)) (ρ : Assign E) :
    sat I ρ (ofModal φ) ↔ φ.Holds (assignments I) (val I) ρ := by
  induction φ generalizing ρ with
  | lit l => obtain ⟨l, _ | _⟩ := l <;> simp [ofModal, sat, PositiveModal.Formula.Holds, val]
  | tt | ff => rfl
  | and φ ψ ih ih' => exact and_congr (ih ρ) (ih' ρ)
  | or φ ψ ih ih' => exact or_congr (ih ρ) (ih' ρ)
  | dia a φ ih | box a φ ih =>
    simp only [ofModal, sat, PositiveModal.Formula.Holds, exists_step, forall_step, ih]

theorem depth_toModal (φ : Formula σ) (b : Bool) : (toModal φ b).depth = φ.depth := by
  induction φ generalizing b with
  | _ => cases b <;> simp_all [toModal, PositiveModal.Formula.depth, Formula.depth]

theorem depth_ofModal (φ : PositiveModal.Formula (Lit σ) (ℕ × σ.sort)) : (ofModal φ).depth = φ.depth := by
  induction φ with
  | lit l => obtain ⟨⟨r, ts⟩ | ⟨t, u⟩, _ | _⟩ := l <;> rfl
  | _ => simp_all [ofModal, PositiveModal.Formula.depth, Formula.depth]

theorem toModal_ofModal (φ : PositiveModal.Formula (Lit σ) (ℕ × σ.sort)) : toModal (ofModal φ) true = φ := by
  induction φ with
  | lit l => obtain ⟨⟨r, ts⟩ | ⟨t, u⟩, _ | _⟩ := l <;> rfl
  | _ => simp_all [ofModal, toModal]

/-- The literals of the formula lie in `F` and its quantified variables, with their sorts, in `B`.  An atom counts as
negated if it stands under an odd number of negations. -/
def Over (F : Set (Lit σ)) (B : Set (ℕ × σ.sort)) (φ : Formula σ) : Prop := (toModal φ true).Over F B

theorem over_ofModal {F : Set (Lit σ)} {B : Set (ℕ × σ.sort)} {χ : PositiveModal.Formula (Lit σ) (ℕ × σ.sort)} :
    Over F B (ofModal χ) ↔ χ.Over F B := by
  rw [Over, toModal_ofModal]

theorem carries_over_iff_rounds {F : Set (Lit σ)} {B : Set (ℕ × σ.sort)} (hF : F.Finite) (hB : B.Finite) {n : ℕ}
    {I : Interp σ E} {J : Interp σ E'} {ρ : Assign E} {ρ' : Assign E'} :
    Carries {φ | Over F B φ ∧ φ.depth ≤ n} I ρ J ρ' ↔
      PositiveModal.Rounds F B (assignments I) (val I) (assignments J) (val J) n ρ ρ' := by
  have := hF.to_subtype
  have := hB.to_subtype
  rw [← PositiveModal.carries_iff_rounds]
  constructor
  · intro h φ hφ hn
    rw [← sat_ofModal, ← sat_ofModal]
    exact h _ ⟨over_ofModal.2 hφ, (depth_ofModal φ).trans_le hn⟩
  · intro h φ hφ
    simpa [holds_toModal] using h _ hφ.1 ((depth_toModal φ true).trans_le hφ.2)

end BoundedRounds

end Cascade.Language
