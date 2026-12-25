import Cascade.Excursion.Seal
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic

/-!
# Families of excursion relations derived from outside step relations

The families `Correlated` and `Disjunctive` of `Cascade.Excursion` give their excursion relations directly.  No two step
relations with the in-steps `Correlated.Ein` have the excursions `σ₁` and `σ₂` over one inside and interface
(`Correlated.not_derived`).  `DerivedPair` has another pair, derived from sealed step relations, for which the union
allows a route that each member refuses (`DerivedPair.union_not_exact`).  The disjunctive family is derived
(`Disjunctive.derived`).
-/

set_option autoImplicit false

namespace Cascade.Excursion

theorem exc_iff_outStep {V : Type} {E : V → V → Prop} {In Face : V → Prop}
    (hf : ∀ x y, OutStep E In x y → Face x ∧ Face y) (hc : ∀ x y z, OutStep E In x y → ¬ OutStep E In y z)
    (k : Nat) (x y : V) : Exc E In Face k x y ↔ k = 1 ∧ OutStep E In x y := by
  refine ⟨fun ⟨_, _, hk, w⟩ => ?_, fun ⟨hk, h⟩ => hk ▸ ⟨(hf x y h).1, (hf x y h).2, le_rfl, .cons h (.nil y)⟩⟩
  cases w with
  | nil => omega
  | cons h w => cases w with
    | nil => exact ⟨rfl, h⟩
    | cons h' _ => exact absurd h' (hc _ _ _ h)

theorem Correlated.not_derived : ¬ ∃ (In Face : Fin 6 → Prop) (E₁ E₂ : Fin 6 → Fin 6 → Prop),
    (∀ x y, InStep E₁ In x y ↔ Ein x y) ∧ (∀ j x y, Exc E₁ In Face j x y ↔ σ₁ j x y) ∧
      ∀ j x y, Exc E₂ In Face j x y ↔ σ₂ j x y := by
  rintro ⟨In, Face, E₁, E₂, hi, h₁, h₂⟩
  -- the excursion `1 ⇝ 2` puts `2` outside the inside and `3 ⇝ 4` puts `3` there, so `2 → 3` is no in-step
  obtain ⟨-, m, h⟩ := ((h₁ 1 1 2).2 ⟨rfl, rfl, rfl⟩).2.2.2.ends le_rfl
  obtain ⟨⟨m', h'⟩, -⟩ := ((h₂ 1 3 4).2 ⟨rfl, rfl, rfl⟩).2.2.2.ends le_rfl
  exact ((hi 2 3).2 (.inr (.inl ⟨rfl, rfl⟩))).2.elim h.2.2 h'.2.1

namespace DerivedPair

def In (x : Fin 6) : Prop := x = 0 ∨ x = 5
def Face (x : Fin 6) : Prop := x ≠ 0 ∧ x ≠ 5
/-- The common in-steps. -/
def Ein (x y : Fin 6) : Prop := (x = 0 ∧ y = 1) ∨ (x = 4 ∧ y = 5)
def E₁ (x y : Fin 6) : Prop := Ein x y ∨ (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 4)
def E₂ (x y : Fin 6) : Prop := Ein x y ∨ (x = 2 ∧ y = 3)

theorem split : (Sealed E₁ In Face ∧ Sealed E₂ In Face) ∧
    ∀ x y, (InStep E₁ In x y ↔ Ein x y) ∧ (InStep E₂ In x y ↔ Ein x y) := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> simp only [InStep, E₁, E₂, Ein, In, Face] <;> decide

theorem exc₁ (j : Nat) (x y : Fin 6) :
    Exc E₁ In Face j x y ↔ j = 1 ∧ ((x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 4)) := by
  rw [exc_iff_outStep] <;> simp only [OutStep, E₁, Ein, In, Face] <;> (intros; omega)

theorem exc₂ (j : Nat) (x y : Fin 6) : Exc E₂ In Face j x y ↔ j = 1 ∧ x = 2 ∧ y = 3 := by
  rw [exc_iff_outStep] <;> simp only [OutStep, E₂, Ein, In, Face] <;> (intros; omega)

theorem union_not_exact (ℓ : Nat) :
    ¬ RouteW (Summary Ein (Exc E₁ In Face)) (· = 0) (· = 5) ℓ ∧
      ¬ RouteW (Summary Ein (Exc E₂ In Face)) (· = 0) (· = 5) ℓ ∧
      RouteW (Summary Ein fun j x y => Exc E₁ In Face j x y ∨ Exc E₂ In Face j x y) (· = 0) (· = 5) 5 := by
  refine ⟨?_, ?_, 0, 5, 5, rfl, rfl, by omega, le_rfl, ?_⟩
  · rintro ⟨a, c, k, rfl, rfl, -, -, w⟩
    have := Correlated.closed (fun x => x = 0 ∨ x = 1 ∨ x = 2)
      (by intro j x y h; simp only [Summary, Ein, exc₁] at h; omega) w (.inl rfl)
    omega
  · rintro ⟨a, c, k, rfl, rfl, -, -, w⟩
    have := Correlated.closed (fun x => x = 0 ∨ x = 1)
      (by intro j x y h; simp only [Summary, Ein, exc₂] at h; omega) w (.inl rfl)
    omega
  · simp only [exc₁, exc₂]
    exact .cons (j := 1) (m := 1) (by simp [Summary, Ein]) (.cons (j := 1) (m := 2) (by simp [Summary])
      (.cons (j := 1) (m := 3) (by simp [Summary]) (.cons (j := 1) (m := 4) (by simp [Summary])
        (.cons (j := 1) (m := 5) (by simp [Summary, Ein]) (.nil 5)))))

end DerivedPair

theorem Disjunctive.derived : ∃ (In Face : Fin 6 → Prop) (E₁ E₂ : Fin 6 → Fin 6 → Prop),
    (Sealed E₁ In Face ∧ Sealed E₂ In Face) ∧ (∀ x y, (InStep E₁ In x y ↔ Ein x y) ∧ (InStep E₂ In x y ↔ Ein x y)) ∧
      (∀ j x y, Exc E₁ In Face j x y ↔ τ₁ j x y) ∧ ∀ j x y, Exc E₂ In Face j x y ↔ τ₂ j x y := by
  refine ⟨fun x => x = 0 ∨ x = 5, fun x => x = 1 ∨ x = 2 ∨ x = 3, fun x y => Ein x y ∨ (x = 1 ∧ y = 2),
    fun x y => Ein x y ∨ (x = 1 ∧ y = 3), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, fun j x y => ?_, fun j x y => ?_⟩
  iterate 5 · simp only [InStep, Ein]; decide
  all_goals
    rw [exc_iff_outStep] <;> simp only [OutStep, Ein, τ₁, τ₂] <;> (intros; omega)

end Cascade.Excursion
