import Cascade.Assembly

/-!
# Unfolding `Cascade.Assembly.Difunctional`

`Difunctional` is a plain `def`, so `simp`, `exact` and `aesop` do not see its
three-edge implication without an explicit `unfold`. These lemmas do that step
once, so later proofs can `rw`/`simp` with them or apply `.mp`/`.mpr` directly.
-/

namespace Research.DifunctionalUnfold

open Cascade.Assembly

variable {X Y : Type}

/-- The definition, stated as an `iff` for `rw` and `simp only`. -/
theorem difunctional_iff (K : X → Y → Prop) :
    Difunctional K ↔ ∀ x x' y y', K x y → K x' y → K x' y' → K x y' :=
  Iff.rfl

/-- Use a difunctionality hypothesis without unfolding it. -/
theorem Difunctional.close {K : X → Y → Prop} (h : Difunctional K)
    {x x' : X} {y y' : Y} (h₁ : K x y) (h₂ : K x' y) (h₃ : K x' y') : K x y' :=
  h x x' y y' h₁ h₂ h₃

/-- Prove difunctionality without unfolding the goal. -/
theorem Difunctional.intro {K : X → Y → Prop}
    (h : ∀ x x' y y', K x y → K x' y → K x' y' → K x y') : Difunctional K :=
  h

/-- Sanity check: equality of readouts is difunctional, proved through the lemmas
above with no `unfold`. -/
example {I : Type} (ι : X → I) (κ : Y → I) :
    Difunctional (fun x y => ι x = κ y) :=
  Difunctional.intro fun _ _ _ _ h₁ h₂ h₃ => h₁.trans (h₂.symm.trans h₃)

example {K : X → Y → Prop} (h : Difunctional K) {x x' : X} {y y' : Y}
    (h₁ : K x y) (h₂ : K x' y) (h₃ : K x' y') : K x y' := by
  rw [difunctional_iff] at h
  exact h _ _ _ _ h₁ h₂ h₃

end Research.DifunctionalUnfold
