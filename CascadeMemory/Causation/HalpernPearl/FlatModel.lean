import CascadeMemory.Causation.Actual.MinimalEdits
import CascadeMemory.DutyAssignment.Contribution.ButFor

/-!
# Original and modified causes as contributions in a model with roots only

Every configuration of the independently settable coordinates is admitted, and the effect `f` is any predicate of the
configuration.  `OriginalCause`, `UpdatedCause` and `ModifiedCause` are the singleton causes of
`Actual.MinimalEdits`; `Pivotal` and `CanMatterAt` are those of `DutyAssignment.Contribution`.

* `originalCause_iff_canMatterAt`: `i` is an original cause exactly when it can matter at its actual value.
* `modifiedCause_iff_pivotal`: `i` is a modified cause exactly when it is but-for at the actual configuration.
* `Examples.IdleRoots.orig`, `not_upd`, `not_mod`: for `C = x₁ ∨ (x₀ ∧ x₂)` at `(1,1,0)`,
  `x₀ = 1` is an original cause, but neither an updated nor a modified cause.
* `Examples.IdleRoots.no_hp_contingency`: if changing `x₀` to `0` in `w` makes `C` fail, then `C` also fails at the
  configuration with the value of `w` at `x₁` and the actual values elsewhere.
-/

set_option autoImplicit false

namespace Cascade.Causation.HalpernPearl

open Actual.MinimalEdits
open DutyAssignment.Contribution (Pivotal CanMatterAt)

section

variable {ι : Type} [DecidableEq ι] {α : ι → Type}

theorem update_eq_of_onlyAt {a y : ∀ i, α i} {i : ι} (h : DutyAssignment.Contribution.OnlyAt i a y) :
    Function.update a i (y i) = y :=
  Function.update_eq_iff.2 ⟨rfl, h⟩

theorem originalCause_iff_canMatterAt (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) :
    OriginalCause f a i ↔ CanMatterAt Set.univ {x | f x} i a := by
  constructor
  · rintro ⟨ha, b, v, hb, hfb, hn⟩
    exact ⟨trivial, ha, b, hb, trivial, hfb, _, trivial, fun j hj => (Function.update_of_ne hj _ _).symm, hn⟩
  · rintro ⟨-, ha, w, hw, -, hfw, y, -, hy, hn⟩
    exact ⟨ha, w, y i, hw, hfw, by rwa [update_eq_of_onlyAt hy]⟩

theorem modifiedCause_iff_pivotal (f : (∀ i, α i) → Prop) (a : ∀ i, α i) (i : ι) :
    ModifiedCause f a i ↔ Pivotal Set.univ {x | f x} i a := by
  constructor
  · rintro ⟨ha, v, hn⟩
    exact ⟨trivial, ha, _, trivial, fun j hj => (Function.update_of_ne hj _ _).symm, hn⟩
  · rintro ⟨-, ha, y, -, hy, hn⟩
    exact ⟨ha, y i, by rwa [update_eq_of_onlyAt hy]⟩

end

/-- The formula as a set of configurations. -/
def toSet {ι : Type} (C : (ι → Bool) → Bool) : Set (ι → Bool) := {x | C x = true}

namespace Examples.IdleRoots

/-- `C = x₁ ∨ (x₀ ∧ x₂)`. -/
def C (x : Fin 3 → Bool) : Bool := x 1 || (x 0 && x 2)

def act : Fin 3 → Bool := ![true, true, false]

theorem orig : OriginalCause (α := fun _ => Bool) (C · = true) act 0 := by
  unfold OriginalCause; decide

theorem not_upd : ¬ UpdatedCause (α := fun _ => Bool) (C · = true) act 0 := by
  unfold UpdatedCause; decide

theorem not_mod : ¬ ModifiedCause (α := fun _ => Bool) (C · = true) act 0 := by
  unfold ModifiedCause; decide

theorem no_hp_contingency (w : Fin 3 → Bool) (hflip : Function.update w 0 false ∉ toSet C) :
    (fun j => if j = 1 then w 1 else act j) ∉ toSet C := by
  have h1 : w 1 = false := by simp_all [toSet, C]
  simp [toSet, C, act, h1]

end Examples.IdleRoots

end Cascade.Causation.HalpernPearl
