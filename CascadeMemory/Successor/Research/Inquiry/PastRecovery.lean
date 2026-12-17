import Cascade.Observation
import Mathlib

/-!
# Recovering a selected past question from an endpoint

Card a6jn7qae (B3-A07/A09/A10), section "Recovering a physical past is another problem".  The card's
analytical sentence: a selected past question `g` is recoverable from the endpoint `f^[k] x` exactly
when it is constant on the endpoint map's fibres within the compatible initial family `P`,
`Resolves P (f^[k]) g`.  That is Cascade 1.0.1's `Cascade.Observation.resolves_iff_factor`
instantiated at `obs = f^[k]` (it needs a nonempty answer type).

* `past_recoverable_iff`: the instantiation.
* `Erase.*`: `f (b, c) = (b, false)` loses `c` but preserves the past `b`, at every horizon `k ≥ 1`,
  on the whole family.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.PastRecovery

open Cascade.Observation

/-- **A past question is recoverable from the endpoint iff it is resolved by the iterate.** -/
theorem past_recoverable_iff {M A : Type} [Nonempty A] (P : Set M) (f : M → M) (k : ℕ) (g : M → A) :
    (∃ D : M → A, ∀ x ∈ P, g x = D (f^[k] x)) ↔ Resolves P (f^[k]) g :=
  resolves_iff_factor.symm

namespace Erase

/-- Dynamics that erase the second coordinate. -/
def f : Bool × Bool → Bool × Bool := fun p => (p.1, false)

theorem iterate_f (k : ℕ) (p : Bool × Bool) : f^[k + 1] p = (p.1, false) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- The past first coordinate is recoverable at every positive horizon. -/
theorem first_recoverable (k : ℕ) : Resolves Set.univ (f^[k + 1]) Prod.fst := by
  intro p _ p' _ h
  rw [iterate_f, iterate_f] at h
  have h1 := congrArg Prod.fst h
  exact h1

/-- The past second coordinate is not. -/
theorem second_lost (k : ℕ) : ¬ Resolves Set.univ (f^[k + 1]) Prod.snd := by
  intro h
  have := h (false, false) trivial (false, true) trivial (by rw [iterate_f, iterate_f])
  exact Bool.noConfusion this

/-- And the dynamics are not injective, so the full-state injectivity route does not apply. -/
theorem f_not_injective : ¬ Function.Injective f := by
  intro h
  have := h (show f (false, false) = f (false, true) from rfl)
  simp at this

end Erase

end RR18.PastRecovery
