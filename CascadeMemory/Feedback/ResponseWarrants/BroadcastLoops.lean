import CascadeMemory.Feedback.ResponseWarrants.Loops

/-!
# Two-member broadcasts as Boolean loops

Read `x₁` as the presence of `a` and `x₂` as the presence of `b`.  At the empty stimulus the consistent steps of the
broadcast of `a / b` and `b / a` are the balances of the identity loop on `Bool`, and those of `¬a / b` and `b / a` are
the balances of the negation loop.  Eliminating one member (`loopEquivFun`) leaves the fixed points of `id` and of `!`,
which are the consistent steps of the single reactions `f / f` (`selfish_iff_fixedPoint`) and `¬f / f`
(`paradox_iff_fixedPoint`).
-/

set_option autoImplicit false

open Function
open scoped Classical

namespace Cascade.Feedback.ResponseWarrants.Loops

open Dynamics.Reactions Dynamics.Reactions.Compose

theorem Multiplicity.consistent_iff_id_loop (G : Set E2) :
    Consistent (par Multiplicity.P Q) ∅ G ↔ (decide (false ∈ G), decide (true ∈ G)) ∈
      interconnect (fun (_ : Unit) b => b) (fun _ x₁ x₂ => x₂ = id x₁) () := by
  by_cases ha : false ∈ G <;> by_cases hb : true ∈ G <;>
    simp [Consistent, par, Multiplicity.P, Q, interconnect, Set.ext_iff, ha, hb]

theorem consistent_iff_not_loop (G : Set E2) :
    Consistent (par Compose.P Q) ∅ G ↔ (decide (false ∈ G), decide (true ∈ G)) ∈
      interconnect (fun (_ : Unit) b => b) (fun _ x₁ x₂ => x₂ = !x₁) () := by
  by_cases ha : false ∈ G <;> by_cases hb : true ∈ G <;>
    simp [Consistent, par, Compose.P, Q, interconnect, Set.ext_iff, ha, hb]

theorem selfish_iff_fixedPoint (G : Set Unit) :
    Consistent Selfish.F ∅ G ↔ decide (() ∈ G) ∈ fixedPoints (id : Bool → Bool) := by
  by_cases h : () ∈ G <;> simp [Consistent, Selfish.F, h]

theorem paradox_iff_fixedPoint (G : Set Unit) :
    Consistent Paradox.F ∅ G ↔ decide (() ∈ G) ∈ fixedPoints Bool.not := by
  by_cases h : () ∈ G <;> simp [Consistent, Paradox.F, Set.ext_iff, IsFixedPt, h]

end Cascade.Feedback.ResponseWarrants.Loops
