import CascadeMemory.Abstraction.Bridges.UnmediatedSteps
import CascadeMemory.Reference.Kinds.DegreesOfFreedom

/-!
# What members and joint images leave open

One attribution can be derivable from another on every member of a class of families, with no derivation for the
whole class (`members_resolve_schematicallyFree`).

The joint image of two views does not show whether what they view is directly related.  Let the cases be the
assignments of values to three elements that every step of a relation preserves (`preserved`).  A direct step from
`0` to `1`, and steps from `0` to `2` and from `2` to `1` with none from `0` to `1`, give the values at `0` and `1`
the same joint image, equality (`jointImage_direct_eq_mediated`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.DegreesOfFreedom

open Cascade.Family Cascade.Observation
open Cascade.Abstraction.Bridges (AdjUnmediated Mediated)
open JointIdentification.Trials (jointImage)

theorem members_resolve_schematicallyFree : ∃ 𝒞 : Set (Set (Bool × Bool)),
    (∀ Γ ∈ 𝒞, Resolves Γ Prod.snd Prod.fst) ∧ SchematicallyFree 𝒞 Prod.fst Prod.snd := by
  refine ⟨{{(false, false)}, {(true, false)}}, ?_, (schematicallyFree_iff_freeOf_sUnion _ _ _).2
    ⟨(false, false), by simp, (true, false), by simp, rfl, by decide⟩⟩
  rintro _ (rfl | rfl) _ rfl _ rfl _ <;> rfl

/-- The assignments of values to elements that every step of `R` preserves. -/
def preserved {V : Type} (R : V → V → Prop) (A : Type) : Set (V → A) := {m | ∀ x y, R x y → m x = m y}

theorem jointImage_direct_eq_mediated : ∃ R R' : Fin 3 → Fin 3 → Prop,
    AdjUnmediated R 0 1 ∧ ¬ R' 0 1 ∧ Mediated R' 0 1 ∧ ∀ A : Type,
      jointImage (preserved R A) (· 0) (· 1) = {p | p.1 = p.2} ∧
        jointImage (preserved R' A) (· 0) (· 1) = {p | p.1 = p.2} := by
  refine ⟨fun x y => x = 0 ∧ y = 1, fun x y => x = 0 ∧ y = 2 ∨ x = 2 ∧ y = 1, ⟨by decide, ⟨rfl, rfl⟩, ?_⟩,
    by decide, ⟨2, by decide, by decide, .inr ⟨0, .refl, .inl ⟨rfl, rfl⟩⟩, .inr ⟨2, .refl, .inr ⟨rfl, rfl⟩⟩⟩,
    fun A => ⟨?_, ?_⟩⟩
  · rintro ⟨m, h0, h1, h | ⟨c, -, -, h⟩, -⟩
    exacts [h0 h.symm, h1 h]
  all_goals
    ext ⟨a, b⟩
    constructor
    · rintro ⟨m, hm, e⟩
      cases e
      first
        | exact hm 0 1 ⟨rfl, rfl⟩
        | exact (hm 0 2 (.inl ⟨rfl, rfl⟩)).trans (hm 2 1 (.inr ⟨rfl, rfl⟩))
    · rintro (rfl : a = b)
      exact ⟨fun _ => a, fun _ _ _ => rfl, rfl⟩

end Cascade.Reference.Kinds.DegreesOfFreedom
