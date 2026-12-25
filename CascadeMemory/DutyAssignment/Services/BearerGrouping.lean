import CascadeMemory.DutyAssignment.Services.Division

/-!
# Location when duties are grouped by bearer

A map `g` sends each duty to its bearer, who owes the conjunction of the duties sent to it.  Evidence is located to
a set of bearers iff it is located to the duties they bear, so a single bearer `b` is pinned iff `g ⁻¹' {b}` is a
locating set of duties.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

theorem locatedTo_bearers_iff {ι J B : Type} {X : ι → Type} (E : Set (∀ i, X i)) (D : J → Set (∀ i, X i))
    (g : J → B) (K : Set B) :
    LocatedTo E (fun b => ⋂ j ∈ g ⁻¹' {b}, D j) K ↔ LocatedTo E D (g ⁻¹' K) :=
  forall₂_congr fun v _ => by simp

end Cascade.DutyAssignment.Services.Division
