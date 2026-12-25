import Mathlib.Data.Set.Defs

/-!
# Location of evidence to components

`D j` is the duty of component `j`, given as the set of histories that meet it.  Evidence `E`, a set of histories, is
*located to* a set `K` of components when every history in `E` breaches the duty of some component in `K`
(`LocatedTo`).  Evidence with a history that breaches no duty is located to no set (`not_locatedTo_of_compliant`).
-/

namespace Cascade.DutyAssignment.Services.Division

variable {H J : Type*}

/-- Located to `K`: every case of the evidence `E` breaches some duty of a component in `K`.  Empty evidence is located
to every `K`, the empty set included.  A requirement `P i` on component `i` alone is the duty `{v | v i ∈ P i}`. -/
def LocatedTo (E : Set H) (D : J → Set H) (K : Set J) : Prop := ∀ v ∈ E, ∃ j ∈ K, v ∉ D j

theorem not_locatedTo_of_compliant {E : Set H} {D : J → Set H} {v : H} (hv : v ∈ E) (h : ∀ j, v ∈ D j) (K : Set J) :
    ¬ LocatedTo E D K :=
  fun hK => let ⟨j, _, hj⟩ := hK v hv; hj (h j)

end Cascade.DutyAssignment.Services.Division
