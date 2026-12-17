import Mathlib.Data.Set.Defs

/-!
# Coordinatewise location

Evidence `E` about a family of components is *located to* a set `K` of components when every case of
`E` breaks the requirement of some component in `K`.  First stated by B008's critic
(`Research/CriticWarranted.lean`, exp:59337f38…); `Research/DutyDivision.lean` (B055) generalises it to
duties given as sets of histories (`LocatedTo`, with `locatedTo_coord` identifying this notion as the
case of coordinatewise duties).  The definition is here so that neither file imports the other.
Nothing here is adopted.
-/

namespace B055.DutyDivision

variable {ι : Type} {X : ι → Type}

/-- Coordinatewise location: every case of `E` breaks the requirement `P i` of some component
`i ∈ K`. -/
def CoordLocatedTo (E : Set (∀ i, X i)) (P : ∀ i, Set (X i)) (K : Set ι) : Prop :=
  ∀ v ∈ E, ∃ i ∈ K, v i ∉ P i

end B055.DutyDivision
