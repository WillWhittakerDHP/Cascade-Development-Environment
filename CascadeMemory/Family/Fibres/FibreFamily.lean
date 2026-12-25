import Mathlib.Data.Set.Image

/-!
# The fibres of a map, as a family of sets

`fibres f` is the family `{f ⁻¹' {m}}` over every value `m` of the codomain, the empty fibres over
values not taken included (so it is not Mathlib's `Function.Fiber`, which ranges over the points of the
domain).
-/

/-- The fibres of `f`, as a family of sets. -/
def Cascade.Family.Fibres.fibres {N : Type*} {M : Type*} (f : N → M) : Set (Set N) := {S | ∃ m, S = f ⁻¹' {m}}
