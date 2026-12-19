import Mathlib.Logic.Relation

/-!
# A map that respects a relation is constant on its generated equivalence classes

One statement, used wherever an assignment that agrees across links is read on the connected
components of the links (identifier assignments in `Research/CoherentIdentification.lean`, compatible
answer assignments in `RECOVERIES/B052/CommonQuestion.lean`).  The adopted
`Form.Pres.eqvGen_invariant` is the same statement with both types in `Type`; this one allows any
universe for the points and any sort for the values (it is used with `Quot.lift` into a `Sort`).
When the adopted statement is generalised, this module is deleted in its favour.
-/

universe u v

/-- Respecting `E` propagates along chains: `f` is constant on `EqvGen E`-classes. -/
theorem eq_of_eqvGen {V : Type u} {I : Sort v} {E : V → V → Prop} {f : V → I}
    (h : ∀ a b, E a b → f a = f b) {a b : V} (hab : Relation.EqvGen E a b) : f a = f b := by
  induction hab with
  | rel x y h' => exact h x y h'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
