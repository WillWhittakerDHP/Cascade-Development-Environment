import Mathlib.Logic.Relation

/-!
# A map that respects a relation is constant on its generated equivalence classes

`eq_of_eqvGen`: if `E a b` implies `f a = f b`, then `f` is constant on the classes of `EqvGen E`.  The points may lie
in any universe and the values in any sort.
-/

universe u v

theorem Cascade.Language.Identifications.eq_of_eqvGen {V : Type u} {I : Sort v} {E : V → V → Prop} {f : V → I}
    (h : ∀ a b, E a b → f a = f b) {a b : V} (hab : Relation.EqvGen E a b) : f a = f b := by
  induction hab with
  | rel x y h' => exact h x y h'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
