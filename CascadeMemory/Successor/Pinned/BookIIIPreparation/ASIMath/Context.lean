import Pinned.BookIIIPreparation.ASIMath.Interval

/-!
# ASIMath.Context — channels that are fixed over a segment

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.

`ConstOn f` is the interval law "the readout `f` does not change over the segment".  A *segment*
has a fixed organization and fixed installed data while declared channels vary; this law expresses
the fixed part.  It is an `ILaw` (it restricts, depends only on the interval and glues), so it
composes with formation and regularity laws by `ILaw.inf`.  Changes of the fixed part happen only at
events.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

universe u v w

section Const
variable {T : Type u} {V : Type v} {α : Type w} [LE T] [Std.IsLinearOrder T]

def ConstOn (f : V → α) : ILaw T V where
  Adm a b p := ∀ t, a ≤ t → t ≤ b → f (p t) = f (p a)
  ext := by
    intro a b p q h hp t h1 h2
    rw [← h t h1 h2, ← h a (tle_refl a) (tle_trans h1 h2)]
    exact hp t h1 h2
  glue := by
    intro a b c p hab hbc h₁ h₂ t h1 h2
    by_cases h : t ≤ b
    · exact h₁ t h1 h
    · exact (h₂ t (tle_of_not h) h2).trans (h₁ b hab (tle_refl b))
  mono := by
    intro a b a' b' p h1 h2 h3 hp t ht1 ht2
    exact (hp t (tle_trans h1 ht1) (tle_trans ht2 h3)).trans (hp a' h1 (tle_trans h2 h3)).symm

theorem constOn_unit (f : V → α) (a : T) (x : V) : (ConstOn f : ILaw T V).Adm a a (fun _ => x) :=
  fun _ _ _ => rfl

end Const

end ASIMath
