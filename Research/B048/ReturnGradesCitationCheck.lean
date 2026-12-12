import Research.B048.ReturnGradesExamples

/-!
# B048 critic · names and statements of the grade separations cited by f2r6x642

The separations live in namespace `Research.B048.UnavoidableCuts.Examples`, not
`Research.B048.UnavoidableCuts` as the card's Lean citations say.  Each separation, restated
as the conjunction the card claims:
-/

set_option autoImplicit false

open Research.B048.OrderedCuts Research.B048.UnavoidableCuts
open Research.B048.UnavoidableCuts.Examples

/-- (ii) but not (iii), and not (iv). -/
example : CertainReturn A B u1 v1 sA1 sB1 ∧ ¬ CertainState A B u1 v1 sA1 sB1 ∧
    ¬ IdentifiedReturn A B u1 v1 sA1 sB1 :=
  ⟨ex1_certainReturn, ex1_not_certainState, ex1_not_identified⟩

/-- (iii) but not (iv). -/
example : CertainState A B u2 v2 sA2 sB2 ∧ ¬ IdentifiedReturn A B u2 v2 sA2 sB2 :=
  ⟨ex2_certainState, ex2_not_identified⟩

/-- (i) but not (ii). -/
example : PossibleReturn A B u3 v3 sA3 sB3 ∧ ¬ CertainReturn A B u3 v3 sA3 sB3 :=
  ⟨ex3_possibleReturn, ex3_not_certainReturn⟩

/-- In example 2 both components stutter: `B`'s first letter `b` also leaves its state at 0. -/
example : sA2 0 = sA2 1 ∧ sB2 0 = sB2 1 := by decide
