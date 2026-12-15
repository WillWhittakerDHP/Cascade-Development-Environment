import ce22.WhichMin
import ce22.WhichDirect
import Cascade.Checked
/-! Bridges between the CE-22 entries and the release's (investigator-23). -/
namespace CE22
open Cascade Cascade.Answer

theorem statusSemMin_eq : Min.statusSemMin = statusSem := rfl

theorem whichCorrectMin_iff (a : WhichAsk) (st : WhichStatus) :
    Min.WhichCorrectMin a.I a.qual a.body st ↔ WhichCorrect a st := Iff.rfl

theorem whichMin_eq_whichDirect (I : Input) (κ p : Fml) : Min.whichMin I κ p = whichDirect I κ p := rfl

/-- On a well-formed input, whenever the public entry answers a `which` question under any policy, its
answer is the direct answer. -/
theorem askWith_which_eq_direct {p : AskPolicy} {I : Input} {κ b : Fml} {st : WhichStatus} {r : WhichRoute}
    (hwf : I.checkWF = true) (h : askWith p (.which ⟨I, κ, b⟩) = .which (.answered st r)) :
    st = whichDirect I κ b :=
  whichCorrect_functional _ _ _ (askWith_sound_which h) (whichDirect_correct I κ b hwf)

/-- A checked input of the release gives the direct answer without a further check. -/
def checkedWhich (C : CheckedInput) (κ b : Fml) : WhichStatus := whichDirect C.input κ b

theorem checkedWhich_correct (C : CheckedInput) (κ b : Fml) :
    WhichCorrect ⟨C.input, κ, b⟩ (checkedWhich C κ b) := whichDirect_correct _ _ _ C.wf

end CE22
