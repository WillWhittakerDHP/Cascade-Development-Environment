import Cascade.Ask
import ce22.Closure
/-! Closures measured from the full entry's import scope (`Cascade.Ask`). -/
open CE22

#eval importReport
#eval report 1 [`Cascade.Answer.whichExec]
#eval report 1 [`Cascade.Answer.whichReferenceExec]
#eval report 1 [`Cascade.Answer.validateWhich]
#eval report 1 [`Cascade.askIn, `Cascade.Answer.Setting.which] false
#eval report 1 [`Cascade.ask] false
#eval report 0 [`Cascade.Answer.WhichCorrect]
#eval report 0 [`Cascade.Answer.whichStatus_agree]
#eval report 0 [`Cascade.Answer.whichReference_agree]
#eval report 0 [`Cascade.ask_sound_which] false
#eval report 0 [`Cascade.Answer.whichExec]
#eval report 0 [`Cascade.ask] false
#eval report 0 [`Inquiry.whichFamily_correct]
#eval report 1 [`Inquiry.whichFamily]
#eval report 1 [`Inquiry.whichStatus]
#eval report 0 [`Inquiry.whichStatus_sound]
