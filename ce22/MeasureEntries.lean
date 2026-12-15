import ce22.Bridge
import ce22.Closure
/-! Declaration closures of the CE-22 entries and of the release's checked entry (investigator-23). -/
open CE22

#eval report 1 [`CE22.Min.whichMin]
#eval report 0 [`CE22.Min.whichMin_correct]
#eval report 0 [`CE22.Min.WhichCorrectMin]
#eval report 1 [`CE22.whichDirect]
#eval report 0 [`CE22.whichDirect_correct]
#eval report 0 [`CE22.whichStatus_agree_wf]
#eval report 0 [`CE22.askIn_which_sound] false
#eval report 1 [`Cascade.CheckedInput.askWhich] false
#eval report 0 [`Cascade.CheckedInput.askWhich_eq] false
#eval report 1 [`Cascade.Answer.whichRoutes] false
#eval report 0 [`Cascade.Answer.Setting.which] false
#eval report 1 [`Inquiry.closureRun]
#eval report 0 [`Inquiry.closureRun_sound]
#eval report 0 [`Inquiry.closureRun_complete]
#eval report 0 [`Inquiry.possible_whichQ_iff]
