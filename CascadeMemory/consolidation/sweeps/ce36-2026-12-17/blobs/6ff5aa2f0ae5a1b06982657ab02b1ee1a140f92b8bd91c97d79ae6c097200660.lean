import Cascade.Checked
open Lean

def names : List Name := [
  `Cascade.Answer.WhichAsk, `Cascade.Answer.WhichStatus, `Cascade.Answer.statusSem, `Cascade.Answer.WhichCorrect,
  `Cascade.Answer.whichCorrect_functional, `Cascade.Answer.whichCorrect_rejects_inapplicable,
  `Cascade.Answer.status_verdict_eq, `Cascade.Answer.firstStop, `Cascade.Answer.statusExec,
  `Cascade.Answer.statusExec_correct, `Cascade.Answer.statusExec_declines, `Cascade.Answer.closureStatus,
  `Cascade.Answer.statusList, `Cascade.Answer.closureStatus_verdict, `Cascade.Answer.whichExec,
  `Cascade.Answer.whichStatus_agree, `Cascade.Answer.whichStatus_declines_resource,
  `Cascade.Answer.whichStatusRoute, `Cascade.Answer.whichReferenceExec, `Cascade.Answer.whichReference_agree,
  `Cascade.Answer.whichReferenceRoute, `Cascade.Answer.validateWhich, `Cascade.Answer.whichRoutes,
  `Cascade.Answer.Setting.which, `Cascade.Answer.which_functional, `Cascade.Answer.Setting.Account.which,
  `Cascade.askIn, `Cascade.askIn_sound, `Cascade.Answer.Setting.askWith, `Cascade.Answer.Setting.askWith_sound,
  `Cascade.Answer.dispatch, `Cascade.Answer.dispatch_sound, `Cascade.Answer.Route,
  `Cascade.ask, `Cascade.askWith, `Cascade.ask_which, `Cascade.askWith_sound_which, `Cascade.ask_sound_which,
  `Cascade.which_answers_agree, `Cascade.AskSetting.which,
  `Cascade.CheckedInput.askWhich, `Cascade.CheckedInput.askWhich_eq,
  `Inquiry.WhichHolds, `Inquiry.withWhich, `Inquiry.whichQ, `Inquiry.whichOK, `Inquiry.checkWF_withWhich,
  `Inquiry.admissible_withWhich_iff, `Inquiry.possible_whichQ_iff, `Inquiry.whichStatus, `Inquiry.whichStatus_sound,
  `Inquiry.whichStatus_complete, `Inquiry.closureRun, `Inquiry.closureRun_sound, `Inquiry.closureRun_complete,
  `Cascade.checkWF_acyclic, `Cascade.Input.checkWF, `Cascade.semanticAnswer, `Cascade.Admissible]

#eval show CoreM Unit from do
  let env ← getEnv
  for n in names do
    let m := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
    let r ← findDeclarationRanges? n
    let kind := match env.find? n with
      | some (.thmInfo _) => "theorem" | some (.defnInfo _) => "def" | some (.inductInfo _) => "inductive"
      | some (.opaqueInfo _) => "opaque" | some _ => "other" | none => "MISSING"
    let lines := match r with | some rr => s!"{rr.range.pos.line}-{rr.range.endPos.line}" | none => "?"
    IO.println s!"| {n} | {kind} | {m.getD `none} | {lines} |"
