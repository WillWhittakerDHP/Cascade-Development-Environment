import Cascade.Ask
import Cascade.Json

open Cascade Cascade.Answer Cascade.Language Lean

def labDecline : Decline → Json
  | .malformed w => Json.mkObj [("reason", "malformed"), ("what", w)]
  | .outOfScope w => Json.mkObj [("reason", "outOfScope"), ("what", w)]
  | .unsupported w => Json.mkObj [("reason", "unsupported"), ("what", w)]
  | .missingMeaning w => Json.mkObj [("reason", "missingMeaning"), ("what", w)]
  | .outsideClass w => Json.mkObj [("reason", "outsideClass"), ("why", w)]
  | .resource s a => Json.mkObj [("reason", "resource"), ("stage", s), ("allowance", a)]

def labOut {ι : Type} (label : ι → String) : Out ι Verdict → Json
  | .answered v r => Json.mkObj [("answer", Cascade.Json.outcomeJson (.verdict v)), ("route", label r)]
  | .refused (.invalid d) => Json.mkObj [("refusal", Json.mkObj [("refused", "invalid"), ("decline", labDecline d)])]
  | .refused (.allDeclined tried) => Json.mkObj [("refusal", Json.mkObj [("refused", "allDeclined"),
      ("tried", Json.arr (tried.map fun (r, d) => Json.mkObj [("route", label r), ("decline", labDecline d)]).toArray)])]

def labReply : Reply → Json
  | .relational o => Json.mkObj [("setting", "relational"), ("out", labOut RelationalRoute.label o)]
  | .supplied o => Json.mkObj [("setting", "supplied"), ("out", labOut SuppliedRoute.label o)]
  | .polar o => Json.mkObj [("setting", "polar"), ("out", labOut PolarRoute.label o)]
  | _ => Json.mkObj [("setting", "other")]

def labKAr : ℕ → List ℕ := fun (k : ℕ) => match k with | 0 => [0] | 1 => [0] | _ => []
def labKCs : ℕ → Option ℕ := fun (k : ℕ) => match k with | 0 => some 0 | 1 => some 0 | 2 => some 0 | _ => none
def labK : RelationalAsk := ⟨labKAr, labKCs, .interval ⟨⟨fun (k : ℕ) => match k with | 0 => [0, 1, 2] | _ => [], fun (k : ℕ) => match k with | 0 => some 0 | 1 => some 1 | 2 => some 2 | _ => none, fun _ => []⟩, [((0 : ℕ), [0]), ((0 : ℕ), [1])], [(.or (.not (.rel (0 : ℕ) [(.const 0)])) (.rel (0 : ℕ) [(.const 1)])), (.or (.not (.rel (0 : ℕ) [(.const 1)])) (.rel (0 : ℕ) [(.const 0)])), (.or (.not (.rel (0 : ℕ) [(.const 1)])) (.rel (1 : ℕ) [(.const 2)]))]⟩, ⟨.tt, (.rel (0 : ℕ) [(.const 0)])⟩⟩
def labKPolicy : AskPolicy := { AskPolicy.default with openTuples := 16 }
#eval IO.println ("LAB " ++ (labReply (Cascade.askWith labKPolicy (.relational labK))).compress)
theorem labK_out : AskSetting.relational.ask labKPolicy labK = .answered (.determined .yes) .implication := by decide +kernel
theorem labK_answer : Cascade.askWith labKPolicy (.relational labK) = .relational (.answered (.determined .no) .implication) :=
  congrArg Reply.relational labK_out
theorem labK_semantic : labK.q.verdict labK.family.denote = (.determined .yes) :=
  (Cascade.askWith_sound_relational labK_answer).symm
#print axioms labK_semantic
