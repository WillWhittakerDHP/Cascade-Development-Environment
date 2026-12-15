import ce22.Separation

/-! # CE-22 — `runC` has no admission stage: it answers a request `Prep.prepare` blocks

Same request, an organization **without** the supplied edges (`edgeNotInOrg` needs) and an
ungated diamond.  `runT` (through `admT`) returns `blocked`; `runC` answers.  `runC`'s answer is
still the semantic answer (`Ops.runC_answered`); what differs is the outcome contract: the public
route refuses requests whose supply is defective, the `Ops` route does not inspect it. -/

namespace CE22.Adm
open Cascade Prep Reduce Ops Combined Combined.Public CE22.Sep

def orgNoE : Org := ⟨4, ⟨fun _ => [], fun _ _ => 0, []⟩, fun x => [x.val]⟩
def Iu : Input := ⟨2, [[some 0], [some 3]], orgNoE, [], [], [], []⟩
def Su : Catalogue := [(0, .link [ge 0 1, ge 1 3, ge 0 2, ge 2 3] 2 .all)]

def isBlocked : TOut → Bool | .blocked _ => true | _ => false
def isAnsC : RunResult → Bool | .answered _ _ _ => true | _ => false

theorem wf : Iu.checkWF = true := by decide
theorem not_admitted : isReady (prepare Su Iu rw) = false := by decide
theorem runT_blocked : isBlocked (runT Su Iu rw (2 ^ 61)).val.1 = true := by decide +kernel
theorem runC_answers : isAnsC (runC Su Iu rw (2 ^ 61)).val.1 = true := by decide +kernel

end CE22.Adm
