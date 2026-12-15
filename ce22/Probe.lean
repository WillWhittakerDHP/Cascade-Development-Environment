import Combined.Public
/-! CE-22 scratch probe (compiled `#eval` evidence only; the kernel-checked forms are in
`ce22/Separation.lean`, `ce22/SeparationRun.lean`, `ce22/Admission.lean`). -/
open Cascade Prep Reduce Ops Combined Combined.Public

def f4 (i : Nat) (h : i < 4 := by decide) : Fin 4 := ⟨i, h⟩
def org4 : Org := ⟨4, ⟨fun _ => [], fun _ _ => 0,
  [(f4 0, f4 1), (f4 1, f4 3), (f4 0, f4 2), (f4 2, f4 3), (f4 1, f4 2)]⟩, fun x => [x.val]⟩
def dia : List GEdge := [ge 0 1, ge 1 3, ge 0 2, ge 2 3, ⟨1, 2, .attr 0 2 true⟩]
def Iw : Input := ⟨3, [[some 0], [some 3], [some 1, some 2]], org4, [], [], [], []⟩
def Sw : Catalogue := [(0, .link dia 2 .all)]
def rw : Request := ⟨.base .tt, .slot 0 [.d 0, .d 1]⟩

def isReady : Prep.Result → Bool | .ready _ => true | _ => false
def tag : TOut → String
  | .answered v p c => s!"answered {repr v} {repr p} {c}" | .blocked _ => "blocked"
  | .outOfClass r => s!"outOfClass {r}" | .notCertified s c a => s!"notCertified {s} {c} {a}"
def tagC : RunResult → String
  | .answered v p c => s!"answered {repr v} {repr p} {c}"
  | .outOfClass r => s!"outOfClass {r}" | .notCertified s c a => s!"notCertified {s} {c} {a}"

#eval Iw.checkWF
#eval isReady (prepare Sw Iw rw)
#eval repr (allNeeds Sw Iw rw)
#eval (shapeOf Sw rw).isSome
#eval tag (runT Sw Iw rw (2^61)).val.1
#eval tagC (runC Sw Iw rw (2^61)).val.1
#eval (fb Iw 2)
