/- A fresh downstream Book III file: imports the candidate's book entry points and proves one fact over them. -/
import BookII
import Cascade.AskScoped
open Organization.CellGen
/-- downstream use: an `unclassifiedAlong` gap is never reported under a `listed` marker -/
theorem B3Smoke.listed_no_gap (S : Spec) {I : Cascade.Input} {q : Cascade.Question} (h : S.cellScope I q = .listed) :
    ∀ p ∈ S.readPersps I q, ∀ b ∈ I.toA.candBearers, S.inPersp p b = true :=
  S.cellScope_listed_covered h
#print axioms B3Smoke.listed_no_gap
