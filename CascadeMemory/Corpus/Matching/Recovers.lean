import CascadeMemory.Corpus.Matching.Selected
import CascadeMemory.Inherited.A001.MatchingHall

/-!
# Matching · the inherited statements, recovered

`Inherited/A001/MatchingHall.lean` is the research proof of commission A001, copied unchanged from the
workspace `a001-incidence`, where it was the only copy.  Each of its results is a theorem of the corpus
(`Selected.lean`, whose docstring line `recovers: <declaration> @ <pin>` names the inherited result; the memory
tool reads those lines).  `SameStatement` checks here, in this build, that the corpus theorem and the inherited
one are the same type.  The inherited file calls an assignment `InjMatching`; the two definitions unfold to the
same proposition, which is what lets the check pass.
-/

namespace Corpus.Matching.Recovers

/-- Holds when its two arguments have the same type; elaboration fails otherwise. -/
def SameStatement {α : Sort _} (_ _ : α) : Prop := True

example : SameStatement (@assignment_iff_hall) (@A001.MatchingHall.injMatching_iff_hall) := trivial
example : SameStatement (@matching_iff_assignment_card) (@A001.MatchingHall.matching_iff_inj_card) := trivial
example : SameStatement (@matching_iff_hall_card) (@A001.MatchingHall.matching_iff_hall_card) := trivial
example : SameStatement (@assignment_not_matching) (@A001.MatchingHall.inj_not_matching) := trivial

end Corpus.Matching.Recovers
