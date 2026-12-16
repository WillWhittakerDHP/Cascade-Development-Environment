import CascadeMemory.Corpus.Matching.Selected
import CascadeMemory.Inherited.A001.MatchingHall

/-!
# Matching · the inherited statements, recovered

`Inherited/A001/MatchingHall.lean` is the research proof of commission A001, copied unchanged from the
workspace `a001-incidence`, where it was the only copy.  Each theorem below has the statement of one of its
results and is proved from the corpus; `SameStatement` checks, in this build, that the two statements are the
same type.  The inherited file calls an assignment `InjMatching`; the two definitions unfold to the same
proposition, which is what lets the check pass.
-/

namespace Corpus.Matching.Recovers
open Organization.Lift
open Classical

/-- Holds when its two arguments have the same type; elaboration fails otherwise. -/
def SameStatement {α : Sort _} (_ _ : α) : Prop := True

variable {A B : Type} (R : A → B → Prop) (U : Set A) (V : Set B) [Fintype U] [Fintype V]

/-- recovers: A001.MatchingHall.injMatching_iff_hall @ ws:a001-incidence -/
theorem a001_injMatching_iff_hall :
    Assignment R U V ↔ ∀ s : Finset U, s.card ≤ (nbhd (restr R U V) s).card :=
  assignment_iff_hall R U V

example : SameStatement (@a001_injMatching_iff_hall) (@A001.MatchingHall.injMatching_iff_hall) := trivial

/-- recovers: A001.MatchingHall.matching_iff_inj_card @ ws:a001-incidence -/
theorem a001_matching_iff_inj_card :
    Matching R U V ↔ Assignment R U V ∧ Fintype.card U = Fintype.card V :=
  matching_iff_assignment_card R U V

example : SameStatement (@a001_matching_iff_inj_card) (@A001.MatchingHall.matching_iff_inj_card) := trivial

/-- recovers: A001.MatchingHall.matching_iff_hall_card @ ws:a001-incidence -/
theorem a001_matching_iff_hall_card :
    Matching R U V ↔
      (∀ s : Finset U, s.card ≤ (nbhd (restr R U V) s).card) ∧ Fintype.card U = Fintype.card V :=
  matching_iff_hall_card R U V

example : SameStatement (@a001_matching_iff_hall_card) (@A001.MatchingHall.matching_iff_hall_card) := trivial

/-- recovers: A001.MatchingHall.inj_not_matching @ ws:a001-incidence -/
theorem a001_inj_not_matching :
    Assignment (fun (_ : Unit) (_ : Bool) => True) Set.univ Set.univ ∧
      ¬ Matching (fun (_ : Unit) (_ : Bool) => True) Set.univ Set.univ :=
  assignment_not_matching

example : SameStatement (@a001_inj_not_matching) (@A001.MatchingHall.inj_not_matching) := trivial

end Corpus.Matching.Recovers
