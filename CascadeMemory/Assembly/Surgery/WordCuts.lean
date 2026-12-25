import Cascade.Assembly
import CascadeMemory.Histories.JointReturns.CommonHistory

/-!
# Amalgamation at every cut into two alphabets

All words over `L`, read as their projections to two alphabets, amalgamate over the projection to the shared letters,
whatever the two alphabets (`amalg_wordCut`).  Three records that agree in pairs need not have a common word:
`Histories.JointReturns.CommonHistory.Examples.ThreeRecords.agree_no_common`.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery.WordCuts

open Cascade.Assembly Histories.JointReturns

variable {L : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-- Words read on two alphabets, with the word of shared letters as interface value. -/
def wordCut : PreSurgery (Set.univ : Set (List L)) (List L) (List L) (List L) :=
  ⟨proj A, proj B, proj B, proj A, fun w _ => proj_proj A B w⟩

theorem amalg_wordCut : Amalg (wordCut A B) := fun w _ w' _ h => by
  obtain ⟨w'', h₁, h₂⟩ := (exists_merge_iff A B (proj A w) (proj B w')
    (fun _ ha => by simpa using (List.mem_filter.1 ha).2) fun _ hb => by simpa using (List.mem_filter.1 hb).2).2 h
  exact ⟨w'', trivial, h₁, h₂⟩

end Cascade.Assembly.Surgery.WordCuts
