import CascadeMemory.Histories.Records.Alignments
import CascadeMemory.Histories.RunGrouping.Runs

/-!
# A clause that reports one episode with its extent

The name in the record stands for a whole episode, a maximal interval of times at which a condition holds, not for an
occurrence at an instant.  The clause reads that name only, so it combines with other clauses as they do
(`sat_append_iff_agree`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

variable {H N O T : Type} [LinearOrder T]

/-- What the record calls `n` is one episode of the condition that holds in `h` at the times `on h`, and its extent lies
in `B`, for example the intervals of a given length or those that contain a given date.  `extent h o r` says that in `h`
the item `o` lasts over exactly the times in `r`; an item without extent does not satisfy the clause.  With
`RunGrouping.runs` an episode under way when the window opens counts, and a single instant at which the condition fails
separates two episodes. -/
def episodeWithin (extent : H → O → Set T → Prop) (on : H → Set T) (n : N) (B : Set (Set T)) : Clause H N O :=
  fun h w => ∃ r, extent h (w n) r ∧ r ∈ RunGrouping.runs (on h) ∧ r ∈ B

theorem episodeWithin_readsOnly (extent : H → O → Set T → Prop) (on : H → Set T) (n : N) (B : Set (Set T)) :
    ReadsOnly (episodeWithin extent on n B) {n} := fun h w w' hw => by
  simp [episodeWithin, hw n rfl]

end Cascade.Histories.Records
