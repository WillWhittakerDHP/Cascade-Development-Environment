import CascadeMemory.Histories.Records.Alignments

/-!
# A clause about the total, mean or extreme of a quantity over an episode

The record names the occurrences at which the episode begins and ends, and states a range for an aggregate of a quantity
between them (`aggregateOver`).  It reads those two names only, so it combines with other clauses as they do
(`sat_append_iff_agree`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

variable {H N O T : Type} [Preorder T]

/-- The aggregate `agg` of the quantity `q`, over the times from the occurrence called `n` to the one called `m`, lies
in `B`.  `date h o t` says that in `h` the occurrence `o` was at `t`; an assignment of a name to an undated occurrence
does not satisfy the clause.  On real times the total is `agg f s = ∫ t in s, f t`, the mean `⨍ t in s, f t` and the
greatest value `sSup (f '' s)`.  These are Lean's total functions: they have their usual meaning if `f` is integrable on
`s`, if moreover `s` has positive length, and if `f` is bounded above on `s`. -/
def aggregateOver (date : H → O → T → Prop) (q : H → T → ℝ) (agg : (T → ℝ) → Set T → ℝ) (n m : N) (B : Set ℝ) :
    Clause H N O :=
  fun h w => ∃ a b, date h (w n) a ∧ date h (w m) b ∧ a ≤ b ∧ agg (q h) (Set.Icc a b) ∈ B

theorem aggregateOver_readsOnly (date : H → O → T → Prop) (q : H → T → ℝ) (agg : (T → ℝ) → Set T → ℝ) (n m : N)
    (B : Set ℝ) : ReadsOnly (aggregateOver date q agg n m B) {n, m} := fun h w w' hw => by
  simp [aggregateOver, hw n (by simp), hw m (by simp)]

end Cascade.Histories.Records
