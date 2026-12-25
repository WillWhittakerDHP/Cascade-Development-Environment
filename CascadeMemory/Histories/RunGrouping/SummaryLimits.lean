import CascadeMemory.Histories.RunGrouping.GapSets

/-!
# What a summary of a family of gap sets must keep, and limits of the encoding

* The pairwise tables and the possible counts together do not determine the family.  With four observations,
  `{{0}, {1, 2}}` and `{{0}, {1, 2}, {0, 2}}` agree on both tables and on the possible counts `{2, 3}`, yet "three runs,
  with observations 1 and 2 in one run?" is possible under the second only (`joint_question_differs`).  Each of these
  gap sets is that of a history (`wit_realizes`).
* In slots, observations in adjacent slots are never separated (`adjacent_never_separated`), so not every partition of
  the observations into intervals comes from a history, though each has a gap set that encodes it (`exists_gapSet_iff`).
-/

namespace Cascade.Histories.RunGrouping.SummaryLimits

open RunGrouping

def fam₁ : Finset (Finset ℕ) := {{0}, {1, 2}}
def fam₂ : Finset (Finset ℕ) := {{0}, {1, 2}, {0, 2}}

theorem fam_same_pairwise_tables :
    ∀ i ∈ Finset.range 4, ∀ j ∈ Finset.range 4,
      possiblySame fam₁ i j = possiblySame fam₂ i j ∧
      necessarilySame fam₁ i j = necessarilySame fam₂ i j := by
  decide

theorem fam_same_counts : counts fam₁ = {2, 3} ∧ counts fam₂ = {2, 3} := by decide

/-- A joint question: three runs met, with observations 1 and 2 (0-indexed) in one run. -/
def threeWith12 (𝒢 : Finset (Finset ℕ)) : Bool :=
  decide (∃ G ∈ 𝒢, 1 + G.card = 3 ∧ sameRun G 1 2 = true)

theorem joint_question_differs : threeWith12 fam₁ = false ∧ threeWith12 fam₂ = «true» := by
  decide

/-- Four observations, two slots apart. -/
def obs4 : List ℕ := [2, 4, 6, 8]

/-- On at the observations; slot `2i+3` (between observation `i` and `i+1`) on iff `i ∉ G`. -/
def wit (G : Finset ℕ) : History := fun t =>
  decide (t = 2) || decide (t = 4) || decide (t = 6) || decide (t = 8) ||
    (decide (t = 3) && !decide (0 ∈ G)) ||
    (decide (t = 5) && !decide (1 ∈ G)) ||
    (decide (t = 7) && !decide (2 ∈ G))

theorem wit_realizes : ∀ G ∈ fam₂,
    obs4.all (wit G) = true ∧ gapSet (wit G) obs4 = G := by decide

theorem adjacent_never_separated (h : History) : gapSet h [4, 5] = ∅ := by
  rw [gapSet, Finset.filter_eq_empty_iff]
  intro i hi
  have : i = 0 := by simpa using hi
  subst this
  simp [interrupted]

end Cascade.Histories.RunGrouping.SummaryLimits
