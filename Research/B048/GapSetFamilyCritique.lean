import Research.B048.RunGrouping

/-!
# B048 critic-2 · Gap-set families: what a summary must keep, and edge hypotheses

Probes of qhj9hze3 (lab/b048-lead @ 269391a8, `Research/B048/RunGrouping.lean`), reusing its
definitions `gapSet`, `sameRun`, `possiblySame`, `necessarilySame`, `counts`.

1. Pairwise tables *and* the count image together still do not determine the family 𝒢:
   with four observations, 𝒢₁ = {{0},{1,2}} and 𝒢₂ = {{0},{1,2},{0,2}} agree on both pairwise
   tables and on possible counts ({2,3}), yet a joint question ("three runs, with observations 1
   and 2 in one run?") is possible under 𝒢₂ only. Each gap set is realized by a history.
2. Discrete slots: observations in adjacent slots can never be separated, so not every
   interval partition of the observation chain is realizable (the bijection of §1 is with
   *encodings*, not with *admissible histories*).
3. With no observations, `1 + |gapSet|` is 1 while no run is met: §1's count needs k ≥ 1.
-/

namespace B048.RunGroupingCritique

open B048.RunGrouping

def fam₁ : Finset (Finset ℕ) := {{0}, {1, 2}}
def fam₂ : Finset (Finset ℕ) := {{0}, {1, 2}, {0, 2}}

theorem fam_differ : fam₁ ≠ fam₂ := by decide

theorem fam_same_pairwise_tables :
    ∀ i ∈ Finset.range 4, ∀ j ∈ Finset.range 4,
      possiblySame fam₁ i j = possiblySame fam₂ i j ∧
      necessarilySame fam₁ i j = necessarilySame fam₂ i j := by
  decide

theorem fam_same_counts : counts fam₁ = {2, 3} ∧ counts fam₂ = {2, 3} := by decide

/-- A joint question: three runs met, with observations 1 and 2 (0-indexed) in one run. -/
def threeWith12 (𝒢 : Finset (Finset ℕ)) : Bool :=
  decide (∃ G ∈ 𝒢, 1 + G.card = 3 ∧ sameRun G 1 2 = true)

theorem joint_question_differs : threeWith12 fam₁ = false ∧ threeWith12 fam₂ = true := by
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

/-- Adjacent observation slots: no history interrupts the gap between them. -/
theorem adjacent_never_separated (h : History) : gapSet h [4, 5] = ∅ := by
  rw [gapSet, Finset.filter_eq_empty_iff]
  intro i hi
  have : i = 0 := by simpa using hi
  subst this
  simp [interrupted]

/-- With no observations the formula `1 + |G|` reports one run met. -/
theorem empty_obs_formula (h : History) : 1 + (gapSet h []).card = 1 := by
  simp [gapSet]

end B048.RunGroupingCritique
