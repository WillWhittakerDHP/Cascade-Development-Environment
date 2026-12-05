import Mathlib.Data.Finset.Basic

/-! RR-05. A fixed homogeneous classification and shared old-name placement may
be treated as parameters. On a nonempty fibre an evidence profile is a finite
set of feature indices, and the coarse profile is the union of its fine profiles.
Characterize all existential local tests that commute with every such split. -/

namespace OrgLawsRecovery.Fibres

variable {I : Type*} [DecidableEq I]

/-- The seed makes the list of fine profiles nonempty, even when the seed is empty. -/
def Commuting (T : Finset I → Prop) : Prop :=
  ∀ (seed : Finset I) (others : List (Finset I)),
    T (others.foldr (· ∪ ·) seed) ↔ T seed ∨ ∃ a ∈ others, T a

theorem split_iff_binary (T : Finset I → Prop) :
    Commuting T ↔ ∀ u v, T (u ∪ v) ↔ T u ∨ T v := by
  constructor
  · intro h u v
    simpa [or_comm] using h v [u]
  · intro h seed others
    induction others with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldr_cons, h, ih, List.mem_cons, exists_eq_or_imp]
      tauto

/-- At a fixed homogeneous classification the test is constant true, or asks whether
at least one feature in its accepted singleton inventory is present. No syntax assumed. -/
theorem split_iff_singletons (T : Finset I → Prop) :
    Commuting T ↔ ∀ u, T u ↔ T ∅ ∨ ∃ i ∈ u, T {i} := by
  rw [split_iff_binary]
  constructor
  · intro h u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u _ ih =>
      have ins : insert i u = {i} ∪ u := by ext j; simp
      rw [ins]
      simp only [h, ih, Finset.mem_union, Finset.mem_singleton, exists_eq_or_imp]
      tauto
  · intro h u v
    rw [h (u ∪ v), h u, h v]
    simp only [Finset.mem_union]
    grind

/-- Universal transport is the dual: across a nonempty fibre a universal succeeds exactly
when no fine profile is a local counterexample. Local counterexamples have the previous form. -/
theorem universal_iff_singletons (T : Finset I → Prop) :
    (∀ (seed : Finset I) (others : List (Finset I)),
      T (others.foldr (· ∪ ·) seed) ↔ T seed ∧ ∀ a ∈ others, T a) ↔
      ∀ u, (¬ T u) ↔ (¬ T ∅) ∨ ∃ i ∈ u, ¬ T {i} := by
  rw [← split_iff_singletons]
  unfold Commuting
  constructor
  · intro h seed others
    change (¬ T _) ↔ (¬ T _) ∨ _
    rw [h]
    classical
    simp [not_and_or]
    tauto
  · intro h seed others
    specialize h seed others
    classical
    have hn := not_congr h
    simpa only [not_or, not_not, not_exists, not_and, Classical.not_not] using hn

end OrgLawsRecovery.Fibres
