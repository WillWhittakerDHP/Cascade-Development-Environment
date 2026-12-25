import Mathlib.Data.Finset.Basic

/-!
# Local tests that commute with every split

The evidence profile of a fine site is a finite set of feature indices, and the profile of a coarse site is the union
over its nonempty fibre.  The existential local tests that commute with every such split are the constantly true test
and the tests asking for some feature of a fixed set (`split_iff_singletons`); universal tests are dual
(`universal_iff_singletons`).
-/

namespace Cascade.Organization.Redescription.PointSplit.CommutingTests

variable {I : Type*} [DecidableEq I]

/-- `T` holds of the union of a nonempty finite family of profiles iff it holds of one of them.  `seed` makes the family
nonempty. -/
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

theorem universal_iff_singletons (T : Finset I → Prop) :
    (∀ (seed : Finset I) (others : List (Finset I)),
      T (others.foldr (· ∪ ·) seed) ↔ T seed ∧ ∀ a ∈ others, T a) ↔
      ∀ u, (¬ T u) ↔ (¬ T ∅) ∨ ∃ i ∈ u, ¬ T {i} := by
  rw [← split_iff_singletons]
  exact forall₂_congr fun s o => by rw [← not_iff_not (b := _ ∧ _), not_and_or]; simp only [not_forall, exists_prop]

end Cascade.Organization.Redescription.PointSplit.CommutingTests
