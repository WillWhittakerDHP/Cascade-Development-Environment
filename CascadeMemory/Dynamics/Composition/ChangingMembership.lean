import Mathlib.Data.Option.Basic
import Mathlib.Logic.Function.DependsOn
import Mathlib.Logic.Relation

/-!
# Successive moves of members that can leave and enter

A state gives each member `i` a value, or `none` if it is absent.  A move is a relation `R i` for each `i` between its
value before and its value after, so it says which values may be kept or changed, which may leave and which may enter.

* Two successive moves are one move, the composite of the relations member by member (`exists_middle_iff`).
* If the set `H` of members present between the moves is given, a member of `H` passes through some value, and any other
  must be allowed to leave and then to enter (`exists_middle_present_iff`).  What such a member had before leaves no
  trace: any other value that may leave serves as well (`middle_present_congr`).
* Suppose that both moves let every value leave.  The composite through a state where the member is present need not: it
  does exactly when the first move also lets every value stay, as it is or changed (`free_through_iff`).  So moves that
  only say how values are kept or changed and which may enter are not closed under composition
  (`Examples.departure_blocked`).

If conditions `C s` read the members in `A s` only and hold at one state, they all hold at another exactly when those
do that read a member whose value differs (`forall_iff_of_changed`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Composition.ChangingMembership

variable {ι : Type*} {α : ι → Type*}

/-- Each member moves by its own relation. -/
def Move (R : ∀ i, Option (α i) → Option (α i) → Prop) (a a' : ∀ i, Option (α i)) : Prop := ∀ i, R i (a i) (a' i)

variable {R S : ∀ i, Option (α i) → Option (α i) → Prop} {a a₁ a₂ a'' : ∀ i, Option (α i)} {H : Set ι}

theorem exists_middle_iff : Relation.Comp (Move R) (Move S) a a'' ↔ Move (fun i => Relation.Comp (R i) (S i)) a a'' :=
  ⟨fun ⟨a', h₁, h₂⟩ i => ⟨a' i, h₁ i, h₂ i⟩, fun h =>
    let ⟨a', h'⟩ := Classical.axiom_of_choice h
    ⟨a', fun i => (h' i).1, fun i => (h' i).2⟩⟩

theorem exists_middle_present_iff :
    (∃ a', (∀ i, a' i ≠ none ↔ i ∈ H) ∧ Move R a a' ∧ Move S a' a'') ↔
      (∀ i ∈ H, ∃ y, R i (a i) (some y) ∧ S i (some y) (a'' i)) ∧ ∀ i ∉ H, R i (a i) none ∧ S i none (a'' i) := by
  constructor
  · rintro ⟨a', hH, h₁, h₂⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((hH i).2 hi)
      exact ⟨y, hy ▸ h₁ i, hy ▸ h₂ i⟩
    · have hy : a' i = none := not_not.1 (mt (hH i).1 hi)
      exact ⟨hy ▸ h₁ i, hy ▸ h₂ i⟩
  · rintro ⟨h₁, h₂⟩
    have key (i : ι) : ∃ y : Option (α i), (y ≠ none ↔ i ∈ H) ∧ R i (a i) y ∧ S i y (a'' i) := by
      by_cases hi : i ∈ H
      · obtain ⟨y, h⟩ := h₁ i hi
        exact ⟨some y, by simpa using hi, h⟩
      · exact ⟨none, by simpa using hi, h₂ i hi⟩
    choose a' h using key
    exact ⟨a', fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩

theorem middle_present_congr (hH : ∀ i ∈ H, a₁ i = a₂ i) (hl : ∀ i ∉ H, R i (a₁ i) none ↔ R i (a₂ i) none) :
    (∃ a', (∀ i, a' i ≠ none ↔ i ∈ H) ∧ Move R a₁ a' ∧ Move S a' a'') ↔
      ∃ a', (∀ i, a' i ≠ none ↔ i ∈ H) ∧ Move R a₂ a' ∧ Move S a' a'' := by
  rw [exists_middle_present_iff, exists_middle_present_iff]
  exact and_congr (forall₂_congr fun i hi => by rw [hH i hi]) (forall₂_congr fun i hi => by rw [hl i hi])

theorem free_through_iff {β : Type*} {r s : Option β → Option β → Prop} (hs : ∀ y, s (some y) none) :
    (∀ x, ∃ y, r (some x) (some y) ∧ s (some y) none) ↔ ∀ x, ∃ y, r (some x) (some y) :=
  forall_congr' fun _ => exists_congr fun _ => and_iff_left (hs _)

theorem Examples.departure_blocked :
    ∃ r s : Option Unit → Option Unit → Prop, (∀ x, r (some x) none) ∧ (∀ x, s (some x) none) ∧
      ¬ ∃ y, r (some ()) (some y) ∧ s (some y) none :=
  ⟨fun _ y => y = none, fun _ _ => True, fun _ => rfl, fun _ => trivial, fun ⟨_, h, _⟩ => Option.some_ne_none _ h⟩

theorem forall_iff_of_changed {β : ι → Type*} {σ : Type*} {A : σ → Set ι} {C : σ → (∀ i, β i) → Prop}
    (hC : ∀ s, DependsOn (C s) (A s)) {b b' : ∀ i, β i} (hb : ∀ s, C s b) :
    (∀ s, C s b') ↔ ∀ s, (∃ i ∈ A s, b i ≠ b' i) → C s b' := by
  refine ⟨fun h s _ => h s, fun h s => ?_⟩
  by_cases hs : ∃ i ∈ A s, b i ≠ b' i
  · exact h s hs
  · push Not at hs
    exact hC s hs ▸ hb s

end Cascade.Dynamics.Composition.ChangingMembership
