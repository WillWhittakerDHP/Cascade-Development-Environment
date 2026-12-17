import Organization.Lift
import Mathlib.Data.Fintype.EquivFin

/-!
# Matching · two readings of "matched", and what Hall's condition decides

`R : A → B → Prop` says which targets are allowed for which sources; `U ⊆ A` and `V ⊆ B` are the selections.
An **assignment** gives every selected source its own allowed selected target (`Assignment`); the adopted
`Organization.Lift.Matching` asks in addition that every selected target is used.  On finite selections
Hall's condition is exactly the existence of an assignment, and the two readings differ exactly by
`|U| = |V|`.  One source with two allowed targets has an assignment and no matching.
-/

namespace Corpus.Matching
open Organization.Lift
open Classical

variable {A B : Type} (R : A → B → Prop) (U : Set A) (V : Set B)

/-- The relation restricted to the selections. -/
def restr (a : U) (b : V) : Prop := R a.1 b.1

/-- An **assignment** of `U` into `V` inside `R`: every selected source gets an allowed selected target,
and different sources get different targets.  Some selected targets may be left unused. -/
def Assignment : Prop := ∃ f : U → V, Function.Injective f ∧ ∀ a, R a.1 (f a).1

variable {R U V}

/-- A matching is in particular an assignment.  Nothing is assumed finite. -/
theorem assignment_of_matching (h : Matching R U V) : Assignment R U V :=
  let ⟨f, hf, hR⟩ := h; ⟨f, hf.1, hR⟩

/-- An assignment reaches a target from every selected source. -/
theorem cov_of_assignment (h : Assignment R U V) : Cov R U V :=
  let ⟨f, _, hR⟩ := h; fun a ha => ⟨(f ⟨a, ha⟩).1, (f ⟨a, ha⟩).2, hR ⟨a, ha⟩⟩

/-- A matching also reaches every selected target. -/
theorem covR_of_matching (h : Matching R U V) : CovR R U V := by
  obtain ⟨f, hf, hR⟩ := h
  intro b hb
  obtain ⟨a, ha⟩ := hf.2 ⟨b, hb⟩
  exact ⟨a.1, a.2, by simpa [ha] using hR a⟩

/-- An assignment of the whole carriers is an injective choice function, the object of the adopted
`Organization.Lift.matching_iff_hall`. -/
theorem assignment_univ_iff :
    Assignment R Set.univ Set.univ ↔ ∃ f : A → B, Function.Injective f ∧ ∀ a, R a (f a) := by
  constructor
  · rintro ⟨f, hf, hR⟩
    exact ⟨fun a => (f ⟨a, trivial⟩).1,
      fun a a' h => congrArg Subtype.val (hf (Subtype.ext h)), fun a => hR ⟨a, trivial⟩⟩
  · rintro ⟨f, hf, hR⟩
    exact ⟨fun a => ⟨f a.1, trivial⟩,
      fun a a' h => Subtype.ext (hf (congrArg Subtype.val h)), fun a => hR a.1⟩

variable (R U V)
variable [Fintype U] [Fintype V]

/-- recovers: A001.MatchingHall.injMatching_iff_hall @ ws:a001-incidence

**An assignment exists exactly when Hall's condition holds** on the selected sources: every finite
set of selected sources has at least as many allowed selected targets. -/
theorem assignment_iff_hall :
    Assignment R U V ↔ ∀ s : Finset U, s.card ≤ (nbhd (restr R U V) s).card :=
  matching_iff_hall (restr R U V)

/-- recovers: A001.MatchingHall.matching_iff_inj_card @ ws:a001-incidence

**On finite selections a matching is an assignment together with equal size.** -/
theorem matching_iff_assignment_card :
    Matching R U V ↔ Assignment R U V ∧ Fintype.card U = Fintype.card V := by
  constructor
  · rintro ⟨f, hf, hR⟩
    exact ⟨⟨f, hf.1, hR⟩, Fintype.card_of_bijective hf⟩
  · rintro ⟨⟨f, hf, hR⟩, hc⟩
    exact ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩, hR⟩

/-- recovers: A001.MatchingHall.matching_iff_hall_card @ ws:a001-incidence

**On finite selections a matching exists exactly when Hall's condition holds and the selections have
equal size.** -/
theorem matching_iff_hall_card :
    Matching R U V ↔
      (∀ s : Finset U, s.card ≤ (nbhd (restr R U V) s).card) ∧ Fintype.card U = Fintype.card V := by
  rw [matching_iff_assignment_card, assignment_iff_hall]

/-- recovers: A001.MatchingHall.inj_not_matching @ ws:a001-incidence

**One source, two allowed targets**: an assignment and no matching. -/
theorem assignment_not_matching :
    Assignment (fun (_ : Unit) (_ : Bool) => True) Set.univ Set.univ ∧
      ¬ Matching (fun (_ : Unit) (_ : Bool) => True) Set.univ Set.univ := by
  constructor
  · exact ⟨fun _ => ⟨true, trivial⟩, fun a b _ => Subsingleton.elim a b, fun _ => trivial⟩
  · rw [matching_iff_assignment_card]
    rintro ⟨-, h⟩
    rw [Fintype.card_congr (Equiv.Set.univ Unit), Fintype.card_congr (Equiv.Set.univ Bool)] at h
    simp at h

/-- **Finiteness is needed for "assignment and equal size".**  On the naturals, with `n` allowed only the
target `n + 1`, the selections are the same set, an assignment exists, and no matching does: the target
`0` is never used. -/
theorem assignment_equal_size_not_matching :
    Assignment (fun n m : ℕ => m = n + 1) Set.univ Set.univ ∧
      Nonempty ((Set.univ : Set ℕ) ≃ (Set.univ : Set ℕ)) ∧
      ¬ Matching (fun n m : ℕ => m = n + 1) Set.univ Set.univ := by
  refine ⟨⟨fun n => ⟨n.1 + 1, trivial⟩, fun a b h => ?_, fun _ => rfl⟩, ⟨Equiv.refl _⟩, ?_⟩
  · exact Subtype.ext (Nat.succ_injective (congrArg Subtype.val h))
  · rintro ⟨f, hf, hR⟩
    obtain ⟨a, ha⟩ := hf.2 ⟨0, trivial⟩
    have := hR a
    rw [ha] at this
    exact Nat.succ_ne_zero _ this.symm

end Corpus.Matching
