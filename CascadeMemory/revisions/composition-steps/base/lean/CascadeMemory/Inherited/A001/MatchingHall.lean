import Organization.Lift

/-!
# A001 — The bijective matching lift and Hall's criterion

Book II §4.1 calls the matching lift "an injective assignment of related partners" and says Hall's
theorem is its exact criterion.  `Organization.Lift.Matching R U V` is a *bijection* of `U` onto `V`
inside `R`, and `Organization.Lift.matching_iff_hall` is about injections of a whole finite carrier.
This file connects them: on finite selections, the bijective matching lift is Hall's condition plus
equal size; the injective reading is Hall's condition alone; they differ exactly by the size
equation (witness: one source, two targets).
-/

namespace A001.MatchingHall
open Organization.Lift
open Classical

variable {A B : Type} (R : A → B → Prop) (U : Set A) (V : Set B) [Fintype U] [Fintype V]

/-- The relation restricted to the selections. -/
def restr (a : U) (b : V) : Prop := R a.1 b.1

/-- The injective matching lift (Book II's prose reading). -/
def InjMatching : Prop := ∃ f : U → V, Function.Injective f ∧ ∀ a, R a.1 (f a).1

/-- **Injective matching lift ⇔ Hall's condition** on the selected sources. -/
theorem injMatching_iff_hall :
    InjMatching R U V ↔ ∀ s : Finset U, s.card ≤ (nbhd (restr R U V) s).card :=
  matching_iff_hall (restr R U V)

/-- **Bijective matching lift ⇔ injective matching lift and equal size.** -/
theorem matching_iff_inj_card :
    Matching R U V ↔ InjMatching R U V ∧ Fintype.card U = Fintype.card V := by
  constructor
  · rintro ⟨f, hf, hR⟩
    exact ⟨⟨f, hf.1, hR⟩, Fintype.card_of_bijective hf⟩
  · rintro ⟨⟨f, hf, hR⟩, hc⟩
    exact ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩, hR⟩

/-- **Bijective matching lift ⇔ Hall's condition and equal size.** -/
theorem matching_iff_hall_card :
    Matching R U V ↔
      (∀ s : Finset U, s.card ≤ (nbhd (restr R U V) s).card) ∧ Fintype.card U = Fintype.card V := by
  rw [matching_iff_inj_card, injMatching_iff_hall]

/-- **The readings differ**: one source, two targets, everything related — an injective matching,
no bijective one. -/
theorem inj_not_matching :
    InjMatching (fun (_ : Unit) (_ : Bool) => True) Set.univ Set.univ ∧
      ¬ Matching (fun (_ : Unit) (_ : Bool) => True) Set.univ Set.univ := by
  constructor
  · exact ⟨fun _ => ⟨true, trivial⟩, fun a b _ => Subsingleton.elim a b, fun _ => trivial⟩
  · rw [matching_iff_inj_card]
    rintro ⟨-, h⟩
    rw [Fintype.card_congr (Equiv.Set.univ Unit), Fintype.card_congr (Equiv.Set.univ Bool)] at h
    simp at h

end A001.MatchingHall
