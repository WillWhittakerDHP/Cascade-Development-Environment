import CascadeMemory.State.Present.WholeAndParts
import Mathlib.Data.Set.Card

/-!
# Rival readings of a condition word said of a whole

A word such as "on" or "isolating", said of a whole, has a truth value in a case only under a reading (`Reading`).  Two
readings are rivals on the admitted cases when some case separates them.

With every case admitted, and at least one, and a mode that some state has and some state lacks, *some participant*,
*every participant* and *the designated participant* agree pairwise exactly when there is no participant besides the
designated one (`agree_iff_subsingleton`).

A quantity reads the states of the participants, such as the sum of their flows.  It need not be determined by which of
them are in the mode: flows `(1, 0)` and `(2, 0)` have the same participants flowing and different sums, as in
`State.Present.criteria_differ`.  Some band of a quantity reproduces a reading on the admitted cases exactly when cases
with equal quantities have equal answers (`exists_band_iff`).  For finitely many participants, bands of the number in
the mode give *some* and *every*, and give the designated one only if it is alone (`count_bands`).  A separate whole
coordinate agrees with a reading of the parts under no criterion, once two admitted cases with the same coordinate
differ in that reading (`not_agree_whole`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.HiddenConditions.WholeReadings

variable {I S Q W : Type}

/-- A reading of a whole-level word for one organization with specified participants `I`.  A case gives the state of
each participant, in `S`, and the value of a whole coordinate.  The arguments of a constructor are what has to be
supplied beyond the participants, their states and the mode the word names for them: a designation; an aggregation law
on the states and a band; a criterion on the whole coordinate. -/
inductive Reading (I S Q W : Type)
  | some
  | every
  | designated (d : I)
  | band (total : (I → S) → Q) (B : Set Q)
  | whole (C : Set W)

/-- The truth value of the word in a case, where `on` holds the states that are in the mode the word names. -/
def Reading.Holds (on : Set S) : Reading I S Q W → (I → S) × W → Prop
  | .some, x => ∃ i, x.1 i ∈ on
  | .every, x => ∀ i, x.1 i ∈ on
  | .designated d, x => x.1 d ∈ on
  | .band total B, x => total x.1 ∈ B
  | .whole C, x => x.2 ∈ C

/-- The two readings give the same answer in every admitted case; otherwise they are rivals there. -/
def Agree (on : Set S) (Γ : Set ((I → S) × W)) (r r' : Reading I S Q W) : Prop :=
  ∀ x ∈ Γ, r.Holds on x ↔ r'.Holds on x

theorem agree_iff_subsingleton [Nonempty W] {on : Set S} (h₁ : on.Nonempty) (h₀ : onᶜ.Nonempty) (d : I) :
    (Agree on Set.univ (.some : Reading I S Q W) .every ↔ Subsingleton I) ∧
      (Agree on Set.univ (.some : Reading I S Q W) (.designated d) ↔ Subsingleton I) ∧
      (Agree on Set.univ (.every : Reading I S Q W) (.designated d) ↔ Subsingleton I) := by
  classical
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨t, ht⟩ := h₀
  have key (i j : I) : (if j = i then s else t) ∈ on ↔ j = i := by
    split_ifs with e
    · exact iff_of_true hs e
    · exact iff_of_false ht e
  refine ⟨⟨fun h => ?_, fun _ x _ => ?_⟩, ⟨fun h => ?_, fun _ x _ => ?_⟩, ⟨fun h => ?_, fun _ x _ => ?_⟩⟩
  · exact subsingleton_of_forall_eq d fun i =>
      (key d i).1 ((h (fun j => if j = d then s else t, w) trivial).1 ⟨d, (key d d).2 rfl⟩ i)
  · exact ⟨fun ⟨i, hi⟩ j => Subsingleton.elim i j ▸ hi, fun h => ⟨d, h d⟩⟩
  · exact subsingleton_of_forall_eq d fun i =>
      ((key i d).1 ((h (fun j => if j = i then s else t, w) trivial).1 ⟨i, (key i i).2 rfl⟩)).symm
  · exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i d ▸ hi, fun h => ⟨d, h⟩⟩
  · exact subsingleton_of_forall_eq d fun i =>
      (key d i).1 ((h (fun j => if j = d then s else t, w) trivial).2 ((key d d).2 rfl) i)
  · exact ⟨fun h => h d, fun h j => Subsingleton.elim d j ▸ h⟩

theorem exists_band_iff {on : Set S} {Γ : Set ((I → S) × W)} {r : Reading I S Q W} {total : (I → S) → Q} :
    (∃ B, Agree on Γ r (.band total B)) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, total x.1 = total y.1 → (r.Holds on x ↔ r.Holds on y) := by
  constructor
  · rintro ⟨B, h⟩ x hx y hy e
    rw [h x hx, h y hy, Reading.Holds, Reading.Holds, e]
  · exact fun h => ⟨{t | ∃ y ∈ Γ, total y.1 = t ∧ r.Holds on y}, fun x hx =>
      ⟨fun hr => ⟨x, hx, rfl, hr⟩, fun ⟨y, hy, e, hr⟩ => (h y hy x hx e).1 hr⟩⟩

theorem count_bands [Finite I] [Nonempty W] {on : Set S} (h₁ : on.Nonempty) (h₀ : onᶜ.Nonempty) (d : I) :
    Agree on Set.univ (.some : Reading I S ℕ W) (.band (fun x => {i | x i ∈ on}.ncard) {0}ᶜ) ∧
      Agree on Set.univ (.every : Reading I S ℕ W) (.band (fun x => {i | x i ∈ on}.ncard) {Nat.card I}) ∧
      ((∃ B, Agree on Set.univ (.designated d : Reading I S ℕ W) (.band (fun x => {i | x i ∈ on}.ncard) B)) ↔
        Subsingleton I) := by
  classical
  have hs : Agree on Set.univ (.some : Reading I S ℕ W) (.band (fun x => {i | x i ∈ on}.ncard) {0}ᶜ) := fun x _ => by
    simp [Reading.Holds, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  refine ⟨hs, fun x _ => ?_, fun h => ?_, fun h => ⟨{0}ᶜ, fun x hx => ?_⟩⟩
  · simp [Reading.Holds, ← Set.eq_univ_iff_ncard, Set.eq_univ_iff_forall]
  · obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨s, hs⟩ := h₁
    obtain ⟨t, ht⟩ := h₀
    have key (i j : I) : (if j = i then s else t) ∈ on ↔ j = i := by
      split_ifs with e
      · exact iff_of_true hs e
      · exact iff_of_false ht e
    refine subsingleton_of_forall_eq d fun i => ((key i d).1 ?_).symm
    exact (exists_band_iff.1 h (fun j => if j = d then s else t, w) trivial (fun j => if j = i then s else t, w)
      trivial (by simp [key])).1 ((key d d).2 rfl)
  · exact (((agree_iff_subsingleton h₁ h₀ d).2.1.2 h) x hx).symm.trans (hs x hx)

theorem not_agree_whole {on : Set S} {Γ : Set ((I → S) × W)} {r : Reading I S Q W} {x x' : I → S} {w : W}
    (h : (x, w) ∈ Γ) (h' : (x', w) ∈ Γ) (hr : r.Holds on (x, w)) (hr' : ¬ r.Holds on (x', w)) (C : Set W) :
    ¬ Agree on Γ r (.whole C) :=
  fun a => hr' ((a _ h').2 ((a _ h).1 hr))

end Cascade.Inspection.HiddenConditions.WholeReadings
