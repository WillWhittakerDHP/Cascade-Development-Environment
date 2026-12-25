import CascadeMemory.Assembly.Surgery.DifunctionalReplacement
import Mathlib.Data.Fintype.Pi

/-!
# Splitting a family of sets as replacement of a middle relation

A family of sets splits when the points can be coloured with two colours so that every set has points of both colours.
Between suitable ends, a fixed middle relation has a difunctional replacement iff the nonempty sets of the family
split (`replaceable_iff`), so iff the family splits when all its sets are nonempty (`splits_iff_replaceable`).  An
empty set prevents splitting and not replacement (`Examples.empty_set`).

The lines of the Fano plane do not split, and any six of them do; so the middle built from the seven lines has no
difunctional replacement, while without any one line it has (`Examples.Fano.not_replaceable`,
`Examples.Fano.replaceable_without_line`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery.SetSplitting

open Cascade.Assembly DifunctionalReplacement

variable {J X : Type}

/-- Some set `P` of points meets every member of the family, and so does its complement. -/
def Splits (mem : J → X → Prop) : Prop := ∃ P : Set X, ∀ j, (∃ x ∈ P, mem j x) ∧ ∃ x ∉ P, mem j x

/-- The left ends: a set sees its points, and each of two further ends sees one further point. -/
def ends (mem : J → X → Prop) : J ⊕ Bool → X ⊕ Bool → Prop := Sum.LiftRel mem Eq

/-- The middle: a point of the family goes to both values, a further point to its own. -/
def middle : X ⊕ Bool → Bool → Prop := Sum.elim (fun _ _ => True) Eq

theorem seen_set (mem : J → X → Prop) (D : X ⊕ Bool → Bool → Prop) (j : J) (c : Bool) :
    Seen (ends mem) D Eq (.inl j) c ↔ ∃ x, mem j x ∧ D (.inl x) c := by
  simp [Seen, ends]

theorem seen_further (mem : J → X → Prop) (D : X ⊕ Bool → Bool → Prop) (i c : Bool) :
    Seen (ends mem) D Eq (.inr i) c ↔ D (.inr i) c := by
  simp [Seen, ends]

theorem replaceable_iff (mem : J → X → Prop) :
    Replaceable (ends mem) middle Eq ↔
      Splits fun (j : {j // ∃ x, mem j x}) => mem j := by
  constructor
  · rintro ⟨D, hD, h⟩
    have hf : ∀ i c, D (.inr i) c ↔ i = c := fun i c =>
      (seen_further mem D i c).symm.trans ((h _ c).trans (seen_further mem middle i c))
    have hs : ∀ (j : {j // ∃ x, mem j x}) c, ∃ x, mem j x ∧ D (.inl x) c := fun j c =>
      (seen_set mem D j c).1 ((h _ c).2 ((seen_set mem middle j c).2 (j.2.imp fun _ hx => ⟨hx, trivial⟩)))
    refine ⟨{x | D (.inl x) false}, fun j => ⟨?_, ?_⟩⟩
    · obtain ⟨x, hx, hd⟩ := hs j false
      exact ⟨x, hd, hx⟩
    · obtain ⟨x, hx, hd⟩ := hs j true
      exact ⟨x, fun hn => Bool.noConfusion ((hf false true).1 (hD _ _ _ _ ((hf _ _).2 rfl) hn hd)), hx⟩
  · rintro ⟨P, hP⟩
    classical
    refine ⟨fun x c => Sum.elim (fun x => decide (x ∉ P)) id x = c, fun _ _ _ _ h₁ h₂ h₃ =>
      h₁.trans (h₂.symm.trans h₃), ?_⟩
    rintro (j | i) c
    · rw [seen_set, seen_set]
      refine ⟨fun ⟨x, hx, _⟩ => ⟨x, hx, trivial⟩, fun ⟨x, hx, _⟩ => ?_⟩
      obtain ⟨⟨y, hy, hjy⟩, z, hz, hjz⟩ := hP ⟨j, x, hx⟩
      cases c
      · exact ⟨y, hjy, by simpa using hy⟩
      · exact ⟨z, hjz, by simpa using hz⟩
    · rw [seen_further, seen_further]
      rfl

theorem splits_iff_replaceable {mem : J → X → Prop} (hne : ∀ j, ∃ x, mem j x) :
    Splits mem ↔ Replaceable (ends mem) middle Eq := by
  rw [replaceable_iff]
  exact exists_congr fun P => ⟨fun h j => h j, fun h j => h ⟨j, hne j⟩⟩

theorem not_splits_of_empty {mem : J → X → Prop} {j : J} (hj : ∀ x, ¬ mem j x) : ¬ Splits mem :=
  fun ⟨_, h⟩ => let ⟨x, _, hx⟩ := (h j).1; hj x hx

theorem splits_iff_bool (mem : J → X → Prop) :
    Splits mem ↔ ∃ p : X → Bool, ∀ j c, ∃ x, p x = c ∧ mem j x := by
  classical
  constructor
  · rintro ⟨P, h⟩
    refine ⟨fun x => decide (x ∈ P), fun j c => ?_⟩
    cases c
    · simpa using (h j).2
    · simpa using (h j).1
  · rintro ⟨p, h⟩
    exact ⟨{x | p x = true}, fun j => ⟨h j true, by simpa using h j false⟩⟩

namespace Examples

theorem empty_set :
    ¬ Splits (fun (_ _ : Unit) => False) ∧
      Replaceable (ends fun (_ _ : Unit) => False) middle Eq :=
  ⟨not_splits_of_empty (j := ()) fun _ => id, (replaceable_iff _).2 ⟨∅, fun ⟨_, h⟩ => (h.choose_spec).elim⟩⟩

namespace Fano

/-- The line `j` of the Fano plane contains the points `j`, `j + 1` and `j + 3` modulo seven. -/
def Line (j x : Fin 7) : Prop := x = j ∨ x = j + 1 ∨ x = j + 3

instance (j x : Fin 7) : Decidable (Line j x) := inferInstanceAs (Decidable (_ ∨ _))

theorem two_points_on_one_line : ∀ x y : Fin 7, x ≠ y → ∃! j, Line j x ∧ Line j y := by
  unfold ExistsUnique
  decide +kernel

theorem not_splits : ¬ Splits Line := by
  rw [splits_iff_bool]
  decide +kernel

theorem splits_without_line (k : Fin 7) : Splits fun (j : {j // j ≠ k}) => Line j := by
  rw [splits_iff_bool]
  -- the omitted line gets one colour, the other points the other
  refine ⟨fun x => decide (Line k x), fun j => ?_⟩
  revert j k
  decide +kernel

theorem not_replaceable :
    ¬ Replaceable (ends Line) middle Eq :=
  fun h => not_splits ((splits_iff_replaceable fun j => ⟨j, .inl rfl⟩).2 h)

theorem replaceable_without_line (k : Fin 7) :
    Replaceable (ends fun (j : {j // j ≠ k}) => Line j) middle Eq :=
  (splits_iff_replaceable fun j => ⟨j.1, .inl rfl⟩).1 (splits_without_line k)

end Fano
end Examples

end Cascade.Assembly.Surgery.SetSplitting
