import Cascade.Assembly
import Cascade.Answer.Field

/-!
# Two records read under one convention

Reading `r` of a record leaves the situations `ι r`, and `C` is the set of pairs of readings that go together.
`joint` reads the two records by one pair of `C`; `separate` lets each record use a reading from a different pair.
A product `C` is `Cascade.Assembly.Rect`.  The two agree for all situations and readings exactly when `C` is a product
(`joint_eq_separate_iff`).  Otherwise `joint` can answer oppositely under two sets `C` that `separate` does not
distinguish (`answers_differ`), and can be empty where `separate` is not (`separate_hides_inconsistency`).
-/

namespace Cascade.Answer.Readings.CoherentReadings

open Cascade.Assembly

section General
variable {M ρ₁ ρ₂ : Type}

/-- The situations left when the two records are read by a coherent pair of readings. -/
def joint (C : Set (ρ₁ × ρ₂)) (ι₁ : ρ₁ → Set M) (ι₂ : ρ₂ → Set M) : Set M :=
  {m | ∃ r ∈ C, m ∈ ι₁ r.1 ∧ m ∈ ι₂ r.2}

/-- The situations left when each record is read by some reading it has in a coherent pair. -/
def separate (C : Set (ρ₁ × ρ₂)) (ι₁ : ρ₁ → Set M) (ι₂ : ρ₂ → Set M) : Set M :=
  {m | (∃ r ∈ C, m ∈ ι₁ r.1) ∧ ∃ r ∈ C, m ∈ ι₂ r.2}

theorem joint_subset_separate (C : Set (ρ₁ × ρ₂)) (ι₁ : ρ₁ → Set M) (ι₂ : ρ₂ → Set M) :
    joint C ι₁ ι₂ ⊆ separate C ι₁ ι₂ :=
  fun _ ⟨r, hr, h1, h2⟩ => ⟨⟨r, hr, h1⟩, r, hr, h2⟩

end General

theorem joint_eq_separate_iff {ρ₁ ρ₂ : Type} (C : Set (ρ₁ × ρ₂)) :
    (∀ (M : Type) (ι₁ : ρ₁ → Set M) (ι₂ : ρ₂ → Set M), joint C ι₁ ι₂ = separate C ι₁ ι₂) ↔ Rect C := by
  constructor
  · intro h
    -- let a situation be a pair of readings, each record leaving the situations that carry its reading
    have key : ∀ a b a' b', (a, b) ∈ C → (a', b') ∈ C → (a, b') ∈ C := by
      intro a b a' b' h1 h2
      have : (a, b') ∈ separate C (fun r => {m : ρ₁ × ρ₂ | m.1 = r}) (fun r => {m | m.2 = r}) :=
        ⟨⟨_, h1, rfl⟩, _, h2, rfl⟩
      rw [← h] at this
      obtain ⟨⟨r, r'⟩, hr, e1, e2⟩ := this
      obtain rfl : a = r := e1
      obtain rfl : b' = r' := e2
      exact hr
    rw [rect_iff_product]
    ext ⟨a, b⟩
    refine ⟨fun h => ⟨⟨_, h, rfl⟩, _, h, rfl⟩, ?_⟩
    rintro ⟨⟨⟨a', b'⟩, h1, rfl⟩, ⟨⟨a'', b''⟩, h2, rfl⟩⟩
    exact key _ _ _ _ h1 h2
  · intro hC M ι₁ ι₂
    refine (joint_subset_separate C ι₁ ι₂).antisymm ?_
    rintro m ⟨⟨⟨a, b⟩, h1, hm1⟩, ⟨⟨a', b'⟩, h2, hm2⟩⟩
    rw [rect_iff_product] at hC
    refine ⟨(a, b'), ?_, hm1, hm2⟩
    rw [hC]
    exact ⟨⟨_, h1, rfl⟩, _, h2, rfl⟩

namespace Examples.SharedLabel

/-- A situation is a pair of values.  Each record reports one value under a label that may be inverted. -/
def ι₁ (inverted : Bool) : Set (Bool × Bool) := {m | m.1 = inverted}
/-- The second record, likewise. -/
def ι₂ (inverted : Bool) : Set (Bool × Bool) := {m | m.2 = inverted}

/-- One convention for both labels. -/
def same : Set (Bool × Bool) := {r | r.1 = r.2}
/-- Opposite conventions. -/
def opposite : Set (Bool × Bool) := {r | r.1 = !r.2}

/-- Whether the two values agree. -/
def agree (m : Bool × Bool) : Bool := m.1 == m.2

theorem answers_differ :
    {m | ∃ r ∈ same, m ∈ ι₁ r.1} = {m | ∃ r ∈ opposite, m ∈ ι₁ r.1} ∧
      {m | ∃ r ∈ same, m ∈ ι₂ r.2} = {m | ∃ r ∈ opposite, m ∈ ι₂ r.2} ∧
      separate same ι₁ ι₂ = separate opposite ι₁ ι₂ ∧
      Field.Determined (joint same ι₁ ι₂) agree true ∧
      Field.Determined (joint opposite ι₁ ι₂) agree false := by
  refine ⟨?_, ?_, ?_, ⟨⟨(true, true), (true, true), rfl, rfl, rfl⟩, ?_⟩,
    ⟨⟨(true, false), (true, false), rfl, rfl, rfl⟩, ?_⟩⟩
  · ext ⟨a, b⟩
    exact ⟨fun _ => ⟨(a, !a), (Bool.not_not a).symm, rfl⟩, fun _ => ⟨(a, a), rfl, rfl⟩⟩
  · ext ⟨a, b⟩
    exact ⟨fun _ => ⟨(!b, b), rfl, rfl⟩, fun _ => ⟨(b, b), rfl, rfl⟩⟩
  · ext ⟨a, b⟩
    exact ⟨fun _ => ⟨⟨(a, !a), (Bool.not_not a).symm, rfl⟩, (!b, b), rfl, rfl⟩,
      fun _ => ⟨⟨(a, a), rfl, rfl⟩, (b, b), rfl, rfl⟩⟩
  · rintro ⟨a, b⟩ ⟨⟨r, r'⟩, hr, h1, h2⟩
    obtain rfl : r = r' := hr
    obtain rfl : a = r := h1
    obtain rfl : b = a := h2
    exact beq_self_eq_true _
  · rintro ⟨a, b⟩ ⟨⟨r, r'⟩, hr, h1, h2⟩
    obtain rfl : r = !r' := hr
    obtain rfl : a = !r' := h1
    obtain rfl : b = r' := h2
    cases b <;> rfl

theorem separate_hides_inconsistency :
    joint opposite (fun r => {m : Bool | m = r}) (fun r => {m | m = r}) = ∅ ∧
      (separate opposite (fun r => {m : Bool | m = r}) (fun r => {m | m = r})).Nonempty := by
  constructor
  · ext m
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨⟨r, r'⟩, hr, h1, h2⟩
    obtain rfl : r = !r' := hr
    obtain rfl : m = !r' := h1
    exact absurd h2 (by cases r' <;> simp)
  · exact ⟨true, ⟨(true, false), rfl, rfl⟩, (false, true), rfl, rfl⟩

end Examples.SharedLabel

end Cascade.Answer.Readings.CoherentReadings
