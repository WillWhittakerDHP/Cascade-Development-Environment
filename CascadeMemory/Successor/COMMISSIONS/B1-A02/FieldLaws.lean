import Cascade.Answer.Field
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Nat

/-!
# B1-A02 — which laws characterize the answer field?

Book I §4.5 lists four laws of `Field Γ q = q '' Γ` (monotone, binary unions, trace, locality) and
says they explain the operations of Chapter 4.  It does not claim they characterize the field.  Here
the field is characterized among operators `Φ : Set M → Set A` on families:

* `relational_iff`: `Φ` preserves **arbitrary** unions iff it is the image of a set-valued question
  `R : M → Set A` (`Φ S = ⋃ m ∈ S, R m`).
* `field_iff`: `Φ` preserves arbitrary unions and sends each one-member family to a one-answer
  field iff `Φ = Field · q` for some question `q`, which is then unique (`question_unique`).
* `finite_field_iff`: on a finite carrier, the empty law `Φ ∅ = ∅`, binary unions and the
  singleton law suffice.
* `Infinite.*`: on `ℕ`, binary unions, the empty law, monotonicity and the singleton law do **not**
  suffice: `Φ S = S` for finite `S`, `univ` otherwise.
-/

namespace B1A02.FieldLaws
open Cascade.Answer

variable {M A : Type}

/-- **Union-preserving operators are relational images.** -/
theorem relational_iff (Φ : Set M → Set A) :
    (∀ 𝒮 : Set (Set M), Φ (⋃₀ 𝒮) = ⋃ S ∈ 𝒮, Φ S) ↔ ∃ R : M → Set A, ∀ S, Φ S = ⋃ m ∈ S, R m := by
  constructor
  · intro h
    refine ⟨fun m => Φ {m}, fun S => ?_⟩
    have hS : S = ⋃₀ ((fun m => ({m} : Set M)) '' S) := by
      ext x; simp
    conv_lhs => rw [hS, h]
    ext a; simp
  · rintro ⟨R, hR⟩ 𝒮
    rw [hR]
    ext a
    simp only [Set.mem_iUnion, Set.mem_sUnion, hR]
    constructor
    · rintro ⟨m, ⟨S, hS, hm⟩, ha⟩; exact ⟨S, hS, m, hm, ha⟩
    · rintro ⟨S, hS, m, hm, ha⟩; exact ⟨m, ⟨S, hS, hm⟩, ha⟩

/-- **Characterization of the answer field**: arbitrary unions plus the singleton law. -/
theorem field_iff (Φ : Set M → Set A) :
    ((∀ 𝒮 : Set (Set M), Φ (⋃₀ 𝒮) = ⋃ S ∈ 𝒮, Φ S) ∧ ∀ m, ∃ a, Φ {m} = {a}) ↔
      ∃ q : M → A, ∀ S, Φ S = Field S q := by
  constructor
  · rintro ⟨hu, hs⟩
    obtain ⟨R, hR⟩ := (relational_iff Φ).1 hu
    choose q hq using hs
    refine ⟨q, fun S => ?_⟩
    have hRm : ∀ m, R m = {q m} := fun m => by
      have := hR {m}; rw [hq m] at this; rw [this]; simp
    rw [hR, Field]; ext a; simp [hRm, eq_comm]
  · rintro ⟨q, hq⟩
    refine ⟨fun 𝒮 => ?_, fun m => ⟨q m, by rw [hq, Field, Set.image_singleton]⟩⟩
    ext a
    simp only [hq, Field, Set.mem_image, Set.mem_sUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨m, ⟨S, hS, hm⟩, rfl⟩; exact ⟨S, hS, m, hm, rfl⟩
    · rintro ⟨S, hS, m, hm, rfl⟩; exact ⟨m, ⟨S, hS, hm⟩, rfl⟩

/-- The question is recovered from its fields on one-member families. -/
theorem question_unique {q q' : M → A} (h : ∀ S, Field S q = Field S q') : q = q' := by
  funext m
  have := h {m}
  simp only [Field, Set.image_singleton, Set.singleton_eq_singleton_iff] at this
  exact this

/-- **Finite carriers**: the empty law, binary unions and the singleton law suffice. -/
theorem finite_field_iff [Finite M] (Φ : Set M → Set A) :
    (Φ ∅ = ∅ ∧ (∀ S T, Φ (S ∪ T) = Φ S ∪ Φ T) ∧ ∀ m, ∃ a, Φ {m} = {a}) ↔
      ∃ q : M → A, ∀ S, Φ S = Field S q := by
  constructor
  · rintro ⟨he, hu, hs⟩
    choose q hq using hs
    refine ⟨q, fun S => ?_⟩
    refine Set.Finite.induction_on S (Set.toFinite S) ?_ ?_
    · rw [he, Field, Set.image_empty]
    · intro a s _ _ ih
      rw [Set.insert_eq, hu, hq, ih, Field, Field, Set.image_union, Set.image_singleton]
  · rintro ⟨q, hq⟩
    refine ⟨by rw [hq, Field, Set.image_empty], fun S T => by simp only [hq, Field, Set.image_union],
      fun m => ⟨q m, by rw [hq, Field, Set.image_singleton]⟩⟩

namespace Infinite

open Classical in
/-- Finite families answered as by the identity question; infinite families answered by everything. -/
noncomputable def Φ (S : Set ℕ) : Set ℕ := if S.Finite then S else Set.univ

theorem empty_law : Φ ∅ = ∅ := by simp [Φ]

theorem union_law (S T : Set ℕ) : Φ (S ∪ T) = Φ S ∪ Φ T := by
  unfold Φ
  by_cases hS : S.Finite <;> by_cases hT : T.Finite <;> simp [hS, hT, Set.finite_union]

theorem mono_law {S T : Set ℕ} (h : S ⊆ T) : Φ S ⊆ Φ T := by
  have := union_law S T
  rw [Set.union_eq_self_of_subset_left h] at this
  rw [this]; exact Set.subset_union_left

theorem singleton_law (m : ℕ) : Φ {m} = {m} := by simp [Φ]

/-- **Binary unions do not characterize the field on an infinite carrier.** -/
theorem not_field : ¬ ∃ q : ℕ → ℕ, ∀ S, Φ S = Field S q := by
  rintro ⟨q, hq⟩
  have hid : ∀ m, q m = m := fun m => by
    have := hq {m}
    rw [singleton_law, Field, Set.image_singleton, Set.singleton_eq_singleton_iff] at this
    exact this.symm
  have hev := hq (Set.Ioi 0)
  have hinf : ¬ (Set.Ioi (0 : ℕ)).Finite := Set.Ioi_infinite 0
  have h1 : (0 : ℕ) ∈ Φ (Set.Ioi 0) := by simp [Φ, hinf]
  rw [hev, Field] at h1
  obtain ⟨n, hn, hn1⟩ := h1
  rw [hid] at hn1
  subst hn1
  exact absurd hn (by simp)

end Infinite

end B1A02.FieldLaws
