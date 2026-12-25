import Cascade.Answer.Field
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Nat

/-!
# Laws that characterize the answer field

The answer field `Field Γ q = q '' Γ` is monotone, preserves binary unions, obeys the trace law and depends only on
the values of `q` on `Γ`.  These laws do not characterize it (`Counterexamples.Φ_not_field`, in
`LawCharacterizationLimits`).  Among the operators `Φ` on families:

* `exists_free_extension`: an operator from families to a complete lattice that preserves arbitrary unions is fixed by
  its values at the one-member families, and those may be chosen freely.
* `sUnion_iff`: an operator into a complete lattice preserves arbitrary unions iff its value at each family is the join
  of the values of some `f` at the members.  For `L = Set A`, `f` is a set-valued question `R : M → Set A`, and `Φ` is
  the additive extension `Cascade.Sufficiency.PointDetermination.ext R` (`ext_eq_biUnion`, in
  `Observation/PointDetermination/Correspondences.lean`).
* `field_iff`: `Φ` preserves arbitrary unions and sends each one-member family to a one-answer
  field iff `Φ = Field · q` for some question `q`, which is then unique (`question_unique`).
* `finite_field_iff`: on a finite carrier, the empty law `Φ ∅ = ∅`, binary unions and the
  singleton law suffice.
* `InfiniteCounterexample`: on `ℕ`, binary unions, the empty law and the singleton law do **not** suffice, although
  binary unions give monotonicity: `Φ S = S` for finite `S`, `univ` otherwise (`InfiniteCounterexample.not_field`).
-/

namespace Cascade.Answer.Field.LawCharacterization
open Cascade.Answer

variable {M A : Type}

theorem exists_free_extension {M L : Type*} [CompleteLattice L] (f : M → L) :
    ∃ Φ : sSupHom (Set M) L, (∀ S, Φ S = ⨆ m ∈ S, f m) ∧ (∀ m, Φ {m} = f m) ∧
      ∀ Ψ : sSupHom (Set M) L, (∀ m, Ψ {m} = f m) → Ψ = Φ := by
  refine ⟨⟨fun S => ⨆ m ∈ S, f m, fun 𝒮 => ?_⟩, fun S => rfl, fun m => iSup_singleton, fun Φ h => ?_⟩
  · simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, sSup_image, iSup_exists, iSup_and]
    rw [iSup_comm]
    exact iSup_congr fun S => iSup_comm
  · ext S
    change Φ S = ⨆ m ∈ S, f m
    conv_lhs => rw [← Set.biUnion_of_singleton S]
    simp only [← Set.iSup_eq_iUnion, map_iSup, h]

theorem sUnion_iff {M L : Type*} [CompleteLattice L] (Φ : Set M → L) :
    (∀ 𝒮 : Set (Set M), Φ (⋃₀ 𝒮) = ⨆ S ∈ 𝒮, Φ S) ↔ ∃ f : M → L, ∀ S, Φ S = ⨆ m ∈ S, f m := by
  constructor
  · intro h
    obtain ⟨Ψ, hΨ, -, hu⟩ := exists_free_extension fun m => Φ {m}
    have := hu ⟨Φ, fun 𝒮 => (h 𝒮).trans sSup_image.symm⟩ fun _ => rfl
    exact ⟨_, fun S => (DFunLike.congr_fun this S).trans (hΨ S)⟩
  · rintro ⟨f, hf⟩ 𝒮
    obtain ⟨Ψ, hΨ, -⟩ := exists_free_extension f
    simp only [hf, ← hΨ]
    exact (Ψ.map_sSup' 𝒮).trans sSup_image

theorem field_iff (Φ : Set M → Set A) :
    ((∀ 𝒮 : Set (Set M), Φ (⋃₀ 𝒮) = ⋃ S ∈ 𝒮, Φ S) ∧ ∀ m, ∃ a, Φ {m} = {a}) ↔
      ∃ q : M → A, ∀ S, Φ S = Field S q := by
  constructor
  · rintro ⟨hu, hs⟩
    obtain ⟨R, hR⟩ := (sUnion_iff Φ).1 hu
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

theorem question_unique {q q' : M → A} (h : ∀ S, Field S q = Field S q') : q = q' := by
  funext m
  have := h {m}
  simp only [Field, Set.image_singleton, Set.singleton_eq_singleton_iff] at this
  exact this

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

namespace InfiniteCounterexample

open Classical in
/-- Finite families answered as by the identity question; infinite families answered by everything. -/
noncomputable def Φ {A : Type} (S : Set A) : Set A := if S.Finite then S else Set.univ

theorem empty_law : Φ (∅ : Set ℕ) = ∅ := by simp [Φ]

theorem union_law {A : Type} (S T : Set A) : Φ (S ∪ T) = Φ S ∪ Φ T := by
  unfold Φ
  by_cases hS : S.Finite <;> by_cases hT : T.Finite <;> simp [hS, hT, Set.finite_union]

theorem singleton_law (m : ℕ) : Φ {m} = {m} := by simp [Φ]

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

end InfiniteCounterexample

end Cascade.Answer.Field.LawCharacterization
