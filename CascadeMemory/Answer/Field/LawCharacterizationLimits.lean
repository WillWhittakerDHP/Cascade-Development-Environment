import Cascade.Answer.Field
import Cascade.Assembly
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite
import CascadeMemory.Agreement.Rejoining.MarginalHull
import CascadeMemory.Answer.Field.LawCharacterization

open Cascade.Agreement.Rejoining.MarginalHull (hull)


/-!
# Limits of the laws of the answer field, and errors from ignoring a coupling

* The union law, hence monotonicity, and the trace and locality laws, together with the empty and singleton laws, do not
  characterize the field, even as laws of a functional `Φ Γ q` over all questions, where trace and locality can be
  stated (`Φ_not_field`).
* The empty law is needed in `finite_field_iff` (`empty_law_needed`).
* Ignoring a coupling over a nonempty join can turn one answer into several (`coupling_false_underdetermined`).
* Over an empty join it can also turn no answer into several (`coupling_empty_to_several`).
* For a nonempty family, the hull determines an answer iff every family with the same marginals determines it
  (`hull_determined_iff`).
-/

namespace Cascade.Answer.Field.LawCharacterization.Counterexamples
open Cascade.Answer

/-! ## The laws as laws of a functional -/

/-- A field-like functional: the image when it is finite, everything otherwise. -/
noncomputable def Φ {M A : Type} (Γ : Set M) (q : M → A) : Set A :=
  InfiniteCounterexample.Φ (q '' Γ)

theorem Φ_union {M A : Type} (Γ Γ' : Set M) (q : M → A) :
    Φ (Γ ∪ Γ') q = Φ Γ q ∪ Φ Γ' q := by
  unfold Φ; rw [Set.image_union, InfiniteCounterexample.union_law]

theorem Φ_trace {M M' A : Type} (Γ' : Set M') (τ : M' → M) (q : M → A) :
    Φ Γ' (q ∘ τ) = Φ (τ '' Γ') q := by
  unfold Φ; rw [Set.image_comp]

theorem Φ_congr {M A : Type} {Γ : Set M} {q q' : M → A} (h : Set.EqOn q q' Γ) :
    Φ Γ q = Φ Γ q' := by
  unfold Φ; rw [Set.image_congr h]

theorem Φ_empty {M A : Type} (q : M → A) : Φ (∅ : Set M) q = ∅ := by simp [Φ, InfiniteCounterexample.Φ]

theorem Φ_singleton {M A : Type} (m : M) (q : M → A) : Φ {m} q = {q m} := by simp [Φ, InfiniteCounterexample.Φ]

theorem Φ_not_field : ¬ ∀ (Γ : Set ℕ) (q : ℕ → ℕ), Φ Γ q = Field Γ q := fun h =>
  InfiniteCounterexample.not_field ⟨id, fun S => by simpa [Φ] using h S id⟩

/-! ## The empty law on a finite carrier -/

def Φu (_ : Set Unit) : Set Unit := Set.univ

theorem empty_law_needed :
    (∀ S T, Φu (S ∪ T) = Φu S ∪ Φu T) ∧ (∀ m, ∃ a, Φu {m} = {a}) ∧
      ¬ ∃ q : Unit → Unit, ∀ S, Φu S = Field S q := by
  refine ⟨fun _ _ => by simp [Φu], fun _ => ⟨(), by ext x; simp [Φu]⟩, ?_⟩
  rintro ⟨q, hq⟩
  have := hq ∅
  simp [Φu, Field] at this

/-! ## Ignoring a coupling -/

open Cascade.Assembly in
theorem coupling_false_underdetermined :
    Field (join (Set.univ : Set Bool) ({true} : Set Bool) (· = ·)) Prod.fst = {true} ∧
    Field (Set.univ : Set Bool) id = Set.univ := by
  constructor
  · ext b; simp [Field, join]
  · simp [Field]

open Cascade.Assembly in
theorem coupling_empty_to_several :
    Field (join (Set.univ : Set Bool) (Set.univ : Set Bool) (fun _ _ => False)) Prod.fst = ∅ ∧
    Field (Set.univ : Set Bool) id = Set.univ := by
  constructor
  · ext b; simp [Field, join]
  · simp [Field]

/-! ## When the hull determines an answer -/

theorem hull_determined_iff {X Y A : Type} (Γ : Set (X × Y)) (hΓ : Γ.Nonempty)
    (q : X × Y → A) (b : A) :
    Field (hull Γ) q = {b} ↔
      ∀ Δ : Set (X × Y), Prod.fst '' Δ = Prod.fst '' Γ → Prod.snd '' Δ = Prod.snd '' Γ →
        Field Δ q = {b} := by
  obtain ⟨p, hp⟩ := hΓ
  have hx : (Prod.fst '' Γ).Nonempty := ⟨p.1, p, hp, rfl⟩
  have hy : (Prod.snd '' Γ).Nonempty := ⟨p.2, p, hp, rfl⟩
  constructor
  · intro h Δ h1 h2
    have hsub : Δ ⊆ hull Γ := fun r hr => ⟨h1 ▸ ⟨r, hr, rfl⟩, h2 ▸ ⟨r, hr, rfl⟩⟩
    have hΔ : Δ.Nonempty := by
      obtain ⟨x, r, hr, _⟩ := h1 ▸ hx
      exact ⟨r, hr⟩
    have hF : Field Δ q ⊆ {b} := h ▸ Set.image_mono hsub
    exact (Set.Nonempty.subset_singleton_iff (hΔ.image q)).1 hF
  · intro h
    exact h (hull Γ) (Set.fst_image_prod _ hy) (Set.snd_image_prod hx _)

end Cascade.Answer.Field.LawCharacterization.Counterexamples
