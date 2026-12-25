import Mathlib.Data.Set.Image
import Mathlib.Data.Fin.Basic

/-!
# Whether the outcomes of a test exclude anything

A test on the situations in `Γ` has the possible outcomes `P x` at `x`; two situations may share an outcome, and one may
have several.  An outcome that is possible in `Γ` *narrows* `Γ` when it is not possible everywhere in `Γ`.

* Some outcome narrows exactly when two situations in `Γ` differ in their possible outcomes (`someNarrows_iff`), and
  every possible outcome narrows exactly when no outcome is common to all of `Γ` (`everyNarrows_iff`, for `Γ` nonempty).
* If some outcome narrows a nonempty part of `Γ`, some outcome narrows `Γ`, and likewise for every outcome
  (`narrowing_of_subset`).
* If some outcome is possible in `Γ`, and any two outcomes that are possible together somewhere in `Γ` are possible at
  the same situations in `Γ`, the two properties are one (`everyNarrows_iff_someNarrows`); this covers a nonempty `Γ`
  with exactly one outcome at each situation.  In general they differ (`some_not_every`).
* Both properties hold of `Γ` exactly when they hold of a family that is mapped onto `Γ` (`narrowing_image`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema.NarrowingOutcomes

variable {M M' C : Type*} {Γ Γ' : Set M} {P : M → C → Prop}

/-- Some possible outcome is not possible everywhere in `Γ`. -/
def SomeNarrows (Γ : Set M) (P : M → C → Prop) : Prop := ∃ c, (∃ x ∈ Γ, P x c) ∧ ∃ y ∈ Γ, ¬ P y c

/-- No possible outcome is possible everywhere in `Γ`. -/
def EveryNarrows (Γ : Set M) (P : M → C → Prop) : Prop := ∀ c, (∃ x ∈ Γ, P x c) → ∃ y ∈ Γ, ¬ P y c

theorem someNarrows_iff : SomeNarrows Γ P ↔ ∃ x ∈ Γ, ∃ y ∈ Γ, P x ≠ P y := by
  constructor
  · rintro ⟨c, ⟨x, hx, hc⟩, y, hy, hc'⟩
    exact ⟨x, hx, y, hy, fun e => hc' (e ▸ hc)⟩
  · rintro ⟨x, hx, y, hy, h⟩
    by_contra H
    simp only [SomeNarrows, not_exists, not_and, not_not] at H
    exact h (funext fun c => propext ⟨fun hc => H c ⟨x, hx, hc⟩ y hy, fun hc => H c ⟨y, hy, hc⟩ x hx⟩)

theorem everyNarrows_iff (h : Γ.Nonempty) : EveryNarrows Γ P ↔ ¬ ∃ c, ∀ x ∈ Γ, P x c := by
  obtain ⟨x, hx⟩ := h
  constructor
  · rintro H ⟨c, hc⟩
    obtain ⟨y, hy, hn⟩ := H c ⟨x, hx, hc x hx⟩
    exact hn (hc y hy)
  · intro H c _
    by_contra! hc
    exact H ⟨c, hc⟩

theorem narrowing_of_subset (h : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    (SomeNarrows Γ' P → SomeNarrows Γ P) ∧ (EveryNarrows Γ' P → EveryNarrows Γ P) := by
  refine ⟨fun ⟨c, ⟨x, hx, hc⟩, y, hy, hc'⟩ => ⟨c, ⟨x, h hx, hc⟩, y, h hy, hc'⟩, fun H => ?_⟩
  rw [everyNarrows_iff (hne.mono h)]
  rw [everyNarrows_iff hne] at H
  exact fun ⟨c, hc⟩ => H ⟨c, fun x hx => hc x (h hx)⟩

theorem everyNarrows_iff_someNarrows (h : ∃ x ∈ Γ, ∃ c, P x c)
    (hP : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ c d, P x c → P x d → P y c → P y d) : EveryNarrows Γ P ↔ SomeNarrows Γ P := by
  obtain ⟨x, hx, c, hc⟩ := h
  refine ⟨fun H => ⟨c, ⟨x, hx, hc⟩, H c ⟨x, hx, hc⟩⟩, ?_⟩
  rintro ⟨d, ⟨y, hy, hd⟩, z, hz, hn⟩
  rw [everyNarrows_iff ⟨x, hx⟩]
  rintro ⟨e, he⟩
  exact hn (hP y hy z hz e d (he y hy) hd (he z hz))

theorem some_not_every : ∃ P : Fin 2 → Fin 2 → Prop, SomeNarrows Set.univ P ∧ ¬ EveryNarrows Set.univ P :=
  ⟨fun x c => c = 0 ∨ x = 1, ⟨1, ⟨1, trivial, .inr rfl⟩, 0, trivial, by decide⟩, fun H =>
    let ⟨_, _, h⟩ := H 0 ⟨0, trivial, .inl rfl⟩; h (.inl rfl)⟩

theorem narrowing_image (f : M' → M) (Δ : Set M') :
    (SomeNarrows Δ (fun x => P (f x)) ↔ SomeNarrows (f '' Δ) P) ∧
      (EveryNarrows Δ (fun x => P (f x)) ↔ EveryNarrows (f '' Δ) P) := by
  simp [SomeNarrows, EveryNarrows]

end Cascade.Inquiry.Schema.NarrowingOutcomes
