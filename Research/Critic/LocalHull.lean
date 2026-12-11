import Mathlib

/-!
Copy (definitions and the theorems used here) of Research/Organized/LocalHull.lean at
exp:3b4f40628651b0b8d5038f1ba2b40792215af987, for a bridge to Research.B026.Recon (B026 critic-1).
-/

set_option autoImplicit false

namespace RR18.LocalHull

variable {ι J : Type} {X : ι → Type} (u : J → Set ι)

/-- Agreement on a set of coordinates. -/
def AgreeOn (s : Set ι) (x y : ∀ i, X i) : Prop := ∀ i ∈ s, x i = y i

/-- Restriction to a window. -/
def proj (s : Set ι) (x : ∀ i, X i) : ∀ i : s, X i := fun i => x i

/-- The hull. -/
def H (D : Set (∀ i, X i)) : Set (∀ i, X i) := {x | ∀ j, ∃ d ∈ D, AgreeOn (u j) x d}

/-- A predicate reads only the window `s`. -/
def ReadsOnly (s : Set ι) (P : (∀ i, X i) → Prop) : Prop := ∀ x y, AgreeOn s x y → (P x ↔ P y)

/-- A conjunction of window-local predicates. -/
def LocalConj (E : Set (∀ i, X i)) : Prop :=
  ∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x, x ∈ E ↔ ∀ j, P j x

theorem proj_eq_iff (s : Set ι) (x y : ∀ i, X i) : proj s x = proj s y ↔ AgreeOn s x y := by
  constructor
  · intro h i hi; exact congrFun h ⟨i, hi⟩
  · intro h; funext i; exact h i i.2

theorem subset_hull (D : Set (∀ i, X i)) : D ⊆ H u D := fun x hx _ => ⟨x, hx, fun _ _ => rfl⟩

theorem hull_localConj (D : Set (∀ i, X i)) : LocalConj u (H u D) := by
  refine ⟨fun j x => ∃ d ∈ D, AgreeOn (u j) x d, ?_, fun x => Iff.rfl⟩
  intro j x y hxy
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).symm.trans (h i hi)⟩
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).trans (h i hi)⟩

/-- **Relative presentation test.** -/
theorem relLocal_iff (Γ C : Set (∀ i, X i)) :
    (∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ j, P j x) ↔
      Γ ∩ H u (C ∩ Γ) = C ∩ Γ := by
  constructor
  · rintro ⟨P, hP, hC⟩
    apply Set.Subset.antisymm
    · rintro x ⟨hxΓ, hx⟩
      refine ⟨(hC x hxΓ).2 fun j => ?_, hxΓ⟩
      obtain ⟨d, ⟨hdC, hdΓ⟩, hxd⟩ := hx j
      exact (hP j x d hxd).2 ((hC d hdΓ).1 hdC j)
    · rintro x ⟨hxC, hxΓ⟩
      exact ⟨hxΓ, subset_hull u _ ⟨hxC, hxΓ⟩⟩
  · intro h
    obtain ⟨P, hP, hEq⟩ := hull_localConj u (C ∩ Γ)
    refine ⟨P, hP, fun x hxΓ => ⟨fun hxC => (hEq x).1 (subset_hull u _ ⟨hxC, hxΓ⟩), fun hx => ?_⟩⟩
    have : x ∈ Γ ∩ H u (C ∩ Γ) := ⟨hxΓ, (hEq x).2 hx⟩
    rw [h] at this
    exact this.1

end RR18.LocalHull
