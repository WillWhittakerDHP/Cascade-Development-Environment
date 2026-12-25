import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases

/-!
# Preservation of content under changes of evaluation and designation

Before the change a handle `h` designates `d₀ h : C₀` and candidates are evaluated by `v₀ : W → C₀ → Bool`; after it,
`d₁ h : C₁` and `v₁ : W → C₁ → Bool`.  A yes/no assertion about `h` is a predicate `P : Bool → Prop` applied to the
Boolean answer at `h`.

* `preserves_iff`: every assertion has the same truth value at each `w ∈ Γ` before and after iff
  `v₀ w (d₀ h) = v₁ w (d₁ h)` on `Γ`.
* `renaming_preserves`: the renaming `d₁ = π ∘ d₀`, `v₁ w c = v₀ w (π⁻¹ c)` preserves every assertion at every handle.
* `separates_iff`: with one evaluation, content is preserved exactly when the designata are equal, for all designations,
  iff the evaluation separates candidates over `Γ`.
* `withdrawal_ends_preservation`: content preserved while two candidates are known to be alike can fail once worlds
  where they differ are readmitted.
* `no_correction_on_predicates`: the predicate a handle expresses does not determine the predicate it expresses after
  a correction of designations.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Reference.Designation.ContentPreservation

variable {W H C₀ C₁ : Type}

/-- Every yes/no assertion about the handle has the same truth value before and after, at every world of `Γ`.  This
compares truth values, not the grounds for them. -/
def Preserves (Γ : Set W) (v₀ : W → C₀ → Bool) (d₀ : H → C₀) (v₁ : W → C₁ → Bool) (d₁ : H → C₁)
    (h : H) : Prop :=
  ∀ w ∈ Γ, ∀ P : Bool → Prop, P (v₀ w (d₀ h)) ↔ P (v₁ w (d₁ h))

theorem preserves_iff (Γ : Set W) (v₀ : W → C₀ → Bool) (d₀ : H → C₀) (v₁ : W → C₁ → Bool)
    (d₁ : H → C₁) (h : H) :
    Preserves Γ v₀ d₀ v₁ d₁ h ↔ ∀ w ∈ Γ, v₀ w (d₀ h) = v₁ w (d₁ h) := by
  constructor
  · intro hp w hw
    exact (hp w hw (fun b => v₀ w (d₀ h) = b)).1 rfl
  · intro he w hw P
    rw [he w hw]

theorem renaming_preserves (Γ : Set W) (v₀ : W → C₀ → Bool) (d₀ : H → C₀) (π : C₀ ≃ C₁) (h : H) :
    Preserves Γ v₀ d₀ (fun w c => v₀ w (π.symm c)) (fun h => π (d₀ h)) h := by
  rw [preserves_iff]
  intro w _
  simp

theorem separates_iff (Γ : Set W) (v : W → C₀ → Bool) (h : H) :
    (∀ d₀ d₁ : H → C₀, Preserves Γ v d₀ v d₁ h ↔ d₀ h = d₁ h) ↔ ∀ c c', (∀ w ∈ Γ, v w c = v w c') → c = c' := by
  simp only [preserves_iff]
  exact ⟨fun H c c' => (H (fun _ => c) fun _ => c').1, fun hs _ _ => ⟨hs _ _, fun e w _ => by rw [e]⟩⟩

theorem withdrawal_ends_preservation :
    let v : Bool × Bool → Bool → Bool := fun w c => if c then w.1 else w.2
    Preserves {w | w.1 = w.2} v (fun _ : Unit => true) v (fun _ => false) () ∧
      ¬ Preserves Set.univ v (fun _ : Unit => true) v (fun _ => false) () := by
  simp [preserves_iff]

theorem no_correction_on_predicates :
    let v : Unit → Fin 3 → Bool := fun _ c => c = 2
    let f : Fin 3 → Fin 3 := ![2, 1, 2]
    ¬ ∃ F : (Unit → Bool) → Unit → Bool, ∀ c, F (fun w => v w c) = fun w => v w (f c) := by
  rintro v f ⟨F, hF⟩
  exact absurd (congrFun ((hF 0).symm.trans (hF 1)) ()) (by decide)

end Cascade.Reference.Designation.ContentPreservation
