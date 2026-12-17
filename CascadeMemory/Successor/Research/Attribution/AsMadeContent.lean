import Mathlib

/-!
# Simultaneous changes of meaning and designation preserve content exactly when evaluations agree

Card g57mw644 (B3-A07).  Before the change a handle `h` designates `d₀ h : C₀` and candidates are
evaluated by `v₀ : W → C₀ → Bool`; after it, `d₁ h : C₁` and `v₁ : W → C₁ → Bool`.  A yes/no assertion
about `h` is a predicate `P : Bool → Prop` applied to the Boolean answer at `h` (in particular
"the answer is `b`").

* `preserves_iff`: every assertion has the same truth value at each `w ∈ Γ` before and after iff
  `v₀ w (d₀ h) = v₁ w (d₁ h)` on `Γ`.  The converse uses the assertion "the answer equals
  `v₀ w (d₀ h)`".
* `renaming_preserves`: coordinated renaming `d₁ = π ∘ d₀`, `v₁ w c = v₀ w (π⁻¹ c)` preserves every
  assertion at every handle, though both presentations change.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.AsMadeContent

variable {W H C₀ C₁ : Type}

/-- Every yes/no assertion about the handle has the same truth value before and after, at every
admitted world. -/
def Preserves (Γ : Set W) (v₀ : W → C₀ → Bool) (d₀ : H → C₀) (v₁ : W → C₁ → Bool) (d₁ : H → C₁)
    (h : H) : Prop :=
  ∀ w ∈ Γ, ∀ P : Bool → Prop, P (v₀ w (d₀ h)) ↔ P (v₁ w (d₁ h))

/-- Only the assertions "the answer is `b`". -/
def PreservesValues (Γ : Set W) (v₀ : W → C₀ → Bool) (d₀ : H → C₀) (v₁ : W → C₁ → Bool)
    (d₁ : H → C₁) (h : H) : Prop :=
  ∀ w ∈ Γ, ∀ b : Bool, v₀ w (d₀ h) = b ↔ v₁ w (d₁ h) = b

theorem preserves_iff (Γ : Set W) (v₀ : W → C₀ → Bool) (d₀ : H → C₀) (v₁ : W → C₁ → Bool)
    (d₁ : H → C₁) (h : H) :
    Preserves Γ v₀ d₀ v₁ d₁ h ↔ ∀ w ∈ Γ, v₀ w (d₀ h) = v₁ w (d₁ h) := by
  constructor
  · intro hp w hw
    exact (hp w hw (fun b => v₀ w (d₀ h) = b)).1 rfl
  · intro he w hw P
    rw [he w hw]

theorem preservesValues_iff (Γ : Set W) (v₀ : W → C₀ → Bool) (d₀ : H → C₀) (v₁ : W → C₁ → Bool)
    (d₁ : H → C₁) (h : H) :
    PreservesValues Γ v₀ d₀ v₁ d₁ h ↔ ∀ w ∈ Γ, v₀ w (d₀ h) = v₁ w (d₁ h) := by
  constructor
  · intro hp w hw
    exact ((hp w hw (v₀ w (d₀ h))).1 rfl).symm
  · intro he w hw b
    rw [he w hw]

/-- **Coordinated renaming preserves every assertion at every handle.** -/
theorem renaming_preserves (Γ : Set W) (v₀ : W → C₀ → Bool) (d₀ : H → C₀) (π : C₀ ≃ C₁) (h : H) :
    Preserves Γ v₀ d₀ (fun w c => v₀ w (π.symm c)) (fun h => π (d₀ h)) h := by
  rw [preserves_iff]
  intro w _
  simp

/-- With a fixed evaluation, preserving all assertions at `h` holds iff the two designata agree in every
admitted world; if admitted worlds separate candidates this forces equal designata. -/
theorem fixed_evaluation (Γ : Set W) (v : W → C₀ → Bool) (d₀ d₁ : H → C₀) (h : H)
    (hsep : ∀ c c' : C₀, (∀ w ∈ Γ, v w c = v w c') → c = c') :
    Preserves Γ v d₀ v d₁ h ↔ d₀ h = d₁ h := by
  rw [preserves_iff]
  exact ⟨fun he => hsep _ _ he, fun e w _ => by rw [e]⟩

end RR18.AsMadeContent
