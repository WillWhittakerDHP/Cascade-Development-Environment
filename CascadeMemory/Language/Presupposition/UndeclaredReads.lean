import Mathlib.Data.Set.Basic

/-!
# Declared support does not show what a template reads

A question template is a function of the referents of the descriptions, supplied with a list of those it is said to
read.  If some description is not listed, no condition on the supplied metadata alone holds exactly when the template
reads only what is listed, even among assignments where every listed description denotes (`no_metadata_check`).
-/

set_option autoImplicit false

namespace Cascade.Language.Presupposition

theorem no_metadata_check {Meta X : Type*} [Nonempty X] (listed : Meta → Set ℕ) (i : Meta) {d : ℕ} (hd : d ∉ listed i)
    (check : Meta → Prop) : ¬ ∀ T : (ℕ → Option X) → Prop,
      check i ↔ ∀ ρ ρ', (∀ e ∈ listed i, ρ e = ρ' e ∧ ρ e ≠ none) → (T ρ ↔ T ρ') := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro h
  have := (h fun ρ => ρ d ≠ none).1 ((h fun _ => True).2 fun _ _ _ => Iff.rfl) (fun _ => some x)
    (Function.update (fun _ => some x) d none) fun e he => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem he hd)]; simp
  simp at this

end Cascade.Language.Presupposition
