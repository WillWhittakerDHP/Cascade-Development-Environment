import CascadeMemory.Correspondence.Harel.Configurations.Events

/-!
# Projected firing cases against projected successors

On the `A`-image `{C}` the singleton lifts `(C, E)` and `(C, G)` attain the empty and the full bound of
`fired_bracketed`. On both, the image of the original firing cases differs from the image of the cases advanced by
`stepβ`. On statuses the projected firing cases also differ from the successors and do not follow the result field.
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Harel.Configurations

open Cascade.Family

theorem singleton_lift_images :
    (viewA '' {(.C, .E)} = {.C} ∧ viewA '' restrict {(.C, .E)} fired = ∅ ∧
        viewA '' ((fun c => (stepβ c).1) '' {(.C, .E)}) = {.C}) ∧
      viewA '' {(.C, .G)} = {.C} ∧ viewA '' restrict {(.C, .G)} fired = {.C} ∧
        viewA '' ((fun c => (stepβ c).1) '' {(.C, .G)}) = {.B} := by
  have h₀ : restrict {(.C, .E)} fired = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨h, k⟩ => absurd (h ▸ k) (by decide)
  have h₁ : restrict {(.C, .G)} fired = {(.C, .G)} :=
    Set.Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h, h ▸ rfl⟩
  simp [h₀, h₁, viewA, stepβ]

theorem status_images :
    (Prod.fst '' restrict {((.C, .G), true)} firedS = {(.C, .G)} ∧
        (fun s => (stepS s).1) '' {((.C, .G), true)} = {(.B, .G)} ∧
        Answer.Field {((.C, .G), true)} afterBS = {true}) ∧
      Prod.fst '' restrict {((.B, .E), true)} firedS = ∅ ∧
        (fun s => (stepS s).1) '' {((.B, .E), true)} = {(.B, .E)} ∧
        Answer.Field {((.B, .E), true)} afterBS = {true} := by
  have h₀ : restrict {((.B, .E), true)} firedS = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨h, k⟩ => absurd (h ▸ k) (by decide)
  have h₁ : restrict {((.C, .G), true)} firedS = {((.C, .G), true)} :=
    Set.Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h, h ▸ rfl⟩
  simp [h₀, h₁, Answer.Field, afterBS, stepS, stepβ, inB]

end Cascade.Correspondence.Harel.Configurations
