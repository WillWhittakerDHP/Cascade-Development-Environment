import CascadeMemory.DutyAssignment.Rules.TwoComponents
import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# Separate duties and local hulls

For configurations `∀ i, X i` and two windows `u : Bool → Set ι`, the two-view hull `Form.Splits.RivalRoots.hull` along
the window restrictions is the local hull `Form.Splits.LocalHull.H u` (`hull_eq_H`), and a jointly exact pair of duties
for `C` on `Γ` exists iff `C` is, on `Γ`, a conjunction of window-local tests (`separable_iff_relLocal`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Bridges

open DutyAssignment

section LocalHull

open Form.Splits.LocalHull
open Form.Glue.Windows.JoinDependency (res)

variable {ι : Type} {X : ι → Type} (u : Bool → Set ι)

theorem hull_eq_H (D : Set (∀ i, X i)) :
    Form.Splits.RivalRoots.hull (res (u false)) (res (u true)) D = H u D := by
  ext x
  constructor
  · rintro ⟨⟨d₁, hd₁, e₁⟩, ⟨d₂, hd₂, e₂⟩⟩ j
    cases j
    · exact ⟨d₁, hd₁, (proj_eq_iff _ _ _).1 e₁.symm⟩
    · exact ⟨d₂, hd₂, (proj_eq_iff _ _ _).1 e₂.symm⟩
  · intro hx
    obtain ⟨d₁, hd₁, e₁⟩ := hx false
    obtain ⟨d₂, hd₂, e₂⟩ := hx true
    exact ⟨⟨d₁, hd₁, ((proj_eq_iff _ _ _).2 e₁).symm⟩, ⟨d₂, hd₂, ((proj_eq_iff _ _ _).2 e₂).symm⟩⟩

theorem separable_iff_relLocal (Γ C : Set (∀ i, X i)) :
    (∃ SA SB, JointlyExact Γ C (res (u false)) (res (u true)) SA SB) ↔
      ∃ P : Bool → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧
        ∀ x ∈ Γ, x ∈ C ↔ ∀ j, P j x := by
  rw [separable_iff_eq, relLocal_iff, hull_eq_H, Set.inter_comm C Γ]

end LocalHull

end Cascade.DutyAssignment.Bridges
