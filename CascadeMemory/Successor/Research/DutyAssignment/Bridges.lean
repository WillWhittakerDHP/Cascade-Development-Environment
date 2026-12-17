import Research.DutyAssignment.TwoComponents
import Research.Organized.LocalHull
import Organization.Occurrence

/-!
# Bridges from the duty-assignment library to existing results (B056)

* `factors_iff_of_exact_rule` : the statement of the release theorem
  `Organization.Occurrence.factors_iff` derived from `Duty.exact_rule_exists_iff` (take `L = univ`,
  `V = P × P`, `G = {o | Φ o}`); the `example` checks the two statements are the same.  So
  `exact_rule_exists_iff` generalizes `factors_iff` in two ways: any codomain `V`, and relative to
  existing duties `L`.  Nothing in the release is used in the proof.
* `hull2_eq_H`, `separable_iff_relLocal` : for histories `∀ i, X i` and two windows
  `u : Bool → Set ι`, the two-component hull `Duty.hull2 Γ C a b` with `a`, `b` the window
  restrictions is the local hull `RR18.LocalHull.H u (C ∩ Γ)` of card am6vc59s, and
  `Duty.separable_iff_eq` becomes `RR18.LocalHull.relLocal_iff` with `J = Bool`.
-/

set_option autoImplicit false

namespace Duty.Bridges

open Duty

/-- `Organization.Occurrence.factors_iff`, derived from `Duty.exact_rule_exists_iff`. -/
theorem factors_iff_of_exact_rule {O P : Type} (ends : O → P × P) (Φ : O → Prop) :
    (∃ φ : P × P → Prop, ∀ o, Φ o ↔ φ (ends o)) ↔ ∀ o o', ends o = ends o' → (Φ o ↔ Φ o') := by
  have h := exact_rule_exists_iff (Set.univ : Set O) {o | Φ o} ends
  constructor
  · rintro ⟨φ, hφ⟩ o o' he
    have hsep := h.1 ⟨{v | φ v}, fun o _ => hφ o⟩
    exact ⟨hsep o trivial o' trivial he, hsep o' trivial o trivial he.symm⟩
  · intro hr
    obtain ⟨A, hA⟩ := h.2 (fun o _ o' _ he ho => (hr o o' he).1 ho)
    exact ⟨fun v => v ∈ A, fun o => hA o trivial⟩

/-- The statement proved above is literally that of the release theorem. -/
example {O P : Type} (ends : O → P × P) (Φ : O → Prop) :
    ((∃ φ : P × P → Prop, ∀ o, Φ o ↔ φ (ends o)) ↔ ∀ o o', ends o = ends o' → (Φ o ↔ Φ o')) :=
  Organization.Occurrence.factors_iff ends Φ

section LocalHull

open RR18.LocalHull

variable {ι : Type} {X : ι → Type} (u : Bool → Set ι)

/-- With the two window restrictions as the components' facts, `hull2` is the local hull. -/
theorem hull2_eq_H (Γ C : Set (∀ i, X i)) :
    hull2 Γ C (proj (u false)) (proj (u true)) = H u (C ∩ Γ) := by
  ext x
  constructor
  · rintro ⟨⟨d₁, hd₁, e₁⟩, ⟨d₂, hd₂, e₂⟩⟩ j
    cases j
    · exact ⟨d₁, ⟨hd₁.2, hd₁.1⟩, (proj_eq_iff _ _ _).1 e₁.symm⟩
    · exact ⟨d₂, ⟨hd₂.2, hd₂.1⟩, (proj_eq_iff _ _ _).1 e₂.symm⟩
  · intro hx
    obtain ⟨d₁, hd₁, e₁⟩ := hx false
    obtain ⟨d₂, hd₂, e₂⟩ := hx true
    exact ⟨⟨d₁, ⟨hd₁.2, hd₁.1⟩, ((proj_eq_iff _ _ _).2 e₁).symm⟩,
      ⟨d₂, ⟨hd₂.2, hd₂.1⟩, ((proj_eq_iff _ _ _).2 e₂).symm⟩⟩

/-- Item 2's separability criterion is am6vc59s's relative presentation test for two windows. -/
theorem separable_iff_relLocal (Γ C : Set (∀ i, X i)) :
    (∃ SA SB, JointlyExact Γ C (proj (u false)) (proj (u true)) SA SB) ↔
      ∃ P : Bool → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧
        ∀ x ∈ Γ, x ∈ C ↔ ∀ j, P j x := by
  rw [separable_iff_eq, relLocal_iff, hull2_eq_H, Set.inter_comm C Γ]

end LocalHull

end Duty.Bridges
