import CascadeMemory.Form.Splits.RivalRoots

/-!
# Both gates at one cut

A partial verdict is both a conjunction and a disjunction along one cut iff each state of the first side either
has one verdict at all its admitted configurations, or meets only states of the second side at which the verdict is
constant (`andRoot_and_orRoot_iff`).  So the first side falls into three classes: fail, pass, and leave the verdict to
the other side.  With a verdict-changing flip on each side all three occur (`RelativeSplit.three_values_of_and1_or1`).

The condition left to the second side depends on the gate.  In the ternary example the conjunction leaves it an
exclusive or, which has neither gate, and the disjunction leaves it a conjunction (`RelativeSplit.Ternary.children`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits

namespace RivalRoots

theorem andRoot_and_orRoot_iff {Ω U V : Type*} {π₁ : Ω → U} {π₂ : Ω → V} {Γ : Set Ω} {T : Ω → Bool} :
    AndRoot π₁ π₂ Γ T ∧ OrRoot π₁ π₂ Γ T ↔
      ∀ u, (∃ b, ∀ y ∈ Γ, π₁ y = u → T y = b) ∨
        ∀ y ∈ Γ, π₁ y = u → ∀ z ∈ Γ, π₂ z = π₂ y → T z = T y := by
  constructor
  · rintro ⟨⟨f, g, hf⟩, p, q, hp⟩ u
    cases hu : f u
    · exact .inl ⟨false, fun y hy e => by simp [hf y hy, e, hu]⟩
    cases hu' : p u
    swap
    · exact .inl ⟨true, fun y hy e => by simp [hp y hy, e, hu']⟩
    refine .inr fun y hy e z hz e' => ?_
    have h1 := hf y hy
    have h2 := hp y hy
    have h3 := hf z hz
    have h4 := hp z hz
    rw [e, hu] at h1
    rw [e, hu'] at h2
    rw [e'] at h3 h4
    cases h : T y <;> simp_all
  · intro h
    rw [andRoot_iff_hull, orRoot_iff_hull]
    constructor <;> rintro x hx ⟨⟨y, ⟨hy, hyT⟩, e⟩, z, ⟨hz, hzT⟩, e'⟩ <;> rcases h (π₁ x) with ⟨b, hb⟩ | h'
    · rw [hb x hx rfl, ← hb y hy e, hyT]
    · rw [← h' x hx rfl z hz e', hzT]
    · rw [hb x hx rfl, ← hb y hy e, hyT]
    · rw [← h' x hx rfl z hz e', hzT]

end RivalRoots

theorem RelativeSplit.Ternary.children :
    (∀ (L : Fin 3 → Bool) (g : Bool → Bool → Bool), (∀ x ∈ Γ3, Q3 x = (L x.1 && g x.2.1 x.2.2)) → g = xor) ∧
      (∀ (P : Fin 3 → Bool) (q : Bool → Bool → Bool), (∀ x ∈ Γ3, Q3 x = (P x.1 || q x.2.1 x.2.2)) →
        q = fun y z => !y && z) ∧
      ∀ a b : Bool → Bool, (¬ ∀ y z, xor y z = (a y && b z)) ∧ (¬ ∀ y z, xor y z = (a y || b z)) ∧
        ¬ ∀ y z, (!y && z) = (a y || b z) := by
  refine ⟨fun L g h => ?_, fun P q h => ?_, by decide⟩
  · have h1 := h (0, false, false) (by unfold Γ3; decide)
    have h2 := h (0, false, true) (by unfold Γ3; decide)
    have h3 := h (0, true, true) (by unfold Γ3; decide)
    have h4 := h (1, true, false) (by unfold Γ3; decide)
    funext y z
    cases y <;> cases z <;> simp_all [Q3, L3, g3]
  · have h1 := h (0, false, false) (by unfold Γ3; decide)
    have h2 := h (0, false, true) (by unfold Γ3; decide)
    have h3 := h (0, true, true) (by unfold Γ3; decide)
    have h4 := h (2, true, false) (by unfold Γ3; decide)
    funext y z
    cases y <;> cases z <;> simp_all [Q3, L3, g3]

end Cascade.Form.Splits
