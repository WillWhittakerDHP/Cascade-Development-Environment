import CascadeMemory.Family.Restriction.CoordinateRestriction

/-!
# The least family on which fixing one coordinate settles the other by correlation

If a report on the first coordinate settles the second on `Γ` and leaves it open on the product of the marginals of
`Γ`, then `Γ` has two members that differ in both coordinates (`exists_pair_of_settled`).  Two such members are
already enough (`pair_settled`), so the diagonal of two values against its product is a least comparison.
-/

set_option autoImplicit false

namespace Cascade.Family.Restriction
open Cascade.Answer

variable {P G : Type}

theorem exists_pair_of_settled {Γ : Set (P × G)} {s : P → Prop} {y : G}
    (h : Field.Determined (physicalAct Γ s) Prod.snd y)
    (h' : Field.Underdetermined (physicalAct ((Prod.fst '' Γ) ×ˢ (Prod.snd '' Γ)) s) Prod.snd) :
    ∃ a ∈ Γ, ∃ b ∈ Γ, a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  obtain ⟨⟨a, ha, hs⟩, hy⟩ := h
  have : ∃ b ∈ Γ, b.2 ≠ y := by
    by_contra! hc
    obtain ⟨_, ⟨⟨-, c, hc', e⟩, -⟩, _, ⟨⟨-, d, hd, e'⟩, -⟩, hne⟩ := h'
    exact hne (by rw [← e, ← e', hc c hc', hc d hd])
  obtain ⟨b, hb, hne⟩ := this
  exact ⟨a, ha, b, hb, fun e => hne (hy b ⟨hb, show s b.1 from e ▸ (hs : s a.1)⟩), fun e => hne (e ▸ hy a ⟨ha, hs⟩)⟩

theorem pair_settled {a b : P × G} (h : a.1 ≠ b.1) (h' : a.2 ≠ b.2) :
    Field.Determined (physicalAct {a, b} (· = a.1)) Prod.snd a.2 ∧
      Field.Underdetermined (physicalAct ((Prod.fst '' {a, b}) ×ˢ (Prod.snd '' {a, b})) (· = a.1)) Prod.snd := by
  refine ⟨⟨⟨a, by simp [physicalAct, restrict]⟩, ?_⟩, a, ?_, (a.1, b.2), ?_, h'⟩
  · rintro m ⟨rfl | rfl, e⟩
    exacts [rfl, absurd e.symm h]
  all_goals simp [physicalAct, restrict]

end Cascade.Family.Restriction
