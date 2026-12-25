import Mathlib

/-!
# Conductors in series, and the bare junction

Two-terminal laws relate the port state (value, flow) at one end to that at the other and compose over the shared port
state.  Two conductors in series are a conductor when their conductances do not cancel (`conductor_comp`).  Conductors
of opposite nonzero conductances compose to equality of port states, the bare junction (`conductor_comp_neg`), where the
flow is no function of the two values (`bare_junction_not_function`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Relation

variable {K : Type*} [Field K] {g h : K}

/-- A conductor between the port states `p` and `q`: one flow passes, `g` times the drop in value. -/
def conductor (g : K) (p q : K × K) : Prop := p.2 = q.2 ∧ p.2 = g * (p.1 - q.1)

theorem conductor_comp (hgh : g + h ≠ 0) : Comp (conductor g) (conductor h) = conductor (g * h / (g + h)) := by
  ext ⟨v, i⟩ ⟨w, j⟩
  simp only [Comp, conductor, Prod.exists]
  constructor
  · rintro ⟨u, _, ⟨rfl, h1⟩, rfl, h2⟩
    refine ⟨rfl, ?_⟩
    field_simp
    linear_combination h * h1 + g * h2
  · rintro ⟨rfl, h1⟩
    field_simp at h1
    refine ⟨(g * v + h * w) / (g + h), i, ⟨rfl, ?_⟩, rfl, ?_⟩ <;> field_simp <;> linear_combination h1

theorem conductor_comp_neg (hg : g ≠ 0) : Comp (conductor g) (conductor (-g)) = Eq := by
  ext ⟨v, i⟩ ⟨w, j⟩
  simp only [Comp, conductor, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨u, _, ⟨rfl, h1⟩, rfl, h2⟩
    exact ⟨mul_left_cancel₀ hg (by linear_combination h2 - h1), rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨v - i / g, i, ⟨rfl, ?_⟩, rfl, ?_⟩ <;> field_simp <;> ring

theorem bare_junction_not_function {V I : Type*} [Nonempty V] [Nontrivial I] :
    ¬ ∃ F : V → V → I, ∀ p q : V × I, p = q → p.2 = F p.1 q.1 := by
  rintro ⟨F, hF⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  obtain ⟨v⟩ := ‹Nonempty V›
  exact hij ((hF (v, i) _ rfl).trans (hF (v, j) _ rfl).symm)

end Cascade.Assembly.Ports
