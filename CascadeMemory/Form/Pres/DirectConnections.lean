import Form.Pres

/-!
# Routes of length one

A route of length one between two referents is a connection from a leaf of the first to a leaf of the second.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

theorem ans_one_iff {P : Pres} {G : Comp} {x y : ℕ} :
    P.Ans G [x] [y] 1 ↔ ∃ f ∈ G.E, P.den G x f.1 ∧ P.den G y f.2 := by
  constructor
  · rintro ⟨a, c, k, ⟨_, hx, ha⟩, ⟨_, hy, hc⟩, h1, h2, w⟩
    obtain rfl : k = 1 := le_antisymm h2 h1
    cases List.mem_singleton.1 hx
    cases List.mem_singleton.1 hy
    obtain _ | ⟨e, _ | _⟩ := w
    exact ⟨_, e, ha, hc⟩
  · rintro ⟨f, hf, ha, hc⟩
    exact ⟨f.1, f.2, 1, ⟨x, by simp, ha⟩, ⟨y, by simp, hc⟩, le_rfl, le_rfl, .cons hf (.nil _)⟩

end Cascade.Form.Pres
