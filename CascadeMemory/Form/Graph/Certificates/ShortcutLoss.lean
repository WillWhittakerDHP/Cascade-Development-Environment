import CascadeMemory.Form.Graph.Certificates.VaryingConnections

/-!
# How much a free step can shorten a route

A route uses a free step `p → q` at most once to advantage, so if `q` is within `d + 1` steps of `p`, contraction
shortens it by at most `d` steps, however long the route is.  The bound is attained on a path.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.TranslatedObservation

open Form.Graph.DirectedReach (add)

theorem reachLe_of_reachLe_add {V : Type*} {E : V → V → Prop} {p q x y : V} {n d : ℕ} (hd : ReachLe E p q (d + 1))
    (h : ReachLe (add E p q) x y n) : ReachLe E x y (n + d) := by
  obtain ⟨m, hm, h⟩ | ⟨m, k, h1, h2, hn⟩ := reachLe_add_iff.1 h
  · exact ⟨m, by omega, h⟩
  · obtain ⟨l, hl, h⟩ := hd
    exact ⟨m + l + k, by omega, (h1.trans h).trans h2⟩

theorem reachLe_of_reachLe_add_sharp :
    ReachLe Epath 1 4 (2 + 1) ∧ ReachLe (add Epath 1 4) 0 4 2 ∧ ¬ ReachLe Epath 0 4 (2 + 1) := by
  refine ⟨⟨3, le_rfl, 2, by simp [Epath], 3, by simp [Epath], 4, by simp [Epath], rfl⟩,
    contract_reachLe_counterexample.2.1, ?_⟩
  rintro ⟨m, hm, h⟩
  have := NReach_Epath h
  simp at this
  omega

end Cascade.Form.Graph.Certificates.TranslatedObservation
