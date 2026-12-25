import Form.Pres

/-!
# What the top transfer needs of its structure

`Form.Pres.ans_top` assumes `P.Completes G`.  Two conditions on the connections of `G` suffice
(`EdgeHomomorphism.ans_top_of_edgeOK`): each endpoint is unowned or owned by a holder, and each connection is licensed
between the owners of its endpoints.  The leaves of `G`, the presence of settled referents, the known connections and
the point clause of ownership play no part.

A completion has the two conditions because of three of its fields: connections run between leaves, leaves are owned by
holders, and connections are licensed.  None of the three can be dropped while the other fields stay:

* licensing: `Witnesses.Unlicensed`, an unlicensed connection between two points;
* ownership by holders: `Witnesses.NonHolderOwner`, a loop on a leaf owned by a closed whole;
* connections between leaves: `Witnesses.OffLeafEdge`, the same loop on a vertex that is not a leaf.  Here too the
  endpoint has an owner that is not a holder.

The conditions are sufficient, not necessary.  When they fail, routes can still transfer along another map
(`NonNecessity.Examples.UnlicensedConnection`, `EdgeHomomorphism.Examples.HomomorphismNotToTop`) or because there are
none (`EdgeHomomorphism.Examples.VacuousTransfer`).
-/

namespace Cascade.Form.Pres.TopTransfer.EdgeConditions
open _root_.Form

/-! ## Licensing cannot be dropped: an unlicensed connection between two points -/

namespace Witnesses.Unlicensed
/-- Points 1 and 2; the boundary of 1 is closed and nothing authorizes crossing it. -/
def P : Pres := ⟨[1, 2], [], [], [1], [], [], [], []⟩
def G : Comp := ⟨[1, 2], some, [(1, 2)]⟩

theorem edges : ∀ e ∈ Unlicensed.G.E, e.1 ∈ Unlicensed.G.leaves ∧ e.2 ∈ Unlicensed.G.leaves := by decide
theorem own : ∀ a ∈ Unlicensed.G.leaves, ∀ o, Unlicensed.G.owner a = some o →
    P.isHolder o = true ∧ (P.isPoint o = true → a = o) := by
  intro a ha o ho
  simp only [Unlicensed.G, Option.some.injEq] at ha ho; subst ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ Unlicensed.G.leaves, P.den Unlicensed.G x a := by
  intro x hx _
  exact ⟨x, by simpa [Unlicensed.G, P] using hx, x, rfl, P.self_mem_ups x⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ Unlicensed.G.E,
    P.den Unlicensed.G e.1 f.1 ∧ P.den Unlicensed.G e.2 f.2 := by
  simp [P]
theorem not_lic : ¬ ∀ e ∈ Unlicensed.G.E, P.lic (Unlicensed.G.owner e.1) (Unlicensed.G.owner e.2) = true := by decide

theorem ans : P.Ans Unlicensed.G [1] [2] 1 :=
  ⟨1, 2, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨2, by simp, 2, rfl, P.self_mem_ups 2⟩,
    le_rfl, le_rfl, .cons (by simp [Unlicensed.G]) (.nil 2)⟩
theorem not_ans_top : ¬ P.Ans P.top [1] [2] 1 := by
  rw [P.ans_top_iff]; decide
end Witnesses.Unlicensed

/-! ## Ownership by holders cannot be dropped: a connection on a leaf owned by a closed whole -/

namespace Witnesses.NonHolderOwner
/-- Closed whole 1 with point parts 2 and 3, both boundaries closed, every connection among the
parts excluded. -/
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [2, 3], [], [],  [],
  [(2, 2), (2, 3), (3, 2), (3, 3)]⟩
/-- A loop on a leaf owned by the closed whole 1 (not a holder). -/
def G : Comp := ⟨[1, 2, 3], some, [(1, 1)]⟩

theorem edges : ∀ e ∈ NonHolderOwner.G.E, e.1 ∈ NonHolderOwner.G.leaves ∧ e.2 ∈ NonHolderOwner.G.leaves := by decide
theorem lic : ∀ e ∈ NonHolderOwner.G.E, P.lic (NonHolderOwner.G.owner e.1) (NonHolderOwner.G.owner e.2) = true := by
  decide
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ NonHolderOwner.G.leaves, P.den NonHolderOwner.G x a := by
  intro x hx _
  exact ⟨x, by simpa [NonHolderOwner.G, P] using hx, x, rfl, P.self_mem_ups x⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ NonHolderOwner.G.E,
    P.den NonHolderOwner.G e.1 f.1 ∧ P.den NonHolderOwner.G e.2 f.2 := by
  simp [P]
theorem not_holder : P.isHolder 1 = false := by decide

theorem ans : P.Ans NonHolderOwner.G [1] [1] 1 :=
  ⟨1, 1, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩,
    le_rfl, le_rfl, .cons (by simp [NonHolderOwner.G]) (.nil 1)⟩
theorem not_ans_top : ¬ P.Ans P.top [1] [1] 1 := by
  rw [P.ans_top_iff]; decide
end Witnesses.NonHolderOwner

/-! ## Connections must run between leaves: the same loop on a vertex that is not a leaf -/

namespace Witnesses.OffLeafEdge
open NonHolderOwner (P)
/-- Leaves 2 and 3 own themselves; the loop sits on 1, which is not a leaf. -/
def G : Comp := ⟨[2, 3], some, [(1, 1)]⟩

theorem own : ∀ a ∈ OffLeafEdge.G.leaves, ∀ o, OffLeafEdge.G.owner a = some o →
    P.isHolder o = true ∧ (P.isPoint o = true → a = o) := by
  intro a ha o ho
  simp only [OffLeafEdge.G, Option.some.injEq] at ha ho; subst ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide
theorem lic : ∀ e ∈ OffLeafEdge.G.E, P.lic (OffLeafEdge.G.owner e.1) (OffLeafEdge.G.owner e.2) = true := by decide
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ OffLeafEdge.G.leaves, P.den OffLeafEdge.G x a := by
  intro x hx _
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨2, by simp [OffLeafEdge.G], 2, rfl, by decide⟩
  · exact ⟨2, by simp [OffLeafEdge.G], 2, rfl, by decide⟩
  · exact ⟨3, by simp [OffLeafEdge.G], 3, rfl, by decide⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ OffLeafEdge.G.E,
    P.den OffLeafEdge.G e.1 f.1 ∧ P.den OffLeafEdge.G e.2 f.2 := by
  simp [P]
theorem not_edges : ¬ ∀ e ∈ OffLeafEdge.G.E, e.1 ∈ OffLeafEdge.G.leaves ∧ e.2 ∈ OffLeafEdge.G.leaves := by decide

theorem ans : P.Ans OffLeafEdge.G [1] [1] 1 :=
  ⟨1, 1, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩,
    le_rfl, le_rfl, .cons (by simp [OffLeafEdge.G]) (.nil 1)⟩
/- The top has no such route, by `NonHolderOwner.not_ans_top`: the presentation and the question are the same. -/
end Witnesses.OffLeafEdge

end Cascade.Form.Pres.TopTransfer.EdgeConditions
