import Form.Pres

/-!
# CT-03 — what the top transfer needs of its structure

`Form.Pres.ans_top` takes `P.Completes G`.  Its proof uses only conditions on the
connections of `G`: each endpoint is unowned or owned by a holder, and each connection is
licensed between the owners of its endpoints.  `G.leaves`, `pres`, `kn` and the point clause of
`own` play no part.  None of the three remaining `Completes`-shaped conditions (edges, the
holder clause of own, lic) can be dropped while the other fields stay: witnesses below.  They are
sufficient, not necessary: the transfer can hold through another map, or vacuously, when they fail
(CT-03 critic-1 `UnlicW`, `NonHolderW`; formalizer-1 `HomNotToTop`, `Vacuous`).  EdgesW shows the
same phenomenon as OwnW (a non-holder owner on an endpoint), placed off the leaves.
-/

namespace Research.CT03
open Form

/-- **The top transfer for any structure whose connections are licensed between holders or
unowned endpoints.** -/
theorem ans_top_of_edgeOK (P : Pres) {G : Comp}
    (hown : ∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ o, G.owner a = some o → P.isHolder o = true)
    (hlic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true)
    {S T : List Nat} {ℓ : Nat} (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ := by
  let L := G.E.flatMap (fun e => [e.1, e.2])
  have hL : ∀ e ∈ G.E, e.1 ∈ L ∧ e.2 ∈ L := fun e he =>
    ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩
  have hok : ∀ a ∈ L, ∀ o, G.owner a = some o → P.isHolder o = true := by
    intro a ha o ho
    obtain ⟨e, he, hae⟩ := List.mem_flatMap.1 ha
    exact hown e he a hae o ho
  have spec : ∀ a ∈ L, P.toTop G a ∈ P.topLeaves ∧ P.topOwner (P.toTop G a) = G.owner a := by
    intro a ha
    unfold Pres.toTop
    cases ho : G.owner a with
    | none =>
      simp only [Pres.topLeaves, List.mem_append, List.mem_singleton, or_true, true_and,
        Pres.topOwner]
      simp [P.hub_not_holder]
    | some o =>
      have hm : o ∈ P.holders := (P.mem_holders).2 (hok a ha o ho)
      exact ⟨List.mem_append_left _ hm, by simp [Pres.topOwner, hm]⟩
  have den : ∀ a ∈ L, ∀ x, P.den G x a → P.den P.top x (P.toTop G a) := by
    rintro a ha x ⟨o, ho, hx⟩
    refine ⟨o, ?_, hx⟩
    have h1 : P.toTop G a = o := by simp [Pres.toTop, ho]
    have h2 := (spec a ha).2
    rw [h1] at h2
    rw [h1]; exact h2.trans ho
  unfold Pres.Ans at h ⊢
  rw [RouteP.restrict hL] at h
  refine RouteP.map (P.toTop G) (fun e he => ?_) ?_ ?_ h
  · obtain ⟨l1, o1⟩ := spec e.1 (hL e he).1
    obtain ⟨l2, o2⟩ := spec e.2 (hL e he).2
    exact (P.mem_topE).2 ⟨l1, l2, by rw [o1, o2]; exact hlic e he⟩
  · rintro a ⟨⟨x, hx, hd⟩, ha⟩; exact ⟨x, hx, den a ha x hd⟩
  · rintro c ⟨⟨y, hy, hd⟩, hc⟩; exact ⟨y, hy, den c hc y hd⟩

/-- `Form.Pres.ans_top` is the instance for completions: it uses edges, the holder clause of own,
and lic, nothing else. -/
example (P : Pres) {G : Comp} (hG : P.Completes G) {S T : List Nat} {ℓ : Nat}
    (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ :=
  ans_top_of_edgeOK P
    (fun e he a ha o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (hG.own _ (hG.edges e he).1 o ho).1
      · exact (hG.own _ (hG.edges e he).2 o ho).1)
    hG.lic h

/-! ## lic cannot be dropped: an unlicensed connection between two points -/

namespace LicW
/-- Points 1 and 2; the boundary of 1 is closed and nothing authorizes crossing it. -/
def P : Pres := ⟨[1, 2], [], [], [1], [], [], [], []⟩
def G : Comp := ⟨[1, 2], some, [(1, 2)]⟩

theorem edges : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves := by decide
theorem own : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o →
    P.isHolder o = true ∧ (P.isPoint o = true → a = o) := by
  intro a ha o ho
  simp only [G, Option.some.injEq] at ha ho; subst ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a := by
  intro x hx _
  exact ⟨x, by simpa [G, P] using hx, x, rfl, P.self_mem_ups x⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by
  simp [P]
theorem not_lic : ¬ ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide

theorem ans : P.Ans G [1] [2] 1 :=
  ⟨1, 2, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨2, by simp, 2, rfl, P.self_mem_ups 2⟩,
    le_rfl, le_rfl, .cons (by simp [G]) (.nil 2)⟩
theorem not_ans_top : ¬ P.Ans P.top [1] [2] 1 := by
  rw [P.ans_top_iff]; decide
end LicW

/-! ## The holder clause of own cannot be dropped: a connection on a leaf owned by a closed whole -/

namespace OwnW
/-- Closed whole 1 with point parts 2 and 3, both boundaries closed, every connection among the
parts excluded. -/
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [2, 3], [], [],  [],
  [(2, 2), (2, 3), (3, 2), (3, 3)]⟩
/-- A loop on a leaf owned by the closed whole 1 (not a holder). -/
def G : Comp := ⟨[1, 2, 3], some, [(1, 1)]⟩

theorem edges : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves := by decide
theorem lic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a := by
  intro x hx _
  exact ⟨x, by simpa [G, P] using hx, x, rfl, P.self_mem_ups x⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by
  simp [P]
theorem not_holder : P.isHolder 1 = false := by decide

theorem ans : P.Ans G [1] [1] 1 :=
  ⟨1, 1, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩,
    le_rfl, le_rfl, .cons (by simp [G]) (.nil 1)⟩
theorem not_ans_top : ¬ P.Ans P.top [1] [1] 1 := by
  rw [P.ans_top_iff]; decide
end OwnW

/-! ## edges cannot be dropped from the leaf-shaped form: the same loop on a non-leaf -/

namespace EdgesW
open OwnW (P)
/-- Leaves 2 and 3 own themselves; the loop sits on 1, which is not a leaf. -/
def G : Comp := ⟨[2, 3], some, [(1, 1)]⟩

theorem own : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o →
    P.isHolder o = true ∧ (P.isPoint o = true → a = o) := by
  intro a ha o ho
  simp only [G, Option.some.injEq] at ha ho; subst ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide
theorem lic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a := by
  intro x hx _
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨2, by simp [G], 2, rfl, by decide⟩
  · exact ⟨2, by simp [G], 2, rfl, by decide⟩
  · exact ⟨3, by simp [G], 3, rfl, by decide⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by
  simp [P]
theorem not_edges : ¬ ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves := by decide

theorem ans : P.Ans G [1] [1] 1 :=
  ⟨1, 1, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩,
    le_rfl, le_rfl, .cons (by simp [G]) (.nil 1)⟩
/- The top has no such route: `OwnW.not_ans_top` (same presentation, same question). -/
end EdgesW

end Research.CT03
