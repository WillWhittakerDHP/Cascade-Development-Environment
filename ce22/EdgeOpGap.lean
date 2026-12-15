import Combined.Op

/-! # CE-22 — `Ops.EdgeOp`'s contract is too weak to drive the request bridge

`Ops.EdgeOp.preserves` asks an edge operation to preserve `Ops.LinkQ`: *some* walk from *some*
source blob to *some* target blob.  The request bridges (`Ops.linkSem_iff_route`,
`Combined.linkSem_iff_routeG`) need more: preservation of walks **for each pair of endpoint
blobs and each length** (`Reduce.gwalk_cone_iff`, `Combined.gwalk_tcone_iff`), because the route
is evaluated from the region of the actual referent `b`, not from the union of candidate regions.

Countermodel: sources `{0, 1}`, target `{2}`, bound 1.  Deleting `0 → 2` from `[0 → 2, 1 → 2]`
preserves `LinkQ` in every interpretation, but loses the walk `0 → 2`.  So the existing interface
cannot be the parameter of a shared view kit as it stands; a kit needs the pointwise contract
(`CE22.Kit.Faithful`).
-/

namespace CE22.Gap
open Cascade Prep Reduce Ops Combined

def f3 (i : Nat) (h : i < 3 := by decide) : Fin 3 := ⟨i, h⟩

theorem linkQ_kept (W : World) :
    LinkQ W 3 1 [f3 0, f3 1] [f3 2] [ge 1 2] ↔ LinkQ W 3 1 [f3 0, f3 1] [f3 2] [ge 0 2, ge 1 2] := by
  have h1 : LinkQ W 3 1 [f3 0, f3 1] [f3 2] [ge 1 2] :=
    ⟨f3 1, by simp, f3 2, by simp, 1, le_refl _, le_refl _,
      GWalk.cons (ge 1 2) (by simp) rfl rfl trivial (GWalk.nil _)⟩
  have h2 : LinkQ W 3 1 [f3 0, f3 1] [f3 2] [ge 0 2, ge 1 2] :=
    ⟨f3 1, by simp, f3 2, by simp, 1, le_refl _, le_refl _,
      GWalk.cons (ge 1 2) (by simp) rfl rfl trivial (GWalk.nil _)⟩
  exact ⟨fun _ => h2, fun _ => h1⟩

theorem pointwise_lost (W : World) :
    ¬ (GWalk W 3 [ge 1 2] 1 (f3 0) (f3 2) ↔ GWalk W 3 [ge 0 2, ge 1 2] 1 (f3 0) (f3 2)) := by
  intro h
  have hr : GWalk W 3 [ge 0 2, ge 1 2] 1 (f3 0) (f3 2) :=
    GWalk.cons (ge 0 2) (by simp) rfl rfl trivial (GWalk.nil _)
  cases h.mpr hr with
  | cons e he hs _ _ _ =>
    simp only [List.mem_singleton] at he
    subst he
    simp [ge, f3] at hs

/-- **`LinkQ`-preservation does not imply pointwise walk preservation.** -/
theorem linkQ_not_pointwise :
    ∃ es es' : List GEdge, (∀ W, LinkQ W 3 1 [f3 0, f3 1] [f3 2] es' ↔ LinkQ W 3 1 [f3 0, f3 1] [f3 2] es) ∧
      ∀ W, ¬ (GWalk W 3 es' 1 (f3 0) (f3 2) ↔ GWalk W 3 es 1 (f3 0) (f3 2)) :=
  ⟨[ge 0 2, ge 1 2], [ge 1 2], linkQ_kept, pointwise_lost⟩

end CE22.Gap
