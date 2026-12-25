import CascadeMemory.Abstraction.Bridges.Examples.FiniteControls

/-!
# Limits of the quotient criterion for unmediated steps, and overlapping regions

1. In a partial order the unmediated steps of `<` are the covering pairs (`adjUnmediated_lt_iff_covBy`), that is, the
   arcs of the transitive reduction where there is one.
2. For the coarse edge to be a bridge, the block of `v` has to be connected too (the example `C5`).
3. Overlapping regions `ρ : V → β → Prop`:
   * an unmediated coarse step still gives an unmediated fine step if the crossing `u → v` is unique, `u ≠ v` and
     the regions cover `V` (`adjUnmediated_of_coarseO`), and need not if they do not cover it (the example `O2`);
   * an unmediated fine step can become mediated even if every region is connected and the crossing is unique
     (the example `O1`, on the path 0—1—2);
   * it stays unmediated if `u` and `v` each lie in one region only and the regions reached from that of `u` by the
     other coarse steps are strongly connected (`coarseO_adjUnmediated_of_adjUnmediated`).
-/

namespace Cascade.Abstraction.Bridges

open Relation

universe u w
variable {V : Type u} {β : Type w}

/-! ## 1. Partial orders -/

theorem adjUnmediated_lt_iff_covBy {α : Type*} [PartialOrder α] (x y : α) :
    AdjUnmediated (· < ·) x y ↔ x ⋖ y := by
  rw [AdjUnmediated, mediated_iff_exists]
  constructor
  · rintro ⟨_, hxy, hm⟩
    exact ⟨hxy, fun ⦃c⦄ hxc hcy =>
      hm ⟨c, hxc.ne', hcy.ne, .single ⟨hxc, hxc.ne', hcy.ne⟩, hcy⟩⟩
  · rintro ⟨hxy, h⟩
    refine ⟨hxy.ne, hxy, ?_⟩
    rintro ⟨c, hcx, _, hxc, hcy'⟩
    have hle : ∀ z, ReflTransGen (StepIn (· < ·) (avoid x y)) x z → x ≤ z := by
      intro z hz
      induction hz with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans h.1.le
    exact h (lt_of_le_of_ne (hle c hxc) (Ne.symm hcx)) hcy'

/-! ## 2. The block of `v` has to be connected
Edges 0—1, 0—2, 2—3; blocks {0}, {1,3}, {2}. Fine 0—1 bridge, unique crossing,
blocks {0} and {2} connected, block {1,3} (the block of `v`) disconnected, coarse triangle. -/

def G5 : SimpleGraph (Fin 4) :=
  finGraph {(0, 1), (1, 0), (0, 2), (2, 0), (2, 3), (3, 2)} (by decide) (by decide)

instance : DecidableRel G5.Adj := fun a b => by unfold G5; infer_instance

def f5 : Fin 4 → Fin 3 := fun i => if i = 0 then 0 else if i = 2 then 2 else 1

theorem C5_fine_bridge : G5.IsBridge s(0, 1) := by
  refine ((adjUnmediated_iff_isBridge _ _ _).1 ?_).2
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide,
    not_rtg_of_closed (fun z => z = 0 ∨ z = 2 ∨ z = 3) (Or.inl rfl) (by decide) ?_⟩
  have : ∀ a b : Fin 4, (a = 0 ∨ a = 2 ∨ a = 3) → DelArc G5.Adj 0 1 a b →
      (b = 0 ∨ b = 2 ∨ b = 3) := by decide
  exact this

theorem C5_unique : UniqueCrossing G5.Adj f5 0 1 := by decide

theorem C5_other_blocks : ∀ b, b ≠ f5 1 → BlockStrong G5.Adj f5 b := by
  intro b hb
  apply blockStrong_of_complete
  revert b
  decide

theorem C5_vblock_disconnected : ¬ BlockStrong G5.Adj f5 (f5 1) := by
  intro h
  refine not_rtg_of_closed (r := InBlock G5.Adj f5 1) (fun z => z = 1) rfl (by decide) ?_
    (h 1 3 (by decide) (by decide))
  have : ∀ a b : Fin 4, a = 1 → InBlock G5.Adj f5 1 a b → b = 1 := by decide
  exact this

theorem C5_coarse_not_bridge : ¬ (coarseGraph G5 f5).IsBridge s(f5 0, f5 1) := by
  intro hb
  have hA : (coarseGraph G5 f5).Adj (f5 0) (f5 1) := by decide
  have h := (adjUnmediated_iff_isBridge _ _ _).2 ⟨hA, hb⟩
  rw [adjUnmediated_iff_not_rtg_delArc] at h
  apply h.2.2
  have h1 : DelArc (coarseGraph G5 f5).Adj (f5 0) (f5 1) (f5 0) 2 := by decide
  have h2 : DelArc (coarseGraph G5 f5).Adj (f5 0) (f5 1) 2 (f5 1) := by decide
  exact (ReflTransGen.single h1).tail h2

/-! ## 3. Overlapping regions -/

instance {V β : Type*} [Fintype V] [DecidableEq β] (R : V → V → Prop) [DecidableRel R]
    (ρ : V → β → Prop) [∀ v b, Decidable (ρ v b)] : DecidableRel (CoarseO R ρ) :=
  fun b c => by unfold CoarseO; infer_instance

theorem regionStrong_of_complete {R : V → V → Prop} {ρ : V → β → Prop} {b : β}
    (h : ∀ p q, ρ p b → ρ q b → p = q ∨ R p q) : RegionStrong R ρ b := by
  intro p q hp hq
  rcases h p q hp hq with rfl | h
  · exact .refl
  · exact .single ⟨h, hp, hq⟩

/-! ### O1. With overlap an unmediated step can become mediated.
Path 0—1—2 (`pathG`). Regions: 0 = {0}, 1 = {1,2}, 2 = {1}. Every region is connected
(region 1 by the edge 1—2, which is not the edge 0—1), the only arc from region 0 into
region 1 is 0→1, and 0—1 is a bridge; yet the coarse edge 0—1 is mediated by region 2,
because the single fine edge 0—1 witnesses both coarse edges 0—1 and 0—2.  Vertex 1 lies in two regions
(`O1_v_in_two`), which `coarseO_adjUnmediated_of_adjUnmediated` excludes. -/

def ρP : Fin 3 → Fin 3 → Prop :=
  fun v b => (v, b) ∈ ({(0, 0), (1, 1), (2, 1), (1, 2)} : Finset (Fin 3 × Fin 3))

instance : ∀ v b, Decidable (ρP v b) := fun v b => by unfold ρP; infer_instance

theorem O1_regions : ∀ b, RegionStrong pathG.Adj ρP b := by
  intro b
  apply regionStrong_of_complete
  revert b
  decide

theorem O1_unique : UniqueCrossingO pathG.Adj ρP 0 1 0 1 := by
  unfold UniqueCrossingO; decide

theorem O1_cover : ∀ w, ∃ b, ρP w b := by decide

theorem O1_coarse_mediated : ¬ AdjUnmediated (CoarseO pathG.Adj ρP) 0 1 := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  rintro ⟨_, _, h⟩
  apply h
  have h1 : DelArc (CoarseO pathG.Adj ρP) 0 1 0 2 := by decide
  have h2 : DelArc (CoarseO pathG.Adj ρP) 0 1 2 1 := by decide
  exact (ReflTransGen.single h1).tail h2

theorem O1_v_in_two : ρP 1 1 ∧ ρP 1 2 := by decide

/-! ### O2. Without a cover, an unmediated coarse step does not make the fine step unmediated.
Triangle on Fin 3; regions 0 = {0}, 1 = {1}; vertex 2 in no region.  No edge of the triangle is unmediated
(`triangle_not_adjUnmediated`). -/

def ρN : Fin 3 → Fin 2 → Prop :=
  fun v b => (v, b) ∈ ({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 2))

instance : ∀ v b, Decidable (ρN v b) := fun v b => by unfold ρN; infer_instance

theorem O2_coarse_unmediated : AdjUnmediated (CoarseO (⊤ : SimpleGraph (Fin 3)).Adj ρN) 0 1 := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide, not_rtg_of_closed (fun z => z = 0) rfl (by decide) ?_⟩
  have : ∀ a b : Fin 2, a = 0 →
      DelArc (CoarseO (⊤ : SimpleGraph (Fin 3)).Adj ρN) 0 1 a b → b = 0 := by decide
  exact this

theorem O2_unique : UniqueCrossingO (⊤ : SimpleGraph (Fin 3)).Adj ρN 0 1 0 1 := by
  unfold UniqueCrossingO; decide

theorem O2_regions : ∀ b, RegionStrong (⊤ : SimpleGraph (Fin 3)).Adj ρN b := by
  intro b
  apply regionStrong_of_complete
  revert b
  decide

end Cascade.Abstraction.Bridges
