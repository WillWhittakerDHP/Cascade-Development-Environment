import CascadeMemory.Abstraction.Bridges.EdgeCuts
import CascadeMemory.Abstraction.Bridges.RegionNerve
import CascadeMemory.Organization.Lift.RegionRoutes

/-!
# Limits of the quotient criteria for unmediated steps

Finite examples.
* Blocks: in `C2` and `C3` the members of every block are joined by routes through the whole carrier
  (`C2_C3_connected_through_carrier`), and preservation (`C2_coarse_not_bridge`) and uniqueness (`C3_not_unique`) fail.
  Uniqueness needs the block of `v` too (`C3_vblock_needed`).  A merge can make a coarse step without relating the
  merged vertices, with strongly connected blocks (`path_merge_not_adj`) or without (`chain_merge_not_adj`).
* The labelled quotient: `f u ≠ f v` cannot be dropped from `isBridge_iff_labelled`
  (`labelled_needs_distinct_blocks`), and local edge-connectivity can rise (`C6_connectivity_raised`), also between the
  ends of an edge (`C7_connectivity_raised`).
* Regions with common members as steps: `adjUnmediated_of_nerveO` needs `R u v` (`nerve_step_without_arc`), and
  `nerveO_adjUnmediated_of_adjUnmediated` needs strong regions (`nerve_mediated_by_members`) and `v` in one region only
  (`nerve_one_edge`).
-/

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation

theorem adjUnmediated_of_no_third {V : Type*} {R : V → V → Prop} {x y : V} (hxy : x ≠ y) (hR : R x y)
    (h : ∀ z, z = x ∨ z = y) : AdjUnmediated R x y :=
  ⟨hxy, hR, fun ⟨m, h1, h2, _⟩ => (h m).elim h1 h2⟩

/-! ## Blocks -/

theorem C4_coarse_eq_top : coarseGraph G4 f4 = ⊤ := by
  ext b c
  revert b c
  decide

theorem C2_C3_connected_through_carrier : Organization.Lift.Connected (Family.Fibres.fibres f2) G2.Adj ∧
    Organization.Lift.Connected (Family.Fibres.fibres f3) G3.Adj := by
  simp only [Organization.Lift.RegionRoutes.connected_fibres_iff]
  constructor <;> intro u v h
  · have : ∀ u v, f2 u = f2 v → u = v ∨ ∃ a b, G2.Adj u a ∧ G2.Adj a b ∧ G2.Adj b v := by decide
    obtain rfl | ⟨a, b, h1, h2, h3⟩ := this u v h
    exacts [.refl, ((ReflTransGen.single h1).tail h2).tail h3]
  · have : ∀ u v, f3 u = f3 v → u = v ∨ ∃ a, G3.Adj u a ∧ G3.Adj a v := by decide
    obtain rfl | ⟨a, h1, h2⟩ := this u v h
    exacts [.refl, (ReflTransGen.single h1).tail h2]

theorem C3_vblock_needed : AdjUnmediated G3.Adj 1 0 ∧ BlockStrong G3.Adj f3 (f3 1) ∧
    ¬ BlockStrong G3.Adj f3 (f3 0) ∧ ¬ UniqueCrossing G3.Adj f3 1 0 :=
  ⟨(adjUnmediated_iff_isBridge _ _ _).2 ⟨by decide, Sym2.eq_swap ▸ C3_fine_bridge⟩,
    blockStrong_of_complete (by decide), C3_block0_disconnected, by decide⟩

theorem path_merge_not_adj : (∀ b, BlockStrong pathG.Adj f1 b) ∧ UniqueCrossing pathG.Adj f1 0 1 ∧
    AdjUnmediated (Coarse pathG.Adj f1) (f1 0) (f1 2) ∧ ¬ pathG.Adj 0 2 :=
  ⟨fun b => blockStrong_of_complete (by revert b; decide), by decide,
    adjUnmediated_of_no_third (by decide) (by decide) (by decide), by decide⟩

theorem chain_merge_not_adj : let R : Fin 3 → Fin 3 → Prop := fun a b => b.val = a.val + 1
    ¬ BlockStrong R f1 (f1 2) ∧ UniqueCrossing R f1 0 1 ∧ AdjUnmediated R 0 1 ∧
      AdjUnmediated (Coarse R f1) (f1 0) (f1 2) ∧ ¬ R 0 2 := by
  intro R
  refine ⟨fun h => not_rtg_of_closed (· = 2) rfl (by decide) ?_ (h 2 1 rfl rfl), by decide, ?_,
    adjUnmediated_of_no_third (by decide) (by decide) (by decide), by decide⟩
  · rintro a b rfl ⟨h, _⟩
    have : b.val = 3 := h
    omega
  · exact adjUnmediated_iff_leavingArcs.2 ⟨{0}, by ext ⟨a, b⟩; simp [leavingArcs, R]; omega⟩

/-! ## The labelled quotient -/

theorem labelled_needs_distinct_blocks : let G : SimpleGraph (Fin 2) := ⊤; let f : Fin 2 → Unit := fun _ => ()
    (∀ b, BlockStrong G.Adj f b) ∧ G.IsBridge s(0, 1) ∧ ReflTransGen (LabStep G f s(0, 1)) (f 0) (f 1) :=
  ⟨fun _ => blockStrong_of_complete fun p q _ _ => by revert p q; decide, ((adjUnmediated_iff_isBridge _ _ _).1
    (adjUnmediated_of_no_third (by decide) (by decide) (by decide))).2, .refl⟩

/-- Edges 0—1, 1—2, 1—3, 2—3. -/
def G6 : SimpleGraph (Fin 4) :=
  finGraph {(0, 1), (1, 0), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)} (by decide) (by decide)

instance : DecidableRel G6.Adj := fun a b => by unfold G6; infer_instance

/-- `G6` with the edge 0—3. -/
def G7 : SimpleGraph (Fin 4) :=
  finGraph {(0, 1), (1, 0), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2), (0, 3), (3, 0)}
  (by decide) (by decide)

instance : DecidableRel G7.Adj := fun a b => by unfold G7; infer_instance

/-- Blocks `{0,1,2}`, `{3}`. -/
def f6 : Fin 4 → Fin 2 := fun i => if i = 3 then 1 else 0

theorem C6_blocks : ∀ b, BlockStrong G6.Adj f6 b ∧ BlockStrong G7.Adj f6 b := by
  have h : ∀ b p q, f6 p = b → f6 q = b → p = q ∨ ∃ a, f6 a = b ∧ (p = a ∨ G6.Adj p a) ∧ G6.Adj a q := by decide
  have h6 : ∀ b, BlockStrong G6.Adj f6 b := by
    intro b p q hp hq
    obtain rfl | ⟨a, ha, rfl | h1, h2⟩ := h b p q hp hq
    exacts [.refl, .single ⟨h2, hp, hq⟩, .tail (.single ⟨h1, hp, ha⟩) ⟨h2, ha, hq⟩]
  have hle : ∀ p q, G6.Adj p q → G7.Adj p q := by decide
  exact fun b => ⟨h6 b, fun p q hp hq =>
    ReflTransGen.mono (fun _ _ h => ⟨hle _ _ h.1, h.2⟩) _ _ (h6 b p q hp hq)⟩

theorem C6_connectivity_raised : ¬ G6.IsEdgeReachable 2 0 3 ∧ LabEdgeReachable G6 f6 2 (f6 0) (f6 3) := by
  refine ⟨fun h => absurd (h.le_degree (by decide)) (by
    rw [show G6.degree 0 = 1 by decide]; decide), labEdgeReachable_of_crossings {s(1, 3), s(2, 3)} ?_ ?_⟩
  · rintro e (rfl | rfl)
    exacts [⟨1, 3, rfl, by decide⟩, ⟨2, 3, rfl, by decide⟩]
  · rw [Set.encard_pair (by decide)]

theorem C7_connectivity_raised : G7.Adj 0 3 ∧ ¬ G7.IsEdgeReachable 3 0 3 ∧
    LabEdgeReachable G7 f6 3 (f6 0) (f6 3) := by
  refine ⟨by decide, fun h => absurd (h.le_degree (by decide)) (by
    rw [show G7.degree 0 = 2 by decide]; decide), labEdgeReachable_of_crossings {s(0, 3), s(1, 3), s(2, 3)} ?_ ?_⟩
  · rintro e (rfl | rfl | rfl)
    exacts [⟨0, 3, rfl, by decide⟩, ⟨1, 3, rfl, by decide⟩, ⟨2, 3, rfl, by decide⟩]
  · rw [Set.encard_insert_of_notMem (by decide), Set.encard_pair (by decide)]; rfl

/-! ## Common membership as a step -/

theorem nerve_step_without_arc : let R : Fin 2 → Fin 2 → Prop := fun _ _ => False
    let ρ : Fin 2 → Fin 2 → Prop := fun _ _ => True
    AdjUnmediated (NerveO R ρ) 0 1 ∧ UniqueCrossingO R ρ 0 1 0 1 ∧ ∀ u v, ¬ R u v :=
  ⟨adjUnmediated_of_no_third (by decide) ⟨by decide, 0, 0, trivial, trivial, .inl rfl⟩ (by decide),
    fun _ _ h => h.elim, fun _ _ h => h⟩

theorem not_adjUnmediated_of_steps {β : Type*} {S : β → β → Prop} {a b c : β} (hc : c ≠ a ∧ c ≠ b) (h1 : S a c)
    (h2 : S c b) : ¬ AdjUnmediated S a b :=
  fun h => h.2.2 (mediated_iff_exists.2 ⟨c, hc.1, hc.2, .single ⟨h1, hc⟩, h2⟩)

theorem nerve_mediated_by_members : let R : Fin 4 → Fin 4 → Prop := fun a b => a = 0 ∧ b = 1
    let ρ : Fin 4 → Fin 3 → Prop := fun v b => (v, b) ∈ ({(0, 0), (2, 0), (1, 1), (3, 1), (2, 2), (3, 2)} : Finset _)
    AdjUnmediated R 0 1 ∧ UniqueCrossingO R ρ 0 1 0 1 ∧ (∀ b, ρ 0 b → b = 0) ∧ (∀ b, ρ 1 b → b = 1) ∧
      AdjUnmediated (CoarseO R ρ) 0 1 ∧ ¬ AdjUnmediated (NerveO R ρ) 0 1 := by
  intro R ρ
  refine ⟨adjUnmediated_iff_leavingArcs.2 ⟨{0}, by ext ⟨a, b⟩; simp [leavingArcs, R]; omega⟩,
    fun _ _ h _ _ => h, by decide, by decide, ?_,
    not_adjUnmediated_of_steps (c := 2) (by decide) (by decide) (by decide)⟩
  refine adjUnmediated_iff_leavingArcs.2 ⟨{0}, Set.ext fun ⟨a, b⟩ => ?_⟩
  simp only [leavingArcs, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  revert a b; decide

theorem nerve_one_edge : let R := (⊤ : SimpleGraph (Fin 2)).Adj
    let ρ : Fin 2 → Fin 3 → Prop := fun v b => v = 0 ↔ b = 0
    AdjUnmediated R 0 1 ∧ UniqueCrossingO R ρ 0 1 0 1 ∧ (∀ w, ∃ b, ρ w b) ∧ (∀ b, RegionStrong R ρ b) ∧
      (∀ b, ρ 0 b → b = 0) ∧ AdjUnmediated (CoarseO R ρ) 0 1 ∧ ¬ AdjUnmediated (NerveO R ρ) 0 1 := by
  intro R ρ
  refine ⟨adjUnmediated_of_no_third (by decide) (by decide) (by decide), by unfold UniqueCrossingO; decide, by decide,
    fun b => regionStrong_of_complete (by revert b; decide), by decide, ?_,
    not_adjUnmediated_of_steps (c := 2) (by decide) (by decide) (by decide)⟩
  refine adjUnmediated_iff_leavingArcs.2 ⟨{0, 2}, Set.ext fun ⟨a, b⟩ => ?_⟩
  simp only [leavingArcs, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_insert_iff, Prod.mk.injEq]
  revert a b; decide

end Cascade.Abstraction.Bridges
