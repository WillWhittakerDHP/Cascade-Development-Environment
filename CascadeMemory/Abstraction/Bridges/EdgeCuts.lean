import CascadeMemory.Abstraction.Bridges.LabelledQuotient
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Cuts and edge-connectivity of a quotient that keeps its crossings

A step is unmediated iff it is the whole of some cut (`adjUnmediated_iff_leavingArcs`).  When every block is strongly
connected, the cuts that split no block are those pulled back from the quotient (`leavingArcs_cross_iff`).
Contraction never lowers local edge-connectivity (`labEdgeReachable_of_isEdgeReachable`);
`Examples.HypothesisLimits` shows that it can raise it, even with connected blocks.
-/

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation

variable {V β : Type*}

/-- The cut of `S`: the arcs of `R` that leave `S`.  For a simple graph each edge between `S` and its complement
occurs once.  The cut of `f ⁻¹' T` is the cut of `T` in the labelled quotient, one labelled crossing for each fine
arc. -/
def leavingArcs (R : V → V → Prop) (S : Set V) : Set (V × V) := {e | R e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S}

theorem adjUnmediated_iff_leavingArcs {R : V → V → Prop} {u v : V} :
    AdjUnmediated R u v ↔ ∃ S, leavingArcs R S = {(u, v)} := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  constructor
  · rintro ⟨_, hR, h⟩
    refine ⟨{w | ReflTransGen (DelArc R u v) u w}, Set.ext fun ⟨p, q⟩ => ⟨fun ⟨hpq, hp, hq⟩ => ?_, ?_⟩⟩
    · by_contra hne
      exact hq (hp.tail ⟨hpq, fun ⟨h1, h2⟩ => hne (by simp_all)⟩)
    · rintro ⟨⟩
      exact ⟨hR, .refl, h⟩
  · rintro ⟨S, hS⟩
    obtain ⟨hR, hu, hv⟩ : (u, v) ∈ leavingArcs R S := hS ▸ rfl
    refine ⟨fun h => hv (h ▸ hu), hR, not_rtg_of_closed (· ∈ S) hu hv fun a b ha hab => ?_⟩
    by_contra hb
    have : (a, b) ∈ leavingArcs R S := ⟨hab.1, ha, hb⟩
    rw [hS] at this
    exact hab.2 (Prod.ext_iff.1 this)

theorem leavingArcs_preimage_cross (R : V → V → Prop) (f : V → β) (T : Set β) :
    ∀ e ∈ leavingArcs R (f ⁻¹' T), f e.1 ≠ f e.2 :=
  fun _ h he => h.2.2 (show _ ∈ T from he ▸ h.2.1)

theorem leavingArcs_cross_iff {R : V → V → Prop} {f : V → β} (hall : ∀ b, BlockStrong R f b) (S : Set V) :
    (∀ e ∈ leavingArcs R S, f e.1 ≠ f e.2) ↔ ∃ T, f ⁻¹' T = S := by
  constructor
  · refine fun h => ⟨f '' S, Set.Subset.antisymm ?_ (Set.subset_preimage_image f S)⟩
    rintro q ⟨p, hp, hpq⟩
    by_contra hq
    refine not_rtg_of_closed (· ∈ S) hp hq (fun a b ha hab => ?_) (hall _ p q hpq rfl)
    by_contra hb
    exact h (a, b) ⟨hab.1, ha, hb⟩ (hab.2.1.trans hab.2.2.symm)
  · rintro ⟨T, rfl⟩
    exact leavingArcs_preimage_cross R f T

/-- `k`-edge-reachability in the labelled quotient: `b` still reaches `c` after fewer than `k` fine edges are
removed (`SimpleGraph.IsEdgeReachable` for the multigraph with one edge for each fine edge). -/
def LabEdgeReachable (G : SimpleGraph V) (f : V → β) (k : ℕ∞) (b c : β) : Prop :=
  ∀ ⦃s : Set (Sym2 V)⦄, s.encard < k → ReflTransGen (Relation.Map (G.deleteEdges s).Adj f f) b c

theorem labStep_eq_map (G : SimpleGraph V) (f : V → β) (e : Sym2 V) :
    LabStep G f e = Relation.Map (G.deleteEdges {e}).Adj f f := by
  ext b c
  simp only [LabStep, Relation.Map, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  exact exists₂_congr fun _ _ => by tauto

theorem rtg_map_of_reachable {G : SimpleGraph V} (f : V → β) {u v : V} (h : G.Reachable u v) :
    ReflTransGen (Relation.Map G.Adj f f) (f u) (f v) :=
  ReflTransGen.lift f (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) _ _ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 h)

theorem labEdgeReachable_of_isEdgeReachable {G : SimpleGraph V} (f : V → β) {k : ℕ∞} {u v : V}
    (h : G.IsEdgeReachable k u v) : LabEdgeReachable G f k (f u) (f v) :=
  fun _ hs => rtg_map_of_reachable f (h hs)

theorem isBridge_of_labelled {G : SimpleGraph V} {f : V → β} {u v : V}
    (h : ¬ ReflTransGen (LabStep G f s(u, v)) (f u) (f v)) : G.IsBridge s(u, v) :=
  SimpleGraph.isBridge_iff.2 fun hr => h (labStep_eq_map G f _ ▸ rtg_map_of_reachable f hr)

theorem labEdgeReachable_of_crossings {G : SimpleGraph V} {f : V → β} {k : ℕ∞} {b c : β} (F : Set (Sym2 V))
    (hF : ∀ e ∈ F, ∃ p q, e = s(p, q) ∧ G.Adj p q ∧ f p = b ∧ f q = c) (hk : k ≤ F.encard) :
    LabEdgeReachable G f k b c := by
  intro s hs
  obtain ⟨e, he, hes⟩ := Set.not_subset.1 fun h => (hs.trans_le hk).not_ge (Set.encard_le_encard h)
  obtain ⟨p, q, rfl, hpq, hp, hq⟩ := hF e he
  exact .single ⟨p, q, SimpleGraph.deleteEdges_adj.2 ⟨hpq, hes⟩, hp, hq⟩

end Cascade.Abstraction.Bridges
