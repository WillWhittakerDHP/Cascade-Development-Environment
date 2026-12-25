import CascadeMemory.Observation.ReadingVerdicts.Enclosures
import CascadeMemory.PartialClassification.Marginals.Basic

/-!
# Testing an enlargement on small sets

An enlargement `E` replaces a set of possible values by a larger one, and `Keeps E K C` says that acceptance of `C`
survives it on the sets of the class `K`.  `E` keeps both verdicts of a criterion when `Keeps` holds of it and of its
complement, which is preservation of the answer field when `S ⊆ E S` (`enlargement_preserves_iff`).

* Pairs suffice as tests for the convex hull (`keeps_convexHull_iff`), and for the product of finitely many marginals of
  nonempty sets (`keeps_prodHull_iff`, `keeps_box_iff`).
* For the closed interval enclosure on `ℝ`, finite sets test convexity (`keeps_encl_finite_iff`), and bounded sets
  closedness as well (`keeps_encl_iff`).  The ray `x ≤ 0` passes the finite tests for both verdicts, and a bounded set
  loses its rejection (`finite_tests_miss_ray`).
* On a preconnected space, if `E S` contains the closure of `S` and `K` consists of nonempty sets and contains every
  nonempty subset of some neighbourhood of each point, `E` keeps both verdicts only of `∅` and the whole space
  (`keeps_both_iff_trivial`).
* Acceptance of `C` can be read from a summary of the set of values iff `C` survives replacing each set by the union of
  all sets with the same summary (`summary_determines_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts.EnlargementTests

open Set Topology PartialClassification.Marginals Enclosures

variable {V : Type*} {E : Set V → Set V} {K L : Set (Set V)} {C : Set V}

/-- `E` keeps acceptance of `C` on the class `K`: a member of `K` inside `C` stays inside when enlarged. -/
def Keeps (E : Set V → Set V) (K : Set (Set V)) (C : Set V) : Prop := ∀ S ∈ K, S ⊆ C → E S ⊆ C

/-- The sets `{x, y}`, singletons included. -/
def pairs : Set (Set V) := {S | ∃ x y, S = {x, y}}

/-! ## When a class of tests suffices -/

theorem tests_suffice_iff : (∀ C, Keeps E K C → Keeps E L C) ↔
    ∀ S ∈ L, E S ⊆ ⋂₀ {D | S ⊆ D ∧ Keeps E K D} :=
  ⟨fun h S hS => subset_sInter fun D hD => h D hD.2 S hS hD.1,
    fun h _ hC S hS hSC => (h S hS).trans (sInter_subset_of_mem ⟨hSC, hC⟩)⟩

theorem keeps_iff_of_subset_iUnion (hKL : K ⊆ L) (h : ∀ S ∈ L, E S ⊆ ⋃ T ∈ {T ∈ K | T ⊆ S}, E T) :
    Keeps E L C ↔ Keeps E K C :=
  ⟨fun hC S hS => hC S (hKL hS), fun hC S hS hSC =>
    (h S hS).trans (iUnion₂_subset fun T hT => hC T hT.1 (hT.2.trans hSC))⟩

theorem keeps_iff_fixed (hE : Monotone E) (hext : ∀ S, S ⊆ E S) (hC : C ∈ K) :
    Keeps E K C ↔ E C = C :=
  ⟨fun h => (h C hC subset_rfl).antisymm (hext C), fun h _ _ hS => (hE hS).trans h.subset⟩

theorem summary_determines_iff {T : Type*} (σ : Set V → T) :
    (∀ S ∈ K, ∀ S' ∈ K, σ S = σ S' → (S ⊆ C ↔ S' ⊆ C)) ↔
      Keeps (fun S => ⋃₀ {S' ∈ K | σ S' = σ S}) K C :=
  ⟨fun h S hS hSC => sUnion_subset fun S' hS' => (h S hS S' hS'.1 hS'.2.symm).1 hSC,
    fun h S hS S' hS' e => ⟨fun hC =>
        (subset_sUnion_of_mem (show S' ∈ {T ∈ K | σ T = σ S} from ⟨hS', e.symm⟩)).trans (h S hS hC),
      fun hC =>
        (subset_sUnion_of_mem (show S ∈ {T ∈ K | σ T = σ S'} from ⟨hS, e⟩)).trans (h S' hS' hC)⟩⟩

/-! ## Pairs suffice -/

theorem keeps_convexHull_iff [AddCommGroup V] [Module ℝ V] (hK : pairs ⊆ K) :
    Keeps (convexHull ℝ) K C ↔ Convex ℝ C := by
  refine ⟨fun h => convex_iff_segment_subset.2 fun x hx y hy => ?_, fun h S _ hS => convexHull_min hS h⟩
  rw [← convexHull_pair]
  exact h _ (hK ⟨x, y, rfl⟩) (pair_subset hx hy)

theorem keeps_prodHull_iff {ι α : Type*} [Finite ι] {K : Set (Set (ι → α))} {C : Set (ι → α)}
    (hK : pairs ⊆ K) (hne : ∀ S ∈ K, S.Nonempty) : Keeps prodHull K C ↔ MixClosed C := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h x y z hx hy hz => h _ (hK ⟨x, y, rfl⟩) (pair_subset hx hy) fun i => ?_,
    fun h S hS hSC z hz => ?_⟩
  · exact (hz i).elim (fun e => ⟨x, by simp, e.symm⟩) fun e => ⟨y, by simp, e.symm⟩
  · obtain ⟨x, hx⟩ := hne S hS
    exact h.mem_of_marg (hSC hx) fun i => (hz i).imp fun y hy => ⟨hSC hy.1, hy.2⟩

theorem keeps_box_iff {α β : Type*} {K : Set (Set (α × β))} {C : Set (α × β)} (hK : pairs ⊆ K) :
    Keeps Agreement.Rejoining.MarginalHull.hull K C ↔ ∀ p ∈ C, ∀ q ∈ C, (p.1, q.2) ∈ C := by
  refine ⟨fun h p hp q hq => h _ (hK ⟨p, q, rfl⟩) (pair_subset hp hq)
    ⟨⟨p, by simp, rfl⟩, ⟨q, by simp, rfl⟩⟩, ?_⟩
  rintro h S _ hS ⟨a, b⟩ ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩
  exact h p (hS hp) q (hS hq)

/-! ## Closed enclosures need neighbourhoods -/

theorem isClosed_of_keeps [TopologicalSpace V] (hK : ∀ p, ∃ U ∈ 𝓝 p, ∀ S ⊆ U, S.Nonempty → S ∈ K)
    (hE : ∀ S ∈ K, closure S ⊆ E S) (h : Keeps E K C) : IsClosed C := by
  refine closure_subset_iff_isClosed.1 fun p hp => ?_
  obtain ⟨U, hU, hUK⟩ := hK p
  have hp' : p ∈ closure (U ∩ C) := mem_closure_iff_nhds.2 fun W hW => by
    simpa only [inter_assoc] using mem_closure_iff_nhds.1 hp _ (Filter.inter_mem hW hU)
  have hm := hUK _ inter_subset_left (closure_nonempty_iff.1 ⟨p, hp'⟩)
  exact h _ hm inter_subset_right (hE _ hm hp')

theorem keeps_both_iff_trivial [TopologicalSpace V] [PreconnectedSpace V]
    (hK : ∀ p, ∃ U ∈ 𝓝 p, ∀ S ⊆ U, S.Nonempty → S ∈ K) (hne : ∀ S ∈ K, S.Nonempty)
    (hE : ∀ S ∈ K, closure S ⊆ E S) : Keeps E K C ∧ Keeps E K Cᶜ ↔ C = ∅ ∨ C = univ := by
  refine ⟨fun h => isClopen_iff.1
    ⟨isClosed_of_keeps hK hE h.1, isClosed_compl_iff.1 (isClosed_of_keeps hK hE h.2)⟩, ?_⟩
  have h0 : Keeps E K ∅ := fun S hS h => absurd (subset_empty_iff.1 h) (hne S hS).ne_empty
  have h1 : Keeps E K univ := fun _ _ _ => subset_univ _
  rintro (rfl | rfl)
  · simpa using ⟨h0, h1⟩
  · simpa using ⟨h1, h0⟩

theorem convex_of_keeps_encl {K : Set (Set ℝ)} {C : Set ℝ} (hK : pairs ⊆ K) (h : Keeps encl K C) :
    Convex ℝ C :=
  convex_iff_ordConnected.2 ⟨fun x hx y hy z hz =>
    h _ (hK ⟨x, y, rfl⟩) (pair_subset hx hy) (by
      rw [encl, csInf_pair, csSup_pair]; exact ⟨inf_le_left.trans hz.1, hz.2.trans le_sup_right⟩)⟩

theorem keeps_encl_iff {C : Set ℝ} :
    Keeps encl {S | S.Nonempty ∧ Bornology.IsBounded S} C ↔ IsClosed C ∧ Convex ℝ C := by
  have hK (p : ℝ) : ∃ U ∈ 𝓝 p, ∀ S ⊆ U, S.Nonempty → S ∈ {S : Set ℝ | S.Nonempty ∧ Bornology.IsBounded S} :=
    ⟨_, Metric.ball_mem_nhds p one_pos, fun S hS hne => ⟨hne, Metric.isBounded_ball.subset hS⟩⟩
  refine ⟨fun h => ⟨isClosed_of_keeps hK (fun S hS => closure_subset_encl hS.2) h, convex_of_keeps_encl ?_ h⟩, ?_⟩
  · rintro _ ⟨x, y, rfl⟩
    exact ⟨insert_nonempty _ _, (toFinite _).isBounded⟩
  · rintro ⟨hc, hv⟩ S ⟨hne, hb⟩ hS
    exact hv.ordConnected.out (closure_minimal hS hc (csInf_mem_closure hne hb.bddBelow))
      (closure_minimal hS hc (csSup_mem_closure hne hb.bddAbove))

theorem keeps_encl_finite_iff {C : Set ℝ} :
    Keeps encl {S | S.Nonempty ∧ S.Finite} C ↔ Convex ℝ C := by
  refine ⟨convex_of_keeps_encl ?_, fun hv S hS hSC =>
    hv.ordConnected.out (hSC (hS.1.csInf_mem hS.2)) (hSC (hS.1.csSup_mem hS.2))⟩
  rintro _ ⟨x, y, rfl⟩
  exact ⟨insert_nonempty _ _, toFinite _⟩

theorem finite_tests_miss_ray :
    (Keeps encl {S | S.Nonempty ∧ S.Finite} (Iic (0 : ℝ)) ∧
      Keeps encl {S | S.Nonempty ∧ S.Finite} (Iic (0 : ℝ))ᶜ) ∧
    ¬ Keeps encl {S | S.Nonempty ∧ Bornology.IsBounded S} (Iic (0 : ℝ))ᶜ := by
  rw [keeps_encl_finite_iff, keeps_encl_finite_iff, keeps_encl_iff, compl_Iic]
  refine ⟨⟨convex_Iic 0, convex_Ioi 0⟩, fun h => ?_⟩
  have := h.1.closure_eq
  rw [closure_Ioi] at this
  exact lt_irrefl (0 : ℝ) (this.subset self_mem_Ici)

end Cascade.Observation.ReadingVerdicts.EnlargementTests
