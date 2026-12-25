import CascadeMemory.Observation.Calibration.Sufficiency

/-!
# Two calibrations: read both, or be handed one of them

In the order `Refines`, reading both outcomes is the weakest calibration that refines two given ones
(`refines_both_iff`), and being handed one of the two outcomes, marked with its source, is the strongest that both
refine (`either_refines_iff`).  Since `Sufficient wins` is refining `flip wins`, the second is sufficient iff both
are.  So the partitions `P1` and `P2`, which no sufficient deterministic calibration is coarser than, have a common
sufficient coarsening (`either_P1_P2`).

`ExactRefines` asks that the outcomes of the coarser calibration be exactly those obtained from the finer one.  Then
modes that the finer does not separate stay unseparated (`ExactRefines.same_outcomes`), and `P1` exactly refines neither
that coarsening (`P1_not_exactRefines_either`) nor the canonical calibration (`P1_not_exactRefines_canonical`).  With
probabilities, a mixture that gives `P2` positive weight is not `P1` followed by a random transformation of its outcome
(`mixture_not_garbling`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration

section
variable {M O O' Q : Type*} (R : M → O → Prop) (R' : M → O' → Prop) (T : M → Q → Prop)

/-- An outcome of one of the two calibrations, marked with its source. -/
def either (m : M) : O ⊕ O' → Prop := Sum.elim (R m) (R' m)

def both (m : M) (o : O × O') : Prop := R m o.1 ∧ R' m o.2

theorem either_refines_iff : Refines (either R R') T ↔ Refines R T ∧ Refines R' T :=
  ⟨fun ⟨g, h⟩ => ⟨⟨g ∘ .inl, fun m o => h m (.inl o)⟩, ⟨g ∘ .inr, fun m o => h m (.inr o)⟩⟩,
    fun ⟨⟨g, h⟩, ⟨g', h'⟩⟩ => ⟨Sum.elim g g', fun m o => o.rec (h m) (h' m)⟩⟩

theorem refines_both_iff : Refines T (both R R') ↔ Refines T R ∧ Refines T R' :=
  ⟨fun ⟨g, h⟩ => ⟨⟨fun q => (g q).1, fun m q hq => (h m q hq).1⟩, ⟨fun q => (g q).2, fun m q hq => (h m q hq).2⟩⟩,
    fun ⟨⟨g, h⟩, ⟨g', h'⟩⟩ => ⟨fun q => (g q, g' q), fun m q hq => ⟨h m q hq, h' m q hq⟩⟩⟩

/-- The outcomes of `R'` are exactly those that some relation `G` gives from the outcomes of `R`. -/
def ExactRefines : Prop := ∃ G : O → O' → Prop, ∀ m o', R' m o' ↔ ∃ o, R m o ∧ G o o'

variable {R R'}

theorem ExactRefines.same_outcomes (h : ExactRefines R R') {m m' : M} (hm : R m = R m') : R' m = R' m' := by
  obtain ⟨G, hG⟩ := h
  ext o'
  rw [hG, hG, hm]

end

theorem either_P1_P2 :
    let W := either (graph P1) (graph P2)
    (∀ m, ∃ o, W m o) ∧ Sufficient wins3 W ∧ Refines (graph P1) W ∧ Refines (graph P2) W :=
  ⟨fun m => ⟨.inl (P1 m), rfl⟩, (either_refines_iff _ _ _).2 ⟨P1_refines_canonical, P2_refines_canonical⟩,
    (either_refines_iff _ _ _).1 ⟨id, fun _ _ h => h⟩⟩

theorem P1_not_exactRefines_either : ¬ ExactRefines (graph P1) (either (graph P1) (graph P2)) := fun h => by
  have := congrFun (h.same_outcomes (m := 0) (m' := 1) rfl) (.inr true)
  simp [either, graph, P2] at this

theorem P1_not_exactRefines_canonical : ¬ ExactRefines (graph P1) (flip wins3) := fun h =>
  absurd (congrFun (h.same_outcomes (m := 0) (m' := 1) rfl) (true, id)) (by simp only [flip]; decide)

theorem mixture_not_garbling (p : PMF Bool) (hp : p true ≠ 0) :
    ¬ ∃ G : Bool → PMF (Bool ⊕ Bool),
      ∀ m, p.bind (fun i => .pure (if i then .inr (P2 m) else .inl (P1 m))) = (PMF.pure (P1 m)).bind G := by
  rintro ⟨G, h⟩
  have := congrArg (· (.inr true)) ((h 0).trans (h 1).symm)
  simp [PMF.bind_apply, P1, P2, hp] at this

end Cascade.Observation.Calibration
