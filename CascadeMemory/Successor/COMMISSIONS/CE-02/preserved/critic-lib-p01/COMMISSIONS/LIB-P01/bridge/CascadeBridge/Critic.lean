import Cascade.Agreement
import Cascade.Relational
import CascadeCompanion.Refinement
import CascadeBridge.AgreementStability
import CascadeBridge.FiniteDepthObstruction

/-!
# Critic checks for LIB-P01 (critic-1)

1. C4: Book I already has a notion of a *relational* step respecting agreement:
   `Cascade.Relational.Back (view obs) R` (Book I §10.1, "the back condition", bounded morphisms).
   It is exactly Paige–Tarjan stability / bisimulation of the agreement partition for that step
   relation, and for a functional step it is exactly `Cascade.Agreement.Respects`.
2. C3: the obstruction holds for the larger class of languages whose agreement contains the
   ω-intersection of the iterates; `FiniteDepth` languages lie in it.  (That the inclusion is strict
   on `Counter.CT` is argued, not proved here.)
-/

namespace CascadeBridge.Critic

open CascadeCompanion.Refinement
open Cascade.Agreement
open CascadeBridge.AgreementStability
open CascadeBridge.FiniteDepthObstruction

variable {M ι α : Type}

/-- One-label LTS from a step relation. -/
def rel (R : M → M → Prop) : LTS M Unit := ⟨fun _ => R⟩

/-- **Book I's back condition along the joint view is relational stability of agreement.** -/
theorem stable_iff_back (obs : ι → M → α) (R : M → M → Prop) :
    Stable (rel R) (agreeSetoid obs) ↔ Cascade.Relational.Back (view obs) R := by
  rw [stable_iff_isBisim]
  constructor
  · intro h b b' c hbb hr
    have hag : Agree obs b' b := agree_iff_view.2 hbb.symm
    obtain ⟨c', hc', hag'⟩ := (h b' b hag ()).1 c hr
    exact ⟨c', (agree_iff_view.1 hag').symm, hc'⟩
  · intro h x y hxy _
    refine ⟨fun x' hx => ?_, fun y' hy => ?_⟩
    · obtain ⟨c', hc', hr⟩ := h y x x' (agree_iff_view.1 hxy).symm hx
      exact ⟨c', hr, agree_iff_view.2 hc'.symm⟩
    · obtain ⟨c', hc', hr⟩ := h x y y' (agree_iff_view.1 hxy) hy
      exact ⟨c', hr, agree_iff_view.2 hc'⟩

/-- For a functional step, the back condition is exactly `Respects`. -/
theorem back_graph_iff_respects (obs : ι → M → α) (f : M → M) :
    Cascade.Relational.Back (view obs) (fun x y => y = f x) ↔ Respects obs f := by
  constructor
  · intro h m m' hm
    obtain ⟨c', hc', hr⟩ := h m m' (f m') (agree_iff_view.1 hm) rfl
    subst hr
    exact agree_iff_view.2 hc'
  · intro h b b' c hbb hr
    subst hr
    exact ⟨f b, agree_iff_view.1 (h b b' (agree_iff_view.2 hbb)), rfl⟩

/-- Agreement is a bisimulation for a step relation `R` iff `Back (view obs) R`. -/
theorem isBisim_iff_back (obs : ι → M → α) (R : M → M → Prop) :
    IsBisim (rel R) (Agree obs) ↔ Cascade.Relational.Back (view obs) R := by
  rw [← stable_iff_back]; exact (stable_iff_isBisim (rel R) (agreeSetoid obs)).symm

/-- **C3 rival**: the obstruction holds for every language whose agreement contains the
ω-intersection of the iterates. -/
theorem no_omega_language {ι α : Type} (obs : ι → Counter.St → α)
    (hS : ∀ m m', omegaApprox Counter.CT ⊤ m m' → Agree obs m m') :
    ¬ AgreeIsBisimilarity Counter.CT ⊤ obs := by
  intro hP
  apply Counter.s_t_not_bisimilar
  rw [← hP]
  exact hS _ _ ((omegaApprox_iff _ _ _ _).2 Counter.s_t_every_stage)

/-- `FiniteDepth` languages are in the larger class. -/
theorem finiteDepth_sub_omega {M L ι α : Type} (T : LTS M L) (p : Setoid M) (obs : ι → M → α)
    (h : FiniteDepth T p obs) : ∀ m m', omegaApprox T p m m' → Agree obs m m' := by
  intro m m' hm i
  obtain ⟨k, hk⟩ := h i
  exact hk m m' ((omegaApprox_iff T p m m').1 hm k)

end CascadeBridge.Critic
