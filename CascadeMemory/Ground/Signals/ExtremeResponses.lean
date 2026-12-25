import CascadeMemory.Ground.Signals.Derivability

/-!
# Grounded statuses of a monotone reaction

At a consistent response of a monotone reaction, the grounded presences are the members of the least consistent
response and the grounded absences are the non-members of the greatest.
-/

set_option autoImplicit false

namespace Cascade.Ground.Signals

variable {ι : Type*}

theorem grounded_iff_lfp_gfp (F : Set ι →o Set ι) {X : Set ι} (hX : F X = X) (q : ι) :
    Grounded F X q ↔ (q ∈ X ∧ q ∈ F.lfp) ∨ (q ∉ X ∧ q ∉ F.gfp) := by
  have hl {Y} (hY : F Y = Y) : q ∈ F.lfp → q ∈ Y := fun h => F.lfp_le_fixed hY h
  have hg {Y} (hY : F Y = Y) : q ∈ Y → q ∈ F.gfp := fun h => F.le_gfp hY.ge h
  rw [grounded_iff_determined F hX]
  refine ⟨fun h => ?_, fun h Y hY => ?_⟩
  · have := h _ F.map_lfp; have := h _ F.map_gfp; tauto
  · have := hl hX; have := hg hX; have := hl hY; have := hg hY; tauto

end Cascade.Ground.Signals
