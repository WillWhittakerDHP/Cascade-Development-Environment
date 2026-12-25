import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# When a compact face meets the closure of a region

A compact set `F` in a pseudo-extended-metric space meets the closure of `V` exactly when the infimum over the points
of `F` of their distance to `V` is zero (`face_meets_iff`).
-/

set_option autoImplicit false

namespace Cascade.Contact.Relations

theorem face_meets_iff {X : Type*} [PseudoEMetricSpace X] {F : Set X} (hF : IsCompact F) (V : Set X) :
    (F ∩ closure V).Nonempty ↔ ⨅ x ∈ F, Metric.infEDist x V = 0 := by
  refine ⟨fun ⟨x, hF, hV⟩ => ?_, fun h => ?_⟩
  · exact le_zero_iff.1 ((iInf₂_le x hF).trans (Metric.mem_closure_iff_infEDist_zero.1 hV).le)
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · simp at h
    obtain ⟨x, hx, hmin⟩ := hF.exists_isMinOn hne (Metric.continuous_infEDist (s := V)).continuousOn
    exact ⟨x, hx, Metric.mem_closure_iff_infEDist_zero.2 (le_zero_iff.1 (h ▸ le_iInf₂ fun y hy => hmin hy))⟩

end Cascade.Contact.Relations
