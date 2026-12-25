import CascadeMemory.Inspection.HiddenConditions.LeastRouteMenus

/-!
# The least exact menu when every passing set is admitted

For finitely many routes, each given by its set of required members, and every passing set admitted, a menu taken from
the routes is exact iff it holds all the inclusion-minimal ones.  These are therefore the routes in every exact menu and
together the least one, also when there is no route or an empty one.  With fewer passing sets admitted a minimal route
can be dispensable (`correlated_routes`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.HiddenConditions.RouteCriterion

variable {P : Type*} {full seen : Set (Set P)}

theorem exact_univ_iff (hfin : full.Finite) :
    Exact full Set.univ seen ↔ seen ⊆ full ∧ {r | Minimal (· ∈ full) r} ⊆ seen := by
  refine and_congr_right fun hs => ?_
  simp only [Set.mem_univ, true_implies]
  rw [exact_submenu_iff hs]
  constructor
  · intro h r hr
    obtain ⟨s, hs', hsr⟩ := h r hr.1
    exact Set.Subset.antisymm hsr (hr.2 (hs hs') hsr) ▸ hs'
  · intro h r hr
    obtain ⟨s, hsr, hs'⟩ := hfin.exists_le_minimal hr
    exact ⟨s, h hs', hsr⟩

theorem isLeast_minimal_routes (hfin : full.Finite) :
    IsLeast {s | Exact full Set.univ s} {r | Minimal (· ∈ full) r} :=
  ⟨(exact_univ_iff hfin).2 ⟨fun _ h => h.1, subset_rfl⟩, fun _ h => ((exact_univ_iff hfin).1 h).2⟩

end Cascade.Inspection.HiddenConditions.RouteCriterion
