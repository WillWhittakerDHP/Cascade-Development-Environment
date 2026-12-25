import CascadeMemory.Form.Splits.Hull.Reconstruction

/-!
# Gluing does not give recovery

`E` reads a family through its windows and `R` collects the admitted wholes with given readings
(`Reconstruction.gc`). Gluing asks `E (R e) = e` for every attainable, pairwise compatible `e`
(`exists_realized_iff_canon`); recovery of `A` asks `R (E A) = A`. Over the full cube with windows `{0, 1}`
and `{1, 2}` every such `e` glues, and `{x | x 0 = x 2}` is not recovered.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.LocalHull.Examples.OverlappingWindows

open Glue.Windows.JoinDependency Agreement.Rejoining

theorem glue_not_recovery : let U : Fin 2 → Set (Fin 3) := ![{0, 1}, {1, 2}]
    Glue (V := fun _ => Bool) Set.univ U ∧
      Reconstruction.R Set.univ (fun j => res (U j)) (Reconstruction.E (fun j => res (U j)) D) ≠ D := by
  intro U
  refine ⟨(glue_iff_jd_two U).2 fun g _ => ⟨g, trivial, fun _ _ => rfl⟩, ?_⟩
  rw [← inter_hull_eq_R, Set.univ_inter, show H U D = H win D from ?_, hull_univ]
  · exact D_ne_univ.symm
  · ext x; simp [H, U, win, Fin.forall_fin_two]

end Cascade.Form.Splits.LocalHull.Examples.OverlappingWindows
