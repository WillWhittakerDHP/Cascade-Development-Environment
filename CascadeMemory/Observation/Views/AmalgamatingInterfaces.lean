import CascadeMemory.Assembly.Surgery.DifunctionalComponents

/-!
# One component without an amalgamating interface

The three realized pairs of `ell` form one component, which the one-point interface determines
(`Filtering.Counterexamples.ell_zigzag`), but no compatible interface on them amalgamates.
-/

set_option autoImplicit false

namespace Cascade.Observation.Views

open Cascade.Assembly Surgery.DifunctionalComponents Filtering.Counterexamples

theorem ell_no_amalgamating_interface {I : Type} (S : PreSurgery ell Bool Bool I) (hi : S.ins = Prod.fst)
    (ho : S.out = Prod.snd) : ¬ Amalg S :=
  not_amalg_of_corner (x := false) (x' := true) (y := false) (y' := true) (by simp [ell]) (by simp [ell])
    (by simp [ell]) (by simp [ell]) S hi ho

end Cascade.Observation.Views
