import CascadeMemory.ChoiceSystem.Simulation.ClosureOrdinal

/-!
# The closure ordinal with few states

With menus below a regular cardinal `κ` the kernel is reached by stage `κ`, and on `κ` states perhaps not
before (`Examples.Descent.closure_eq_ord`).  Whatever the menus, fewer than `κ` states close the iteration
before stage `κ`, since each earlier stage loses a state: for countable menus the closure ordinal can be `ω₁`,
but with countably many states it is below `ω₁`, however large the menus.

Only monotonicity matters: the downward iteration of any monotone operator on the sets of fewer than `κ` states reaches
the greatest fixed point before stage `κ` (`exists_lt_gfpApprox_eq_gfp`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor Ordinal OrdinalApprox Cardinal

theorem exists_lt_gfpApprox_eq_V {S C : Type} (M : ChoiceSys S C) {κ : Cardinal.{0}} (hS : #S < κ) :
    ∃ a < κ.ord, gfpApprox (P M) Set.univ a = V M := by
  by_contra hn
  push Not at hn
  have key : ∀ a : Set.Iio κ.ord, ∃ s, s ∈ gfpApprox (P M) Set.univ a.1 ∧
      s ∉ P M (gfpApprox (P M) Set.univ a.1) := fun a => by
    by_contra h
    push Not at h
    exact hn _ a.2 (Set.Subset.antisymm ((P M).le_gfp h)
      (le_gfpApprox_of_mem_fixedPoints _ (P M).map_gfp (Set.subset_univ _) _))
  choose f hf hf' using key
  have hi : Function.Injective f := fun a b hab => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hf' a (hab ▸ gfpApprox_le_apply_gfpApprox_of_lt (P M) h (hf b))
    · exact hf' b (hab ▸ gfpApprox_le_apply_gfpApprox_of_lt (P M) h (hf a))
  have := lift_mk_le_lift_mk_of_injective hi
  rw [mk_Iio_ordinal] at this
  simp at this
  exact absurd this (not_le.2 hS)

theorem exists_lt_gfpApprox_eq_gfp {S : Type} (f : Set S →o Set S) {κ : Cardinal.{0}} (hS : #S < κ) :
    ∃ a < κ.ord, gfpApprox f Set.univ a = OrderHom.gfp f := by
  by_contra hn
  push Not at hn
  have key : ∀ a : Set.Iio κ.ord, ∃ s, s ∈ gfpApprox f Set.univ a.1 ∧ s ∉ f (gfpApprox f Set.univ a.1) := fun a => by
    by_contra h
    push Not at h
    exact hn _ a.2 (Set.Subset.antisymm (f.le_gfp h)
      (le_gfpApprox_of_mem_fixedPoints _ f.map_gfp (Set.subset_univ _) _))
  choose g hg hg' using key
  have hi : Function.Injective g := .of_lt_imp_ne fun a b h e =>
    hg' a (e ▸ gfpApprox_le_apply_gfpApprox_of_lt f h (hg b))
  have := lift_mk_le_lift_mk_of_injective hi
  rw [Ordinal.cardinalMk_Iio] at this
  simp at this
  exact absurd this (not_le.2 hS)

end Cascade.ChoiceSystem.Simulation
