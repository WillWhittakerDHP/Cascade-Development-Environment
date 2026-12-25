import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Transfinite iteration on the subsets of a type

A monotone or antitone sequence of subsets of `S`, indexed by the ordinals, repeats a value at some stage whose
cardinality is at most that of `S`, since every earlier stage gains or loses an element
(`exists_eq_succ_of_monotone`, `exists_eq_succ_of_antitone`).  So the iteration of a monotone operator on the subsets of
`S`, from a set that it enlarges or from one that it shrinks, is at a fixed point at such a stage
(`exists_lfpApprox_mem_fixedPoints`, `exists_gfpApprox_mem_fixedPoints`).  For a general complete lattice Mathlib bounds
the stage by the cardinality of the lattice, here that of the power set.
-/

set_option autoImplicit false

universe u

namespace Cascade.Dynamics.OrdinalIterates

open Cardinal Ordinal OrdinalApprox Function

variable {S : Type u}

theorem exists_eq_succ_of_monotone {g : Ordinal.{u} → Set S} (hg : Monotone g) :
    ∃ a : Ordinal.{u}, a.card ≤ #S ∧ g a = g (a + 1) := by
  by_contra! hn
  have key (a : Set.Iio (Order.succ #S).ord) : ∃ s, s ∈ g (a.1 + 1) ∧ s ∉ g a.1 :=
    Set.exists_of_ssubset ((hg (le_add_right le_rfl)).ssubset_of_ne
      (hn a.1 (Order.lt_succ_iff.1 (lt_ord.1 a.2))))
  choose f hf hf' using key
  have hi : Injective f := .of_lt_imp_ne fun a b h e => hf' b (e ▸ hg (Order.add_one_le_of_lt h) (hf a))
  have := lift_mk_le_lift_mk_of_injective hi
  rw [cardinalMk_Iio] at this
  simp at this

theorem exists_eq_succ_of_antitone {g : Ordinal.{u} → Set S} (hg : Antitone g) :
    ∃ a : Ordinal.{u}, a.card ≤ #S ∧ g a = g (a + 1) := by
  obtain ⟨a, ha, h⟩ := exists_eq_succ_of_monotone (g := fun a => (g a)ᶜ) fun _ _ h => Set.compl_subset_compl.2 (hg h)
  exact ⟨a, ha, compl_injective h⟩

variable (f : Set S →o Set S) {x : Set S}

theorem exists_lfpApprox_mem_fixedPoints (hx : x ≤ f x) :
    ∃ a : Ordinal.{u}, a.card ≤ #S ∧ lfpApprox f x a ∈ fixedPoints f := by
  obtain ⟨a, ha, h⟩ := exists_eq_succ_of_monotone (g := lfpApprox f x) (lfpApprox_mono_right f)
  exact ⟨a, ha, (h.trans (lfpApprox_add_one f hx a)).symm⟩

theorem exists_gfpApprox_mem_fixedPoints (hx : f x ≤ x) :
    ∃ a : Ordinal.{u}, a.card ≤ #S ∧ gfpApprox f x a ∈ fixedPoints f := by
  obtain ⟨a, ha, h⟩ := exists_eq_succ_of_antitone (g := gfpApprox f x) (gfpApprox_anti_right f)
  exact ⟨a, ha, (h.trans (gfpApprox_add_one f hx a)).symm⟩

end Cascade.Dynamics.OrdinalIterates
