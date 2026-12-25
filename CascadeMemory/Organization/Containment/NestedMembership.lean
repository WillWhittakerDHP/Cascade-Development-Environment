import CascadeMemory.Organization.Containment.PairLaw
import CascadeMemory.Organization.Correspondence.Wholes

/-!
# The pair law against inherited membership

If membership is inherited along a parenthood relation, the pair law leaves a proper subwhole at most one
member (`eq_of_nestClosed`; `subsingleton_of_law` is the case of realized fibre containment). The pair law,
inherited membership and a proper subwhole with two members cannot hold together, and any two of them can
(`nestClosed_twoMembers`, `pairLaw_nestClosed`, `Examples.FourNames.structural_cover`). In the last,
parenthood is only supplied, not realized as fibre containment, and the cover of `C` by `A` and `B` that
`cover_excluded_by_law` excludes for realized containment is lawful.
-/

set_option autoImplicit false

namespace Cascade.Organization.Containment

open _root_.Organization.Incidence (fib NestClosed)
open Correspondence

theorem eq_of_nestClosed {M W : Type} {I : M → W → Prop} {child : W → W → Prop} (hL : Wholes.PairLaw I)
    (hN : NestClosed I child) {w v : W} (hc : child w v) {a b : M} (hab : a ≠ b) (ha : I a v) (hb : I b v) :
    w = v :=
  hL a b w v hab (hN w v hc ha) (hN w v hc hb) ha hb

theorem nestClosed_twoMembers : ∃ I : Fin 3 → Bool → Prop, NestClosed I (fun w v => w = true ∧ v = false) ∧
    fib I false = {0, 1} ∧ fib I true = Set.univ :=
  ⟨fun m w => w = true ∨ m ≠ 2, by rintro _ _ ⟨rfl, rfl⟩ m _; exact Or.inl rfl,
    by ext m; revert m; simp [fib]; decide, by simp [fib]⟩

theorem pairLaw_nestClosed : ∃ I : Fin 2 → Bool → Prop, Wholes.PairLaw I ∧
    NestClosed I (fun w v => w = true ∧ v = false) ∧ fib I false = {0} ∧ fib I true = Set.univ :=
  ⟨fun m w => w = true ∨ m = 0, by unfold Wholes.PairLaw; decide,
    by rintro _ _ ⟨rfl, rfl⟩ m _; exact Or.inl rfl, by simp [fib], by simp [fib]⟩

open Examples.FourNames in
theorem Examples.FourNames.structural_cover : ∃ I : Fin 3 → FourNames → Prop, Wholes.PairLaw I ∧
    ¬ NestClosed I (fun w v => w = P ∧ v = C) ∧ fib I C = {0, 1} ∧ fib I A = {0} ∧ fib I B = {1} ∧
      fib I C ⊆ fib I A ∪ fib I B := by
  let X : FourNames → Finset (Fin 3) := fun | A => {0} | B => {1} | C => {0, 1} | P => {2}
  refine ⟨fun m g => m ∈ X g, by unfold Wholes.PairLaw; decide, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · exact absurd (h P C ⟨rfl, rfl⟩ (show (0 : Fin 3) ∈ X C by decide)) (show (0 : Fin 3) ∉ X P by decide)
  all_goals simp [fib, X, Set.ext_iff, Set.subset_def]

end Cascade.Organization.Containment
