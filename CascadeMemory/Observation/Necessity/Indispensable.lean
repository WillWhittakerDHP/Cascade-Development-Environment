import CascadeMemory.Observation.Necessity.NecessaryObservations
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.TFAE

/-!
# Observations in every minimal resolving set

In a finite catalogue that resolves the question, an observation lies in every inclusion-minimal resolving set
exactly when the catalogue without it does not resolve, and exactly when it alone separates some two admitted
situations with different answers (`indispensable_tfae`).  When the catalogue does not resolve, the first (vacuously)
and the second hold of every observation, and the third can fail (`Examples.indispensable_unresolved`).

Both coordinates of a pair are needed for the pair.  If each rests on its own premise, withdrawing either premise leaves
the other coordinate resolved; if both rest on one premise, withdrawing it leaves neither
(`Examples.irredundant_whatever_the_premises`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Necessity

variable {M ι A : Type} {α : ι → Type} {Γ : Set M} {obs : ∀ i, M → α i} {C : Set ι} {q : M → A}

theorem indispensable_tfae (hC : C.Finite) (h : ResolvesBy Γ obs C q) (i : ι) : List.TFAE [
    ∀ S ⊆ C, Irredundant Γ obs S q → i ∈ S,
    ¬ ResolvesBy Γ obs (C \ {i}) q,
    ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ {j ∈ C | obs j x ≠ obs j y} = {i}] := by
  tfae_have 1 → 2 := fun hall hd => by
    have hf : {S | S ⊆ C ∧ ResolvesBy Γ obs S q}.Finite := hC.finite_subsets.subset fun _ hS => hS.1
    obtain ⟨S, hS, hmin⟩ := hf.exists_le_minimal ⟨Set.sdiff_subset, hd⟩
    exact (hS (hall S hmin.1.1 (irredundant_iff_minimal.2 ⟨hmin.1.2, fun T hT hr =>
      hT.antisymm (hmin.2 ⟨hT.trans hmin.1.1, hr⟩ hT)⟩))).2 rfl
  tfae_have 2 → 3 := fun hd => by
    obtain ⟨x, hx, y, hy, he, hq⟩ := not_resolvesBy_diff_iff.1 hd
    have hi : i ∈ C := by_contra fun hi => hd (by rwa [Set.sdiff_singleton_eq_self hi])
    refine ⟨x, hx, y, hy, hq, Set.ext fun j => ⟨fun hj => by_contra fun hji => hj.2 (he j hj.1 hji), ?_⟩⟩
    rintro rfl
    exact ⟨hi, witness_differs h hx hy he hq⟩
  tfae_have 3 → 1 := fun ⟨x, hx, y, hy, hq, he⟩ S hS hirr => by_contra fun hi =>
    hq (resolvesBy_iff.1 hirr.1 x hx y hy fun j hj => by_contra fun hj' =>
      hi ((he.subset ⟨hS hj, hj'⟩ : j = i) ▸ hj))
  tfae_finish

namespace Examples

theorem indispensable_unresolved :
    let obs : Unit → Bool → Unit := fun _ _ => ()
    (∀ S, ¬ ResolvesBy Set.univ obs S id) ∧
      ¬ ∃ x y : Bool, id x ≠ id y ∧ {j | obs j x ≠ obs j y} = {()} :=
  ⟨fun _ h => absurd (resolvesBy_iff.1 h true trivial false trivial fun _ _ => rfl) (by decide),
    fun ⟨_, _, _, h⟩ => (h.ge rfl : _ ≠ _) rfl⟩

/-- The two coordinates of a pair. -/
def coord (i : Bool) (m : Bool × Bool) : Bool := bif i then m.2 else m.1

theorem irredundant_whatever_the_premises :
    Irredundant Set.univ coord Set.univ id ∧
      (∀ p, ResolvesBy Set.univ coord {i | p ∉ ({i} : Set Bool)} (coord !p)) ∧
      ∀ i, ¬ ResolvesBy Set.univ coord {_i | true ∉ ({true} : Set Bool)} (coord i) := by
  simp only [Irredundant, resolvesBy_iff, Set.mem_univ, true_imp_iff, true_and, not_true, false_imp_iff,
    Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  decide

end Examples

end Cascade.Observation.Necessity
