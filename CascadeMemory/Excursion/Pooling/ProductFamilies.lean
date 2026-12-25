import CascadeMemory.Excursion.Pooling.CommonRoutes
import CascadeMemory.Excursion.Pooling.PooledReach
import Mathlib.Data.Set.Prod

/-!
# Walks of one member of a product family

A member of the family is a choice `s` of a value for each component, and its steps satisfy a condition on each value
`s i`.  If each `s i` ranges over a set `F i` independently of the others, a list is a walk of one member exactly when
for each component one value in `F i` permits the whole list (`exists_isChain_pi_iff`).  In particular each step may
depend only on the component that owns the place it leaves (`exists_isChain_owner_iff`).

A step is a pooled step of the product family exactly when it is one for each component (`pooledStep_pi_iff`).  If for
each component every pooled walk is a walk of one value, then every pooled walk of the product family is a walk of one
member (`chains_in_one_pi`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Pooling

open CommonRoutes

variable {ι X : Type*} {S : ι → Type*} {P : ∀ i, S i → X → X → Prop}

theorem exists_isChain_pi_iff (F : ∀ i, Set (S i)) (l : List X) :
    (∃ s ∈ Set.univ.pi F, l.IsChain fun x y => ∀ i, P i (s i) x y) ↔ ∀ i, ∃ a ∈ F i, l.IsChain (P i a) := by
  simp only [isChain_forall_iff, Set.mem_univ_pi, ← forall_and, Classical.skolem]

theorem exists_isChain_owner_iff (own : X → ι) (F : ∀ i, Set (S i)) (l : List X) :
    (∃ s ∈ Set.univ.pi F, l.IsChain fun x y => P (own x) (s (own x)) x y) ↔
      ∀ i, ∃ a ∈ F i, l.IsChain fun x y => own x = i → P i a x y := by
  rw [← exists_isChain_pi_iff (P := fun i a x y => own x = i → P i a x y)]
  simp only [forall_eq']

theorem pooledStep_pi_iff {x y : X} :
    PooledStep (fun (s : ∀ i, S i) x y => ∀ i, P i (s i) x y) x y ↔ ∀ i, PooledStep (P i) x y := by
  simp only [PooledStep, Classical.skolem]

theorem chains_in_one_pi (h : ∀ i, ∀ l : List X, l.IsChain (PooledStep (P i)) → ∃ a, l.IsChain (P i a)) (l : List X)
    (hl : l.IsChain (PooledStep fun (s : ∀ i, S i) x y => ∀ i, P i (s i) x y)) :
    ∃ s : ∀ i, S i, l.IsChain fun x y => ∀ i, P i (s i) x y := by
  simp only [isChain_forall_iff]
  exact Classical.skolem.1 fun i => h i l (hl.imp fun _ _ h => pooledStep_pi_iff.1 h i)

end Cascade.Excursion.Pooling
