import CascadeMemory.Support.DeletionFilter.Reachability
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
# One order for each subset of the catalogue reaches every support

For a monotone test, every minimal passing set is the output of the deletion filter on some order that puts the members
outside a subset first and the subset last (`exists_subsetOrder_shrink`).  There are at most `2 ^ n` such orders for `n`
distinct members (`card_subsetOrders_le`), fewer than `n!` once `n ≥ 4` (`two_pow_lt_factorial`).
-/

set_option autoImplicit false

namespace Cascade.Support.DeletionFilter
open Cascade.Support

variable {P : Type} [DecidableEq P]

/-- The orders "outside `T`, then `T`" of the list `C`, for the subsets `T` of its members. -/
def subsetOrders (C : List P) : Finset (List P) :=
  C.toFinset.powerset.image fun T => C.filter (· ∉ T) ++ C.filter (· ∈ T)

theorem card_subsetOrders_le (C : List P) : (subsetOrders C).card ≤ 2 ^ C.toFinset.card :=
  Finset.card_image_le.trans_eq (Finset.card_powerset _)

theorem perm_of_mem_subsetOrders {C C' : List P} (h : C' ∈ subsetOrders C) : C'.Perm C := by
  obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 h
  simpa using List.perm_append_comm.trans (List.filter_append_perm (· ∈ T) C)

theorem two_pow_lt_factorial {n : ℕ} (hn : 4 ≤ n) : 2 ^ n < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ, Nat.factorial_succ]; nlinarith

theorem exists_subsetOrder_shrink {test : List P → Bool} (hm : Mono test) {C : List P} {T : Finset P}
    (hT : T ⊆ C.toFinset) (hp : test T.toList = true)
    (hmin : ∀ L : List P, L.toFinset ⊂ T → test L = false) :
    ∃ C' ∈ subsetOrders C, (shrink test [] C').toFinset = T := by
  have hmem : ∀ x, x ∈ C.filter (· ∈ T) ↔ x ∈ T := fun x => by
    simpa using fun h => List.mem_toFinset.1 (hT h)
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_powerset.2 hT), Finset.ext fun x => ?_⟩
  rw [List.mem_toFinset, shrink_reaches hm _ _ (hm _ _ (fun p h => (hmem p).2 (Finset.mem_toList.1 h)) hp), hmem]
  intro L hL ht x hx
  by_contra hn
  refine absurd (hmin L ⟨fun y hy => (hmem y).1 (hL y (List.mem_toFinset.1 hy)), fun h => ?_⟩) (by simp [ht])
  exact hn (List.mem_toFinset.1 (h ((hmem x).1 hx)))

end Cascade.Support.DeletionFilter
