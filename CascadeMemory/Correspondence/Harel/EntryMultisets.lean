import Cascade.Correspondence.Harel

/-!
# The multiset of entries of a meaning value

Counting the entries of a label-ordered value keeps multiplicity, which `Cascade.Correspondence.Harel.entries` loses
(`mem_entryMultiset`, `entryMultiset_separates`), and forgets which component an entry came from (`entryMultiset_swap`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Harel
open Cascade.FinHigraph

variable {D : Type}

mutual
/-- The entries of a value, nested tuples flattened, counted with multiplicity. -/
def entryMultiset : Value D → Multiset D
  | .atom d => {d}
  | .tup vs => entryMultisetList vs
/-- The sum of the entry multisets of a list of values. -/
def entryMultisetList : List (Value D) → Multiset D
  | [] => 0
  | v :: vs => entryMultiset v + entryMultisetList vs
end

mutual
theorem mem_entryMultiset {d : D} : ∀ {v : Value D}, d ∈ entryMultiset v ↔ d ∈ entries v
  | .atom e => by simp [entryMultiset, entries]
  | .tup vs => by simpa only [entryMultiset, entries] using mem_entryMultisetList
theorem mem_entryMultisetList {d : D} : ∀ {vs : List (Value D)}, d ∈ entryMultisetList vs ↔ d ∈ entriesList vs
  | [] => by simp [entryMultisetList, entriesList]
  | v :: vs => by
    rw [entryMultisetList, entriesList, Multiset.mem_add, Set.mem_union, mem_entryMultiset, mem_entryMultisetList]
end

theorem entryMultiset_separates :
    entryMultiset (.tup [.atom 0, .atom 0, .atom 1]) ≠ entryMultiset (.tup [.atom 0, .atom 1, .atom (1 : Fin 2)]) ∧
      entryMultiset (.tup [.atom 0, .atom 0]) ≠ entryMultiset (.atom (0 : Fin 1)) := by
  simp only [entryMultiset, entryMultisetList]
  decide

theorem entryMultiset_swap (v w : Value D) : entryMultiset (.tup [v, w]) = entryMultiset (.tup [w, v]) := by
  simp only [entryMultiset, entryMultisetList, add_zero]
  exact add_comm _ _

end Cascade.Correspondence.Harel
