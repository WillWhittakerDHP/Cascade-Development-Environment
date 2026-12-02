import Cascade.FinHigraph.Meaning

/-!
# Cascade.FinHigraph.Separations — three finite presentations that separate notions

Each presentation is small enough for every claim to be decided by the kernel; each separates two
notions that a reader of Harel might identify.  `Cascade.Correspondence.Harel` uses them.

| presentation | structure | what it separates |
|---|---|---|
| `Hgap` | a subblob below another subblob of a different component | Harel's printed σ⁺ disjointness clause holds, the reflexive σ* clause fails, and the meaning contains a degenerate pair (`sigmaPlus_degenerate`) |
| `Hm` | three components, two overlapping | `(0, 0, 1)` and `(0, 1, 1)` are distinct meaning values (`ordered_triples_distinct`) |
| `Hedge` | two atomic subblobs, one with an empty meaning; one edge | equal meanings with different edges (`edge_not_function_of_meaning`) |
-/

namespace Cascade.FinHigraph.Separations
open Cascade Cascade.FinHigraph

/-! ## Strict versus reflexive disjointness -/

/-- Atomic blob 1 is an immediate subblob of blob 0 in component 0 and also lies below blob 2 in
component 1. -/
def Hgap : FinHigraph 3 := FinHigraph.mk' 3 [[1, 2], [], [1]] [[0, 0, 1]] []

def μgap : Fin 3 → List (Fin 1) := fun x => if x.val = 1 then [0] else []

/-- **Printed σ⁺ versus reflexive σ*.**  `Hgap` passes the printed strict check but not the
reflexive one; its meaning is a single degenerate pair whose two entries coincide. -/
theorem sigmaPlus_degenerate :
    Hgap.acyclicCheck = true ∧ Hgap.disjointSource = true ∧ Hgap.disjointStar = false ∧
    Hgap.atomicDisjoint μgap = true ∧ ordMeaning Hgap μgap 0 = [.tup [.atom 0, .atom 0]] := by
  decide

/-- Three components of blob 0, with atomic blob 1 in component 0 and also below blob 3
(component 1). -/
def Hm : FinHigraph 4 := FinHigraph.mk' 4 [[1, 3, 2], [], [], [1, 2]] [[0, 0, 2, 1]] []

def μm : Fin 4 → List (Fin 2) := fun x =>
  if x.val = 1 then [0] else if x.val = 2 then [1] else []

/-- Under the printed clause the label-ordered meaning keeps `(0, 0, 1)` and `(0, 1, 1)` apart. -/
theorem ordered_triples_distinct :
    Hm.disjointSource = true ∧ Hm.disjointStar = false ∧
    (ordMeaning Hm μm 0).dedup.length = 2 ∧
    OrdMeans Hm μm 0 (.tup [.atom 0, .atom 0, .atom 1]) ∧
    OrdMeans Hm μm 0 (.tup [.atom 0, .atom 1, .atom 1]) := by
  have h : Hm.acyclicCheck = true := by decide
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;> rw [← mem_ordMeaning Hm μm h] <;> decide

/-! ## Edges are not a relation on meanings -/

/-- Blob 0 has the atomic subblobs 1 and 2 in one component; the only edge is `0 → 1`; the model
puts one element in blob 1 and none in blob 2. -/
def Hedge : FinHigraph 3 := FinHigraph.mk' 3 [[1, 2], [], []] [] [(0, 1)]

def μedge : Fin 3 → List (Fin 1) := fun x => if x.val = 1 then [0] else []

/-- **Equal meanings, different edges.**  In this presentation blobs 0 and 1 have the same
(label-ordered) meaning, `0 → 1` is an edge and `1 → 1` is not: edges are not a function of
meanings.  This is the finite counterpart of `Cascade.PriorArt.Harel.CounterEM`, where it follows
that no relation on meanings satisfies the clause defining Harel's `E_M`
(`Cascade.PriorArt.Harel.CounterEM.no_induced_relation`). -/
theorem edge_not_function_of_meaning :
    Hedge.acyclicCheck = true ∧ Hedge.disjointSource = true ∧ Hedge.atomicDisjoint μedge = true ∧
    ordMeaning Hedge μedge 0 = ordMeaning Hedge μedge 1 ∧
    ((0 : Fin 3), (1 : Fin 3)) ∈ Hedge.edge ∧ ((1 : Fin 3), (1 : Fin 3)) ∉ Hedge.edge := by
  decide

end Cascade.FinHigraph.Separations
