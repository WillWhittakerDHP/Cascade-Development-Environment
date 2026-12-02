import Cascade.FinHigraph.Meaning

/-!
# Cascade.Examples.Organization — finite higraph presentations and what they show

Each presentation below is small enough for every claim to be decided by the kernel.  Blob names
in comments (Heater, Fuel, Vent, Gas, …) are labels only; nothing physical is assumed of them.

| example | structure | what it establishes |
|---|---|---|
| `Hx` | Sys ⊇ {Heater, Fixtures, Bath}; Heater partitioned into Fuel {Gas, Electric} ∣ Vent {Atm, Power}; Tub below both Fixtures and Bath | nesting and overlap (`Hx_nesting`); π is observed by the meaning (`pi_observed`); element versus constituent (`element_vs_constituent`); bounded blob reachability (`Hx_reach`) |
| `Hn` | a product nested inside a product | nested products stay nested (`nested_product_means`) |
| `Hcyc`, `Hover`, `μbad` | a σ-cycle; cross-component overlap; overlapping atomic values | rejected by the checks (`Hcyc_rejected`, `Hover_rejected`, `μbad_rejected`) |
| `Halias` | descriptions encoded as extra atomic blobs | violates atomic disjointness (`alias_encoding_violates_disjointness`); descriptions are a separate layer that may co-refer (`coref_legal`) |

The three presentations that separate Cascade's finite notions from Harel's definitions — `Hgap`,
`Hm` and `Hedge` — are `Cascade.FinHigraph.Separations`.
-/

namespace Cascade.Examples.Organization
open Cascade Cascade.FinHigraph

/-- Blobs: 0 Sys, 1 Heater (partitioned: Fuel {3 Gas, 4 Electric} | Vent {5 Atm, 6 Power}),
2 Fixtures {7 Sink, 8 Tub}, 9 Bath {8 Tub, 10 Shower} (overlaps Fixtures in 8); edges 9→1, 1→2. -/
def Hx : FinHigraph 11 :=
  FinHigraph.mk' 11 [[1, 2, 9], [3, 4, 5, 6], [7, 8], [], [], [], [], [], [], [8, 10], []]
    [[], [0, 0, 0, 0, 0, 1, 1]] [(9, 1), (1, 2)]

/-- A model of `Hx` over the domain `Fin 8`. -/
def μx : Fin 11 → List (Fin 8) := fun x =>
  match x.val with
  | 3 => [0] | 4 => [1] | 5 => [2] | 6 => [3] | 7 => [4] | 8 => [5] | 10 => [6, 7]
  | _ => []

theorem Hx_checks :
    Hx.acyclicCheck = true ∧ Hx.disjointSource = true ∧ Hx.disjointStar = true ∧
      Hx.atomicDisjoint μx = true := by
  decide

/-- σ is nested and overlapping: Tub (8) lies below Fixtures (2), Bath (9) and Sys (0), and not
below the Heater (1). -/
theorem Hx_nesting : Hx.descendantBlob 0 8 = true ∧ Hx.descendantBlob 2 8 = true ∧
    Hx.descendantBlob 9 8 = true ∧ Hx.descendantBlob 1 8 = false := by decide

theorem Hx_heater_partitioned : Hx.partitioned 1 = true ∧ Hx.labels 1 = [0, 1] := by decide

/-- **π is observed by the meaning.**  The Heater means Fuel × Vent pairs, so the domain element
0 (Gas) is *not* an element of its meaning; collapsing π to one component turns the meaning into
a union, and 0 becomes an element. -/
theorem pi_observed :
    ¬ OrdMeans Hx μx 1 (.atom 0) ∧ OrdMeans Hx.collapse μx 1 (.atom 0) ∧
    OrdMeans Hx μx 1 (.tup [.atom 0, .atom 2]) ∧
      ¬ OrdMeans Hx.collapse μx 1 (.tup [.atom 0, .atom 2]) := by
  have h1 : Hx.acyclicCheck = true := by decide
  have h2 : Hx.collapse.acyclicCheck = true := by decide
  rw [← mem_ordMeaning Hx μx h1, ← mem_ordMeaning Hx.collapse μx h2, ← mem_ordMeaning Hx μx h1,
    ← mem_ordMeaning Hx.collapse μx h2]
  decide

/-- The Heater's meaning has 2 × 2 tuples; Sys is the union of those 4 tuples and the 4 domain
elements of Fixtures and Bath. -/
theorem Hx_counts :
    (ordMeaning Hx μx 1).dedup.length = 4 ∧ (ordMeaning Hx μx 0).dedup.length = 8 := by
  decide

/-- **Element versus constituent.**  The Gas element 0 is a constituent of the Heater but not an
element of its (product) meaning. -/
theorem element_vs_constituent :
    ConstituentOf Hx μx 1 0 ∧ ¬ OrdMeans Hx μx 1 (.atom 0) := by
  refine ⟨⟨3, Relation.ReflTransGen.single (show (3 : Fin 11) ∈ Hx.sub 1 by decide), by decide,
    by decide⟩, ?_⟩
  exact pi_observed.1

/-- In the union region below Fixtures (blob 2) the two readings agree for every element. -/
theorem fixtures_union_region (b : Fin 8) :
    OrdMeans Hx μx 2 (.atom b) ↔ ConstituentOf Hx μx 2 b := by
  apply means_atom_iff_constituent_of_unpartitioned
  intro y hy
  have : y = 2 ∨ y = 7 ∨ y = 8 := by
    induction hy with
    | refl => exact Or.inl rfl
    | @tail u v _ hst ih =>
      have hv : v ∈ Hx.sub u := hst
      rcases ih with rfl | rfl | rfl
      · clear hst; revert v; decide
      · clear hst; revert v; decide
      · clear hst; revert v; decide
  rcases this with rfl | rfl | rfl <;> decide

/-- Bounded blob reachability along `E` (exact by `reachWithin_iff`): Bath reaches Fixtures in
two edges and not in one; Fixtures does not reach Bath. -/
theorem Hx_reach : Hx.reachWithin 1 9 2 = false ∧ Hx.reachWithin 2 9 2 = true ∧
    Hx.reachWithin 5 2 9 = false := by decide

/-! ## Nested products -/

/-- Blob 0 = (blob 1 ⊗ blob 2), blob 1 = (3 ⊗ 4). -/
def Hn : FinHigraph 5 :=
  FinHigraph.mk' 5 [[1, 2], [3, 4], [], [], []] [[0, 0, 1], [0, 0, 0, 0, 1]] []

def μn : Fin 5 → List (Fin 3) := fun x =>
  match x.val with | 2 => [0] | 3 => [1] | 4 => [2] | _ => []

theorem nested_product :
    Hn.acyclicCheck = true ∧ Hn.disjointStar = true ∧ Hn.flatOrth = false ∧
    ordMeaning Hn μn 0 = [.tup [.tup [.atom 1, .atom 2], .atom 0]] := by decide

/-- **Nested products stay nested**: the meaning of blob 0 is the pair whose first entry is the
pair `(1, 2)`, not the flat triple `(1, 2, 0)`. -/
theorem nested_product_means :
    OrdMeans Hn μn 0 (.tup [.tup [.atom 1, .atom 2], .atom 0]) ∧
    ¬ OrdMeans Hn μn 0 (.tup [.atom 1, .atom 2, .atom 0]) := by
  have h : Hn.acyclicCheck = true := by decide
  rw [← mem_ordMeaning Hn μn h, ← mem_ordMeaning Hn μn h]; decide

/-! ## Rejected structures -/

/-- A σ-cycle `0 → 1 → 0`. -/
def Hcyc : FinHigraph 2 := FinHigraph.mk' 2 [[1], [0]] [] []

theorem Hcyc_rejected : Hcyc.acyclicCheck = false := by decide

/-- Forbidden cross-component overlap: blob 3 lies under both orthogonal components 1 and 2 of 0. -/
def Hover : FinHigraph 4 := FinHigraph.mk' 4 [[1, 2], [3], [3], []] [[0, 0, 1]] []

theorem Hover_rejected : Hover.acyclicCheck = true ∧ Hover.disjointSource = false := by decide

/-- Overlapping atomic values (Gas and Electric share the element 0). -/
def μbad : Fin 11 → List (Fin 8) := fun x => if x.val = 3 ∨ x.val = 4 then [0] else μx x

theorem μbad_rejected : Hx.atomicDisjoint μbad = false := by decide

/-! ## Descriptions are not blobs -/

/-- Encoding two descriptions as two extra *atomic blobs* that both contain the Gas element 0. -/
def Halias : FinHigraph 13 :=
  FinHigraph.mk' 13
    [[1, 2, 9, 11, 12], [3, 4, 5, 6], [7, 8], [], [], [], [], [], [], [8, 10], [], [], []]
    [[], [0, 0, 0, 0, 0, 1, 1]] [(9, 1), (1, 2)]

def μalias : Fin 13 → List (Fin 8) := fun x =>
  match x.val with
  | 3 => [0] | 4 => [1] | 5 => [2] | 6 => [3] | 7 => [4] | 8 => [5] | 10 => [6, 7]
  | 11 => [0] | 12 => [0] | _ => []

/-- Encoding descriptions as atomic blobs violates atomic disjointness. -/
theorem alias_encoding_violates_disjointness : Halias.atomicDisjoint μalias = false := by
  decide

/-- An interpreted world over a fixed presentation: a model `μ` and a *partial* reference map
from description tokens to domain elements.  Descriptions are not blobs. -/
structure Interp (n : ℕ) (Δ D : Type) where
  μ : Fin n → List D
  ref : Δ → Option D

/-- Two descriptions (tokens 0 and 1) both refer to the Gas element 0. -/
def coref : Interp 11 (Fin 2) (Fin 8) := ⟨μx, fun _ => some 0⟩

/-- With a separate reference layer, two descriptions co-refer without any change to the model,
which stays atomically disjoint. -/
theorem coref_legal :
    Hx.atomicDisjoint coref.μ = true ∧ coref.ref 0 = coref.ref 1 ∧
    Halias.atomicDisjoint μalias = false := by decide

end Cascade.Examples.Organization
