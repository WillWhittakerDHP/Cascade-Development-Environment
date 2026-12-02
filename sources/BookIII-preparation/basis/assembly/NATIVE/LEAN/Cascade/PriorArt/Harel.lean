import Mathlib.Order.Setoid.Partition
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Cascade.PriorArt.Harel — higraphs and their models, as Harel defines them

Source: D. Harel, *On Visual Formalisms*, Communications of the ACM 31(5), 514–530 (1988),
DOI 10.1145/42411.42414, appendix "Formal Definition of Higraphs" (printed pp. 528–529), and the
discussion of Fig. 5 in the body text (p. 517).  This module states Harel's definitions in his
notation and makes no encoding choice: blobs form an arbitrary type, `σ` returns sets, and `π(x)`
is an equivalence relation (a Mathlib `Setoid`) on `σ(x)`.  It imports only Mathlib.

**Harel's definitions, as formalized here.**

* A higraph is a quadruple `H = (B, σ, π, E)` (`Higraph`): `B` a finite set of *blobs* (finiteness
  is a hypothesis `[Finite B]` where it is used), `σ : B → 2^B` the immediate subblobs,
  `π(x)` an equivalence relation on `σ(x)` for each `x`, and `E ⊆ B × B` the edges.
* `σ⁰(x) = {x}`, `σⁱ(x) = ⋃_{y ∈ σ^{i-1}(x)} σ(y)` for `i ≥ 1` (`sigmaPow`), `σ⁺(x) = ⋃_{i ≥ 1} σⁱ(x)`
  (`sigmaPlus`, strict descendants); `σ` is restricted so that `x ∉ σ⁺(x)` (`CycleFree`).
  This module also defines the reflexive variant `σ*(x) = ⋃_{i ≥ 0} σⁱ(x)` (`sigmaStar`), which
  the appendix does not print; it is used only where named.
* The classes of `π(x)` are the *orthogonal components* of `x`; `kₓ = 1` means that `x` is not
  partitioned into components.  `Partitioned H x` says that `x` has at least two components.
* For each `x`, no `y, z ∈ σ(x)` in different orthogonal components satisfy
  `σ⁺(y) ∩ σ⁺(z) ≠ ∅` (`OrthogonalDisjoint`).  The printed clause uses the **strict**
  descendants `σ⁺`.  Requiring disjoint *reflexive* descendants (`ReflexiveOrthogonalDisjoint`)
  is a different, strictly stronger condition: it implies the printed one
  (`orthogonalDisjoint_of_reflexive`), and a three-blob higraph satisfies the printed clause but
  not the reflexive one (`Cascade.Correspondence.Harel.reflexive_strictly_stronger`).
* The atomic blobs `A = {x ∈ B | σ(x) = ∅}` (`atoms`); finiteness and cycle-freeness make `A`
  nonempty for nonempty `B` (`atoms_nonempty`).
* A model `M = (D, μ)` (`Model`): a set `D` of unstructured elements and `μ : A → 2^D` with
  `μ(x) ∩ μ(y) = ∅` for distinct atomic `x, y`.
* The unordered Cartesian product of two sets, `S ⊗ T = {{s, t} | s ∈ S, t ∈ T}` (`uprod`).
* `E` induces a relation `E_M` on the meanings of blobs, by the printed clause
  `(μ(x), μ(y)) ∈ E_M` iff `(x, y) ∈ E`.  As the definition of a relation on meanings this clause
  can be met exactly when `E` is compatible with equality of meanings (`exists_inducesEdges_iff`);
  `EM` is the image of `E`, which meets it exactly then (`inducesEdges_EM_iff`), and `CounterEM`
  is a higraph where it cannot be met.  The body text leaves open what an edge says about the
  *elements* of the related meanings.

**The extension of `μ`, and how it is read here.**  The appendix extends `μ` from atomic blobs to
all blobs by the formula

  `μ(x) = ⊗_{i=1}^{kₓ} ( ⋃_{y ∈ πᵢ(x)} μ(y) )`,

where `π₁(x), …, π_{kₓ}(x)` are the orthogonal components of `x`; for `kₓ = 1` no product is
taken and `μ(x) = ⋃_{y ∈ σ(x)} μ(y)`.  The product `⊗` is printed as a binary operation on sets,
`S ⊗ T = {{s, t} | s ∈ S, t ∈ T}`; the body text (discussion of Fig. 5) says that it is unordered
and associative, so that an unordered triple `{c, k, m}` is not distinguished from the nested
`{c, {k, m}}`.  What a `kₓ`-fold product of sets of tuples is, and what happens to coinciding
entries, is not fixed by the notation.  This module fixes one reading and names it; the notation
does not force it:

* `SetMeans` — the **set-of-entries reading**: a product element is the *set* of its entries
  (so `{s, s} = {s}`, exactly as in the printed binary definition), and nested products are
  flattened (realizing the stated associativity).  Under this reading tuple entries carry no
  component of origin and coinciding entries collapse.

The union clause is unambiguous; on regions without partitioned blobs `SetMeans` is the union of
`μ` over the atomic blobs below (`setMeans_atom_iff_of_unpartitioned`), and such a region has no
tuple values (`setMeans_atom_of_unpartitioned`).  Other readings of the product — ordered tuples,
or multisets of entries — are not Harel's text; Cascade's label-ordered meaning
(`Cascade.FinHigraph.OrdMeans`) is one of them: flattening it gives exactly the set-of-entries
reading, for every finite presentation, and the flattening is not injective
(`Cascade.Correspondence.Harel.setMeans_iff_exists_ordMeans` and the discriminating examples
there).
-/

namespace Cascade.PriorArt.Harel

universe u v

/-- A higraph `H = (B, σ, π, E)` [Harel 1988, appendix]. -/
structure Higraph (B : Type u) where
  /-- immediate subblobs -/
  σ : B → Set B
  /-- the partition of `σ(x)` into orthogonal components -/
  π : (x : B) → Setoid (σ x)
  /-- edges -/
  E : Set (B × B)

variable {B : Type u} (H : Higraph B)

/-! ## Descendants -/

/-- `σ⁰(x) = {x}`, `σ^{i+1}(x) = ⋃_{y ∈ σⁱ(x)} σ(y)`. -/
def sigmaPow : ℕ → B → Set B
  | 0, x => {x}
  | i + 1, x => {z | ∃ y ∈ sigmaPow i x, z ∈ H.σ y}

/-- Strict descendants `σ⁺(x) = ⋃_{i ≥ 1} σⁱ(x)`. -/
def sigmaPlus (x : B) : Set B := {z | ∃ i, 1 ≤ i ∧ z ∈ sigmaPow H i x}

/-- Reflexive descendants `σ*(x) = ⋃_{i ≥ 0} σⁱ(x)` (notation of this work; not printed by the
source). -/
def sigmaStar (x : B) : Set B := {z | ∃ i, z ∈ sigmaPow H i x}

/-- Harel's restriction on `σ`: no blob is its own strict descendant. -/
def CycleFree : Prop := ∀ x, x ∉ sigmaPlus H x

/-- One σ step, as a relation: `child x y` iff `y ∈ σ(x)`. -/
def child (x y : B) : Prop := y ∈ H.σ x

theorem transGen_of_mem_sigmaPow_succ : ∀ (i : ℕ) {x z : B},
    z ∈ sigmaPow H (i + 1) x → Relation.TransGen (child H) x z
  | 0, x, z, h => by
    obtain ⟨y, hy, hz⟩ := h
    have : y = x := hy
    subst this
    exact Relation.TransGen.single hz
  | i + 1, x, z, h => by
    obtain ⟨y, hy, hz⟩ := h
    exact Relation.TransGen.tail (transGen_of_mem_sigmaPow_succ i hy) hz

theorem exists_sigmaPow_of_transGen {x z : B} (h : Relation.TransGen (child H) x z) :
    ∃ i, z ∈ sigmaPow H (i + 1) x := by
  induction h with
  | single hz => exact ⟨0, x, Set.mem_singleton x, hz⟩
  | tail _ hyz ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, _, hi, hyz⟩

/-- `σ⁺` is the transitive closure of one σ step. -/
theorem mem_sigmaPlus_iff (x z : B) : z ∈ sigmaPlus H x ↔ Relation.TransGen (child H) x z := by
  constructor
  · rintro ⟨i, hi, hz⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact transGen_of_mem_sigmaPow_succ H j hz
  · intro h
    obtain ⟨i, hi⟩ := exists_sigmaPow_of_transGen H h
    exact ⟨i + 1, by omega, hi⟩

/-- `σ*` is the reflexive–transitive closure of one σ step. -/
theorem mem_sigmaStar_iff (x z : B) :
    z ∈ sigmaStar H x ↔ Relation.ReflTransGen (child H) x z := by
  rw [Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro ⟨i, hz⟩
    cases i with
    | zero => exact Or.inl hz
    | succ j => exact Or.inr (transGen_of_mem_sigmaPow_succ H j hz)
  · rintro (rfl | h)
    · exact ⟨0, Set.mem_singleton _⟩
    · obtain ⟨i, hi⟩ := exists_sigmaPow_of_transGen H h
      exact ⟨i + 1, hi⟩

theorem sigmaStar_eq_insert (x : B) : sigmaStar H x = insert x (sigmaPlus H x) := by
  ext z
  rw [mem_sigmaStar_iff, Set.mem_insert_iff, mem_sigmaPlus_iff]
  exact Relation.reflTransGen_iff_eq_or_transGen

/-- **Strict and reflexive descendants differ** at every blob of a cycle-free higraph:
`x ∈ σ*(x)` always, `x ∉ σ⁺(x)`. -/
theorem sigmaPlus_ne_sigmaStar (hA : CycleFree H) (x : B) : sigmaPlus H x ≠ sigmaStar H x := by
  intro h
  have hx : x ∈ sigmaStar H x := ⟨0, Set.mem_singleton x⟩
  rw [← h] at hx
  exact hA x hx

/-! ## Orthogonal components -/

/-- `y` and `z` are immediate subblobs of `x` in the same orthogonal component. -/
def SameComponent (x y z : B) : Prop :=
  ∃ (hy : y ∈ H.σ x) (hz : z ∈ H.σ x), H.π x ⟨y, hy⟩ ⟨z, hz⟩

/-- The orthogonal components `π₁(x), …, π_{kₓ}(x)` of `x`, as sets of blobs. -/
def components (x : B) : Set (Set B) := (Set.image Subtype.val) '' (H.π x).classes

/-- The orthogonal components partition `σ(x)` (Mathlib's `IsPartition`, on the subtype). -/
theorem components_isPartition (x : B) : Setoid.IsPartition (H.π x).classes :=
  Setoid.isPartition_classes _

/-- `x` is partitioned: it has at least two orthogonal components (`kₓ ≥ 2`). -/
def Partitioned (x : B) : Prop := ∃ y z : H.σ x, ¬ H.π x y z

/-- **Harel's printed clause**: subblobs in different orthogonal components have disjoint strict
descendants. -/
def OrthogonalDisjoint : Prop :=
  ∀ x y z, y ∈ H.σ x → z ∈ H.σ x → ¬ SameComponent H x y z →
    Disjoint (sigmaPlus H y) (sigmaPlus H z)

/-- The reflexive variant: subblobs in different orthogonal components have disjoint
reflexive descendants. -/
def ReflexiveOrthogonalDisjoint : Prop :=
  ∀ x y z, y ∈ H.σ x → z ∈ H.σ x → ¬ SameComponent H x y z →
    Disjoint (sigmaStar H y) (sigmaStar H z)

/-- The reflexive condition implies the printed one. -/
theorem orthogonalDisjoint_of_reflexive (h : ReflexiveOrthogonalDisjoint H) :
    OrthogonalDisjoint H := by
  intro x y z hy hz hc
  have := h x y z hy hz hc
  rw [sigmaStar_eq_insert, sigmaStar_eq_insert] at this
  exact Disjoint.mono (Set.subset_insert _ _) (Set.subset_insert _ _) this

/-! ## Atomic blobs -/

/-- Harel's atomic blobs `A = {x | σ(x) = ∅}`. -/
def atoms : Set B := {x | H.σ x = ∅}

/-- **Harel's remark:** in a finite, nonempty, cycle-free higraph the set of atomic blobs is
nonempty. -/
theorem atoms_nonempty [Finite B] [Nonempty B] (hc : CycleFree H) : (atoms H).Nonempty := by
  have : IsTrans B (Function.swap (Relation.TransGen (child H))) :=
    ⟨fun a b c hab hbc => Relation.TransGen.trans hbc hab⟩
  have : Std.Irrefl (Function.swap (Relation.TransGen (child H))) :=
    ⟨fun a h => hc a ((mem_sigmaPlus_iff H a a).mpr h)⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl
    (Function.swap (Relation.TransGen (child H)))
  obtain ⟨m, -, hm⟩ := wf.has_min Set.univ ⟨Classical.arbitrary B, trivial⟩
  refine ⟨m, ?_⟩
  show H.σ m = ∅
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  exact hm y trivial (Relation.TransGen.single hy)

/-- An atomic blob has no orthogonal components and is not partitioned. -/
theorem not_partitioned_of_atom {x : B} (hx : x ∈ atoms H) : ¬ Partitioned H x := by
  rintro ⟨⟨y, hy⟩, -, -⟩
  have hx' : H.σ x = ∅ := hx
  rw [hx'] at hy
  exact hy

/-! ## Models -/

/-- A model `M = (D, μ)` of `H`: `μ` assigns a subset of `D` to every **atomic** blob, with
disjoint values on distinct atomic blobs. -/
structure Model (D : Type v) where
  μ : atoms H → Set D
  disjoint : ∀ a b : atoms H, a ≠ b → Disjoint (μ a) (μ b)

/-! ## The unordered Cartesian product -/

/-- Harel's `S ⊗ T = {{s, t} | s ∈ S, t ∈ T}`. -/
def uprod {α : Type v} (S T : Set α) : Set (Set α) := {u | ∃ s ∈ S, ∃ t ∈ T, u = {s, t}}

/-- `⊗` is unordered: `S ⊗ T = T ⊗ S`. -/
theorem uprod_comm {α : Type v} (S T : Set α) : uprod S T = uprod T S := by
  ext u
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩; exact ⟨t, ht, s, hs, Set.pair_comm s t⟩
  · rintro ⟨t, ht, s, hs, rfl⟩; exact ⟨s, hs, t, ht, Set.pair_comm t s⟩

/-- Taken literally, a pair with coinciding entries is a one-element set. -/
theorem uprod_diag {α : Type v} (s : α) : ({s} : Set α) ∈ uprod {s} {s} :=
  ⟨s, rfl, s, rfl, (Set.pair_eq_singleton s).symm⟩

/-! ## The set-of-entries reading of the meaning of compound blobs -/

variable {D : Type v}

/-- Meaning values under the set-of-entries reading: a domain element, or an unordered tuple
represented by its set of entries. -/
inductive SVal (D : Type v) where
  | atom (d : D)
  | tuple (s : Set D)

/-- The entries contributed by a value to an enclosing tuple (flattening). -/
def SVal.entries : SVal D → Set D
  | .atom d => {d}
  | .tuple s => s

/-- **The set-of-entries reading of Harel's extension of `μ`.**  An atomic blob means its `μ`;
an unpartitioned compound blob means the union of its subblobs' meanings; a partitioned blob
means the set of unordered tuples obtained by choosing, for every orthogonal component, one
value from the meaning of one of its blobs, where a tuple is the set of the chosen values'
entries (flattened). -/
inductive SetMeans (M : Model H D) : B → SVal D → Prop
  | atom {x : B} (hx : x ∈ atoms H) {d : D} (hd : d ∈ M.μ ⟨x, hx⟩) : SetMeans M x (.atom d)
  | union {x y : B} {v : SVal D} (hx : x ∉ atoms H) (hnp : ¬ Partitioned H x)
      (hy : y ∈ H.σ x) (hv : SetMeans M y v) : SetMeans M x v
  | product {x : B} (hp : Partitioned H x) (rep : Quotient (H.π x) → H.σ x)
      (hrep : ∀ C, Quotient.mk _ (rep C) = C) (pick : Quotient (H.π x) → SVal D)
      (hm : ∀ C, SetMeans M (rep C).1 (pick C)) :
      SetMeans M x (.tuple (⋃ C, (pick C).entries))

/-- The meaning of a blob under the set-of-entries reading, as a set of values. -/
def meaningSet (M : Model H D) (x : B) : Set (SVal D) := {v | SetMeans H M x v}

/-- In a region without partitioned blobs every value is a domain element. -/
theorem setMeans_atom_of_unpartitioned (M : Model H D) {x : B} {v : SVal D}
    (h : SetMeans H M x v)
    (hreg : ∀ y, Relation.ReflTransGen (child H) x y → ¬ Partitioned H y) :
    ∃ d, v = .atom d := by
  induction h with
  | atom _ _ => exact ⟨_, rfl⟩
  | union _ _ hy _ ih =>
    exact ih (fun z hz => hreg z (Relation.ReflTransGen.head hy hz))
  | product hp _ _ _ _ _ => exact absurd hp (hreg _ Relation.ReflTransGen.refl)

/-- **The union clause.**  In a region without partitioned blobs, a domain element belongs to
the meaning of `x` iff it lies in `μ` of an atomic blob in `σ*(x)`. -/
theorem setMeans_atom_iff_of_unpartitioned (M : Model H D) {x : B} {d : D}
    (hreg : ∀ y, Relation.ReflTransGen (child H) x y → ¬ Partitioned H y) :
    SetMeans H M x (.atom d) ↔
      ∃ a : atoms H, Relation.ReflTransGen (child H) x a.1 ∧ d ∈ M.μ a := by
  constructor
  · intro h
    suffices key : ∀ x' (v : SVal D), SetMeans H M x' v → ∀ d', v = .atom d' →
        ∃ a : atoms H, Relation.ReflTransGen (child H) x' a.1 ∧ d' ∈ M.μ a by
      exact key x _ h d rfl
    intro x' v hv
    induction hv with
    | atom hx hd => intro d' e; cases e; exact ⟨⟨_, hx⟩, Relation.ReflTransGen.refl, hd⟩
    | union _ _ hy _ ih =>
      intro d' e
      obtain ⟨a, ha, hda⟩ := ih d' e
      exact ⟨a, Relation.ReflTransGen.head hy ha, hda⟩
    | product _ _ _ _ _ _ => intro d' e; cases e
  · rintro ⟨⟨a, haA⟩, ha, hd⟩
    revert hreg
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact SetMeans.atom haA hd
    | @head x₀ y₀ hxy _ ih =>
      intro hreg
      have hx₀ : x₀ ∉ atoms H := by
        intro hA
        have : H.σ x₀ = ∅ := hA
        have hy : y₀ ∈ H.σ x₀ := hxy
        rw [this] at hy
        exact hy
      exact SetMeans.union hx₀ (hreg x₀ Relation.ReflTransGen.refl) hxy
        (ih (fun z hz => hreg z (Relation.ReflTransGen.head hxy hz)))

/-- At a partitioned blob every value is a tuple. -/
theorem setMeans_tuple_of_partitioned (M : Model H D) {x : B} (hp : Partitioned H x)
    {v : SVal D} (h : SetMeans H M x v) : ∃ s, v = .tuple s := by
  cases h with
  | atom hx _ => exact absurd hp (not_partitioned_of_atom H hx)
  | union _ hnp _ _ => exact absurd hp hnp
  | product _ _ _ _ _ => exact ⟨_, rfl⟩

/-! ## The relation that `E` induces on meanings

Harel defines `E_M` on the meanings of blobs by the printed clause

  `(μ(x), μ(y)) ∈ E_M` **iff** `(x, y) ∈ E`.

Read as the definition of a relation on (untagged) meanings, the clause can be satisfied only if
`E` is compatible with equality of meanings: two blobs with the same meaning must have the same
edges (`EdgeCompatible`).  The relation formalized here, `EM`, is the **image** of `E` under
`x ↦ μ(x)`; it always contains the image of every edge (`em_of_edge`), it satisfies the printed
clause exactly when `E` is compatible (`inducesEdges_EM_iff`), and some relation satisfies the
clause exactly when `E` is compatible (`exists_inducesEdges_iff`).  Injectivity of the meaning map is
a sufficient condition (`edgeCompatible_of_injective`).  Without compatibility the converse of
`em_of_edge` fails: in `CounterEM` a blob and one of its subblobs have the same meaning in a model
whose other atomic meaning is empty, the edge `0 → 1` is present and `1 → 1` is not, and no relation
on meanings satisfies the clause (`CounterEM.em_not_edge`, `CounterEM.no_induced_relation`).
`EdgeCompatible` and `InducesEdges` are stated for `meaningSet`, i.e. under the set-of-entries
reading; at unpartitioned blobs that reading is the union clause, so the countermodel does not
depend on the reading.  Tagging each meaning with its blob,
`EMtag` relates pairs `(x, μ(x))` and satisfies the clause for every higraph (`emTag_iff`); it is a
relation on blob-tagged meanings, not on meanings.  Nothing here assigns a meaning to edges at the
level of elements. -/

/-- `E_M` as the image of the edge relation: `(S, T) ∈ EM` iff `S = μ(x)`, `T = μ(y)` for some
edge `(x, y) ∈ E`. -/
def EM (M : Model H D) : Set (Set (SVal D) × Set (SVal D)) :=
  {p | ∃ x y, (x, y) ∈ H.E ∧ p = (meaningSet H M x, meaningSet H M y)}

/-- Harel's printed clause, as a property of a relation `R` on meanings. -/
def InducesEdges (M : Model H D) (R : Set (Set (SVal D) × Set (SVal D))) : Prop :=
  ∀ x y, (meaningSet H M x, meaningSet H M y) ∈ R ↔ (x, y) ∈ H.E

/-- `E` is compatible with equality of meanings: blobs with equal meanings have equal edges. -/
def EdgeCompatible (M : Model H D) : Prop :=
  ∀ x y x' y', meaningSet H M x = meaningSet H M x' → meaningSet H M y = meaningSet H M y' →
    (x, y) ∈ H.E → (x', y') ∈ H.E

/-- **Forward direction**: every edge induces a pair of related meanings. -/
theorem em_of_edge (M : Model H D) {x y : B} (h : (x, y) ∈ H.E) :
    (meaningSet H M x, meaningSet H M y) ∈ EM H M :=
  ⟨x, y, h, rfl⟩

/-- **The conditional biconditional**: under compatibility, `EM` relates the meanings of `x` and
`y` exactly when `(x, y)` is an edge. -/
theorem em_iff_of_compatible (M : Model H D) (hc : EdgeCompatible H M) (x y : B) :
    (meaningSet H M x, meaningSet H M y) ∈ EM H M ↔ (x, y) ∈ H.E := by
  refine ⟨?_, em_of_edge H M⟩
  rintro ⟨x', y', h, e⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact hc x' y' x y e1.symm e2.symm h

/-- `EM` satisfies the printed clause exactly when `E` is compatible. -/
theorem inducesEdges_EM_iff (M : Model H D) : InducesEdges H M (EM H M) ↔ EdgeCompatible H M := by
  refine ⟨fun hR x y x' y' e1 e2 h => ?_, fun hc => em_iff_of_compatible H M hc⟩
  have := (hR x y).mpr h
  rw [e1, e2] at this
  exact (hR x' y').mp this

/-- **Some** relation on meanings satisfies the printed clause exactly when `E` is compatible. -/
theorem exists_inducesEdges_iff (M : Model H D) :
    (∃ R, InducesEdges H M R) ↔ EdgeCompatible H M := by
  refine ⟨fun ⟨R, hR⟩ x y x' y' e1 e2 h => ?_, fun hc => ⟨EM H M, em_iff_of_compatible H M hc⟩⟩
  have := (hR x y).mpr h
  rw [e1, e2] at this
  exact (hR x' y').mp this

/-- A sufficient condition: distinct blobs have distinct meanings. -/
theorem edgeCompatible_of_injective (M : Model H D) (h : Function.Injective (meaningSet H M)) :
    EdgeCompatible H M := by
  intro x y x' y' e1 e2 hxy
  rw [← h e1, ← h e2]
  exact hxy

/-- Meanings tagged with their blobs. -/
def EMtag (M : Model H D) : Set ((B × Set (SVal D)) × (B × Set (SVal D))) :=
  {p | ∃ x y, (x, y) ∈ H.E ∧ p = ((x, meaningSet H M x), (y, meaningSet H M y))}

/-- On blob-tagged meanings the printed clause holds for every higraph and model. -/
theorem emTag_iff (M : Model H D) (x y : B) :
    ((x, meaningSet H M x), (y, meaningSet H M y)) ∈ EMtag H M ↔ (x, y) ∈ H.E := by
  constructor
  · rintro ⟨x', y', h, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, -⟩, rfl, -⟩ := e
    exact h
  · exact fun h => ⟨x, y, h, rfl⟩

/-! ## A countermodel to the unconditional clause

Blob `0` has two atomic subblobs `1` and `2` in one orthogonal component; the only edge is `0 → 1`;
the model gives `μ(1) = {()}` and `μ(2) = ∅`.  Blobs `0` and `1` then have the same meaning, in this
model only: the coincidence comes from the empty atomic set `μ(2)` (the appendix allows empty
meanings), not from two contours drawn for one set.  There are no partitioned blobs, so the
countermodel does not depend on how products are read. -/

namespace CounterEM

def G : Higraph (Fin 3) where
  σ x := if x = 0 then {1, 2} else ∅
  π _ := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  E := {(0, 1)}

theorem atom_iff (z : Fin 3) : z ∈ atoms G ↔ z ≠ 0 := by
  show G.σ z = ∅ ↔ _
  fin_cases z <;> simp [G, Set.ext_iff] <;> decide

/-- The model: `μ(1) = {()}`, `μ(2) = ∅`. -/
def N : Model G Unit where
  μ a := if a.1 = 1 then Set.univ else ∅
  disjoint a b hab := by
    obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b
    simp only
    by_cases h1 : a = 1
    · by_cases h2 : b = 1
      · exact absurd (Subtype.ext (h1.trans h2.symm)) hab
      · simp [h2]
    · simp [h1]

theorem not_partitioned (x : Fin 3) : ¬ Partitioned G x := by
  rintro ⟨y, z, h⟩; exact h trivial

/-- Harel's restriction on `σ` holds. -/
theorem cycleFree : CycleFree G := by
  intro x hx
  rw [mem_sigmaPlus_iff] at hx
  have step : ∀ a b : Fin 3, child G a b → a = 0 ∧ b ≠ 0 := by
    intro a b hab
    have h' : b ∈ G.σ a := hab
    by_cases ha : a = 0
    · subst ha; simp [G] at h'; rcases h' with rfl | rfl <;> exact ⟨rfl, by decide⟩
    · simp [G, ha] at h'
  have key : ∀ a b, Relation.TransGen (child G) a b → a = 0 ∧ b ≠ 0 := by
    intro a b h
    induction h with
    | single hab => exact step _ _ hab
    | tail _ hbc ih => exact ⟨ih.1, (step _ _ hbc).2⟩
  obtain ⟨h0, h1⟩ := key x x hx
  exact h1 h0

/-- The printed orthogonal-disjointness clause holds. -/
theorem orthogonalDisjoint : OrthogonalDisjoint G := by
  intro x y z hy hz hc; exact absurd ⟨hy, hz, trivial⟩ hc

theorem meaning_one : meaningSet G N 1 = {SVal.atom ()} := by
  ext v; simp only [meaningSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := setMeans_atom_of_unpartitioned G N h (fun y _ => not_partitioned y); rfl
  · rintro rfl; exact SetMeans.atom ((atom_iff 1).2 (by decide)) (by simp [N])

/-- Blob `0` means what blob `1` means. -/
theorem meaning_zero : meaningSet G N 0 = {SVal.atom ()} := by
  ext v; simp only [meaningSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := setMeans_atom_of_unpartitioned G N h (fun y _ => not_partitioned y); rfl
  · rintro rfl
    exact SetMeans.union (fun h => (atom_iff 0).1 h rfl) (not_partitioned 0) (by simp [G])
      (SetMeans.atom ((atom_iff 1).2 (by decide)) (by simp [N]))

/-- **The converse of `em_of_edge` fails without compatibility**: `EM` relates the meaning of `1`
to itself, while `(1, 1)` is not an edge. -/
theorem em_not_edge :
    (meaningSet G N 1, meaningSet G N 1) ∈ EM G N ∧ (1, 1) ∉ G.E := by
  refine ⟨⟨0, 1, rfl, by rw [meaning_zero, meaning_one]⟩, ?_⟩
  simp [G]

/-- `E` is not compatible with equality of meanings here. -/
theorem not_compatible : ¬ EdgeCompatible G N := by
  intro hc
  have := hc 0 1 1 1 (by rw [meaning_zero, meaning_one]) rfl rfl
  simp [G] at this

/-- **No relation on meanings satisfies the printed clause** for this cycle-free, orthogonally
disjoint higraph with a disjoint atomic model. -/
theorem no_induced_relation : ¬ ∃ R, InducesEdges G N R := fun h =>
  not_compatible ((exists_inducesEdges_iff G N).mp h)

end CounterEM

end Cascade.PriorArt.Harel
