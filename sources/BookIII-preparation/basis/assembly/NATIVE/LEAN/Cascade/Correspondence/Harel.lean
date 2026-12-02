import Cascade.PriorArt.Harel
import Cascade.FinHigraph.Separations
import Mathlib.Data.Finset.Card

/-!
# Cascade.Correspondence.Harel — Cascade's finite presentation against Harel's definitions

Every finite presentation `H : Cascade.FinHigraph n` determines a higraph in Harel's sense,
`toSource H : Cascade.PriorArt.Harel.Higraph (Fin n)` (σ as sets, π as the kernel of the
component labelling on `σ(x)`, `E` as a set).  This module proves, clause by clause, what the
presentation preserves, what its executable checks establish, and where Cascade's
label-ordered meaning differs from Harel's unordered product.

**Faithful (proved equivalences).**

* `σ⁺` and `σ*` of the source are Cascade's `SubPlus` and `SubStar` (`mem_sigmaPlus_iff`,
  `mem_sigmaStar_iff`); cycle-freeness is `Acyclic` (`cycleFree_iff`), and a passing
  `acyclicCheck` decides it (`cycleFree_iff_check`); the executable `desc` is `σ⁺` under the
  check (`mem_desc_iff_sigmaPlus`).
* Orthogonal components are the classes of `comp x` on `σ(x)` (`sameComponent_iff`), and every
  equivalence relation on `σ(x)` arises from some labelling (`pi_presentation_complete`).
  `partitioned` decides `Partitioned` (`partitioned_iff`); `atomic` decides membership in `A`
  (`mem_atoms_iff`).
* Under the acyclicity check, `disjointSource` decides Harel's printed clause
  (`orthogonalDisjoint_iff`) and `disjointStar` decides the reflexive variant
  (`reflexiveOrthogonalDisjoint_iff`).  The reflexive clause is strictly stronger: a three-blob
  presentation satisfies the printed clause and not the reflexive one
  (`reflexive_strictly_stronger`).
* A list model with disjoint atomic values is a Harel model (`toModel`); in a region without
  partitioned blobs, Cascade's meaning and the set-of-entries reading agree on domain elements
  (`ordMeans_atom_iff_setMeans_of_unpartitioned`).

**The general correspondence (any nesting depth, any number of components).**  Flattening a
Cascade meaning value (`toSVal`: a tuple becomes the set of the domain elements occurring in it)
maps Cascade's label-ordered meaning **onto** the set-of-entries reading of Harel's meaning, for
every finite presentation (`setMeans_iff_exists_ordMeans`).  The map is not injective, so
Cascade's meaning refines the set-of-entries reading without coinciding with it.

**Qualified (ordered versus unordered products).**  At a blob with exactly two orthogonal
components, forgetting the order of Cascade's top-level meaning pairs gives exactly Harel's
unordered product `U₁ ⊗ U₂` of the component unions (`binary_forget_image`), where the `Uᵢ` are
sets of Cascade meaning values.  The forgetting map is injective exactly when the two unions share
at most one element (`means_forget_injOn_iff`); it is injective when they are disjoint
(`forget_injOn_of_disjoint`) and fails when both are `{0, 1}` (`forget_not_injOn`).  Two further
differences are exhibited on concrete presentations: Cascade keeps a degenerate pair `(a, a)` that
the set-of-entries reading collapses to `{a}` (`degenerate_pair_collapses`), and distinguishes
the triples `(0, 0, 1)` and `(0, 1, 1)` that the set-of-entries reading identifies
(`ordered_triples_identified`).  No reading of the source other than the set-of-entries reading
(for instance a multiset reading) is formalized, and no claim is made about which reading Harel
intended for coinciding entries.

**The edge countermodel, finitely.**  The finite presentation `Cascade.FinHigraph.Separations.Hedge`
has a cycle-free, orthogonally disjoint source with a disjoint atomic model in which no relation on
meanings satisfies the clause defining `E_M` (`hedge_no_induced_relation`), as in
`PriorArt.Harel.CounterEM`.

**Not asserted.**  Any element-level meaning of `E` (Harel's `E_M` relates meanings as wholes);
an identification of blobs with bearers or with descriptions.
-/

namespace Cascade.Correspondence.Harel

open Cascade Cascade.FinHigraph
open Cascade.PriorArt.Harel (sigmaPlus sigmaStar CycleFree SameComponent OrthogonalDisjoint
  ReflexiveOrthogonalDisjoint Partitioned atoms Model uprod SVal SetMeans child)

variable {n : ℕ} (H : FinHigraph n)

/-- The higraph in Harel's sense presented by `H`. -/
def toSource : PriorArt.Harel.Higraph (Fin n) where
  σ x := {y | y ∈ H.sub x}
  π x := Setoid.ker (fun y => H.comp x y.1)
  E := {e | e ∈ H.edge}

theorem child_iff (x y : Fin n) : child (toSource H) x y ↔ H.SubRel x y := Iff.rfl

/-! ## Descendants and cycle-freeness -/

/-- **σ⁺ of the source is Cascade's `SubPlus`.** -/
theorem mem_sigmaPlus_iff (x z : Fin n) : z ∈ sigmaPlus (toSource H) x ↔ H.SubPlus x z :=
  PriorArt.Harel.mem_sigmaPlus_iff (toSource H) x z

/-- **σ* of the source is Cascade's `SubStar`.** -/
theorem mem_sigmaStar_iff (x z : Fin n) : z ∈ sigmaStar (toSource H) x ↔ H.SubStar x z :=
  PriorArt.Harel.mem_sigmaStar_iff (toSource H) x z

/-- **Harel's cycle-freeness is Cascade's `Acyclic`.** -/
theorem cycleFree_iff : CycleFree (toSource H) ↔ H.Acyclic := by
  simp only [CycleFree, Acyclic, mem_sigmaPlus_iff]

/-- A passing acyclicity check establishes Harel's restriction on `σ`. -/
theorem cycleFree_of_check (h : H.acyclicCheck = true) : CycleFree (toSource H) :=
  (cycleFree_iff H).mpr (H.acyclic_of_check h)

/-- The acyclicity check decides Harel's restriction on `σ` exactly. -/
theorem cycleFree_iff_check : CycleFree (toSource H) ↔ H.acyclicCheck = true :=
  (cycleFree_iff H).trans H.acyclicCheck_iff.symm

/-- The executable descendant list is `σ⁺` on every presentation passing the check. -/
theorem mem_desc_iff_sigmaPlus (h : H.acyclicCheck = true) (x y : Fin n) :
    y ∈ H.desc x ↔ y ∈ sigmaPlus (toSource H) x := by
  rw [desc, H.mem_desc_iff h, mem_sigmaPlus_iff]

/-! ## Orthogonal components -/

theorem sameComponent_iff (x y z : Fin n) : SameComponent (toSource H) x y z ↔ H.piRel x y z := by
  constructor
  · rintro ⟨hy, hz, h⟩; exact ⟨hy, hz, h⟩
  · rintro ⟨hy, hz, h⟩; exact ⟨hy, hz, h⟩

/-- **The labelling presentation of π loses nothing:** every equivalence relation on `σ(x)` is
the kernel of some labelling `Fin n → ℕ`. -/
theorem pi_presentation_complete (x : Fin n) (r : Setoid {y // y ∈ H.sub x}) :
    ∃ c : Fin n → ℕ, ∀ a b : {y // y ∈ H.sub x}, c a.1 = c b.1 ↔ r a b := by
  classical
  let e := Fintype.equivFin (Quotient r)
  refine ⟨fun y => if h : y ∈ H.sub x then (e (Quotient.mk r ⟨y, h⟩)).val else 0, ?_⟩
  intro a b
  simp only [dite_eq_left a.2, dite_eq_left b.2]
  constructor
  · intro h
    have h1 : e (Quotient.mk r a) = e (Quotient.mk r b) := Fin.ext h
    exact Quotient.exact (e.injective h1)
  · intro h
    exact congrArg (fun q => (e q).val) (Quotient.sound h)

theorem two_le_dedup_length_iff (l : List ℕ) :
    2 ≤ l.dedup.length ↔ ∃ a ∈ l, ∃ b ∈ l, a ≠ b := by
  rw [← List.card_toFinset, show (2 ≤ l.toFinset.card) ↔ (1 < l.toFinset.card) from Iff.rfl,
    Finset.one_lt_card]
  simp only [List.mem_toFinset]

/-- **`partitioned` decides Harel's `Partitioned`** (at least two orthogonal components). -/
theorem partitioned_iff (x : Fin n) : Partitioned (toSource H) x ↔ H.partitioned x = true := by
  rw [FinHigraph.partitioned, decide_eq_true_iff, labels, two_le_dedup_length_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩, h⟩
    exact ⟨H.comp x y, List.mem_map.mpr ⟨y, hy, rfl⟩, H.comp x z,
      List.mem_map.mpr ⟨z, hz, rfl⟩, h⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
    exact ⟨⟨y, hy⟩, ⟨z, hz⟩, hab⟩

/-- **Atomic blobs.** -/
theorem mem_atoms_iff (x : Fin n) : x ∈ atoms (toSource H) ↔ H.sub x = [] := by
  show {y | y ∈ H.sub x} = ∅ ↔ H.sub x = []
  rw [Set.eq_empty_iff_forall_notMem, List.eq_nil_iff_forall_not_mem]
  rfl

/-- Harel's remark that `A` is nonempty, for every nonempty presentation passing the check. -/
theorem atoms_nonempty_of_check (h : H.acyclicCheck = true) (hn : 0 < n) :
    ∃ x, H.sub x = [] := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx⟩ := PriorArt.Harel.atoms_nonempty (toSource H) (cycleFree_of_check H h)
  exact ⟨x, (mem_atoms_iff H x).mp hx⟩

/-! ## The two disjointness clauses -/

/-- **`disjointSource` decides exactly Harel's printed (strict) clause**, under the check. -/
theorem orthogonalDisjoint_iff (h : H.acyclicCheck = true) :
    H.disjointSource = true ↔ OrthogonalDisjoint (toSource H) := by
  simp only [disjointSource, decide_eq_true_eq, OrthogonalDisjoint, Set.disjoint_left,
    sameComponent_iff]
  constructor
  · intro hd x y z hy hz hc a ha hb
    rw [← mem_desc_iff_sigmaPlus H h] at ha hb
    exact hd x y hy z hz (fun e => hc ⟨hy, hz, e⟩) a ha hb
  · intro hd x y hy z hz hc a ha hb
    rw [mem_desc_iff_sigmaPlus H h] at ha hb
    exact hd x y z hy hz (fun ⟨_, _, e⟩ => hc e) ha hb

theorem mem_sigmaStar_iff_mem_cons (h : H.acyclicCheck = true) (x a : Fin n) :
    a ∈ sigmaStar (toSource H) x ↔ a ∈ x :: H.desc x := by
  rw [mem_sigmaStar_iff, H.subStar_iff_mem_desc h]

/-- **`disjointStar` decides the reflexive clause**, under the check. -/
theorem reflexiveOrthogonalDisjoint_iff (h : H.acyclicCheck = true) :
    H.disjointStar = true ↔ ReflexiveOrthogonalDisjoint (toSource H) := by
  simp only [disjointStar, decide_eq_true_eq, ReflexiveOrthogonalDisjoint, Set.disjoint_left,
    sameComponent_iff]
  constructor
  · intro hd x y z hy hz hc a ha hb
    rw [mem_sigmaStar_iff_mem_cons H h] at ha hb
    exact hd x y hy z hz (fun e => hc ⟨hy, hz, e⟩) a ha hb
  · intro hd x y hy z hz hc a ha hb
    rw [← mem_sigmaStar_iff_mem_cons H h] at ha hb
    exact hd x y z hy hz (fun ⟨_, _, e⟩ => hc e) ha hb

/-- **The reflexive clause is strictly stronger than Harel's printed clause.**  The three-blob
presentation `Hgap` (blob 0 with subblobs 1 and 2 in different components, and 1 also below 2)
satisfies the printed clause and violates the reflexive one. -/
theorem reflexive_strictly_stronger :
    ∃ (B : Type) (G : PriorArt.Harel.Higraph B), CycleFree G ∧ OrthogonalDisjoint G ∧
      ¬ ReflexiveOrthogonalDisjoint G := by
  have hc : FinHigraph.Separations.Hgap.acyclicCheck = true := by decide
  refine ⟨Fin 3, toSource FinHigraph.Separations.Hgap, cycleFree_of_check _ hc,
    (orthogonalDisjoint_iff _ hc).mp (by decide), fun h => ?_⟩
  have := (reflexiveOrthogonalDisjoint_iff _ hc).mpr h
  revert this; decide

/-! ## Models -/

/-- A list model with disjoint atomic values is a model in Harel's sense. -/
def toModel {D : Type} (μ : Fin n → List D)
    (hdisj : ∀ x y : Fin n, H.sub x = [] → H.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y) :
    Model (toSource H) D where
  μ a := {d | d ∈ μ a.1}
  disjoint a b hab := by
    rw [Set.disjoint_left]
    intro d hda hdb
    exact hdisj a.1 b.1 ((mem_atoms_iff H _).mp a.2) ((mem_atoms_iff H _).mp b.2)
      (fun e => hab (Subtype.ext e)) d hda hdb

/-- **Union regions agree.**  Where no blob of `σ*(x)` is partitioned, a domain element belongs
to Cascade's meaning of `x` iff it belongs to the source meaning (both are the union of `μ`
over the atomic blobs below `x`). -/
theorem ordMeans_atom_iff_setMeans_of_unpartitioned {D : Type} (μ : Fin n → List D)
    (hdisj : ∀ x y : Fin n, H.sub x = [] → H.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y)
    {x : Fin n} (hreg : ∀ y, H.SubStar x y → H.partitioned y = false) (d : D) :
    OrdMeans H μ x (.atom d) ↔ SetMeans (toSource H) (toModel H μ hdisj) x (.atom d) := by
  rw [means_atom_iff_constituent_of_unpartitioned H μ hreg,
    PriorArt.Harel.setMeans_atom_iff_of_unpartitioned _ _ (fun y hy hp => by
      have h1 := (partitioned_iff H y).mp hp
      rw [hreg y hy] at h1
      cases h1)]
  constructor
  · rintro ⟨a, ha, hat, hd⟩
    exact ⟨⟨a, (mem_atoms_iff H a).mpr hat⟩, ha, hd⟩
  · rintro ⟨⟨a, haA⟩, ha, hd⟩
    exact ⟨a, ha, (mem_atoms_iff H a).mp haA, hd⟩

/-! ## Harel's unordered product against label-ordered pairs (binary, top level) -/

/-- Forgetting the order of a label-ordered pair. -/
def forget {α : Type} (p : α × α) : Set α := {p.1, p.2}

theorem uprod_eq_image {α : Type} (S T : Set α) : uprod S T = forget '' (S ×ˢ T) := by
  ext u
  simp only [uprod, forget, Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩; exact ⟨s, t, ⟨hs, ht⟩, rfl⟩
  · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩; exact ⟨s, hs, t, ht, rfl⟩

/-- With disjoint component unions, forgetting the order loses nothing. -/
theorem forget_injOn_of_disjoint {α : Type} {S T : Set α} (h : Disjoint S T) :
    Set.InjOn forget (S ×ˢ T) := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ he
  have hd := Set.disjoint_left.mp h
  have h1 : s = s' ∨ s = t' := by
    have hm : s ∈ forget (s, t) := Set.mem_insert _ _
    rw [he] at hm; simpa [forget] using hm
  have h2 : t = s' ∨ t = t' := by
    have hm : t ∈ forget (s, t) := Set.mem_insert_of_mem _ rfl
    rw [he] at hm; simpa [forget] using hm
  rcases h1 with rfl | rfl
  · rcases h2 with rfl | rfl
    · exact absurd ht (hd hs)
    · rfl
  · exact absurd ht' (hd hs)

/-- With two shared elements it does lose information: `(0, 1)` and `(1, 0)` give `{0, 1}`. -/
theorem forget_not_injOn : ¬ Set.InjOn forget (({0, 1} : Set ℕ) ×ˢ ({0, 1} : Set ℕ)) := by
  intro h
  have := @h (0, 1) (by simp) (1, 0) (by simp)
    (by show ({(0 : ℕ), 1} : Set ℕ) = {1, 0}; exact Set.pair_comm 0 1)
  simp at this

/-- **Exact condition:** forgetting the order of pairs from `S × T` is injective iff `S` and `T`
share at most one element. -/
theorem forget_injOn_iff {α : Type} (S T : Set α) :
    Set.InjOn forget (S ×ˢ T) ↔ (S ∩ T).Subsingleton := by
  constructor
  · rintro h a ⟨haS, haT⟩ b ⟨hbS, hbT⟩
    by_contra hab
    have := @h (a, b) ⟨haS, hbT⟩ (b, a) ⟨hbS, haT⟩
      (by show ({a, b} : Set α) = {b, a}; exact Set.pair_comm a b)
    exact hab (Prod.ext_iff.mp this).1
  · rintro hsub ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ he
    simp only at hs ht hs' ht'
    have mem : ∀ {x : α}, x ∈ forget (s, t) ↔ x ∈ forget (s', t') := fun {x} => by rw [he]
    have h1 : s = s' ∨ s = t' := by simpa [forget] using (mem.mp (Set.mem_insert s {t}))
    have h2 : t = s' ∨ t = t' := by
      simpa [forget] using (mem.mp (Set.mem_insert_of_mem s rfl))
    have h3 : s' = s ∨ s' = t := by simpa [forget] using (mem.mpr (Set.mem_insert s' {t'}))
    have h4 : t' = s ∨ t' = t := by
      simpa [forget] using (mem.mpr (Set.mem_insert_of_mem s' rfl))
    by_cases e1 : s = s'
    · rcases h2 with e2 | e2
      · have : t' = t := by
          rcases h4 with e4 | e4 <;> [exact e4.trans (e1.trans e2.symm); exact e4]
        exact Prod.ext e1 (this.symm)
      · exact Prod.ext e1 e2
    · have e1' : s = t' := h1.resolve_left e1
      have e3 : s' = t := h3.resolve_left (fun h => e1 h.symm)
      have hst : s = t := hsub ⟨hs, e1' ▸ ht'⟩ ⟨e3 ▸ hs', ht⟩
      exact absurd (hst.trans e3.symm) e1

theorem ordMeansTup_two {D : Type} {μ : Fin n → List D} {x : Fin n} {c₁ c₂ : ℕ}
    {vs : List (Value D)} :
    OrdMeansTup H μ x [c₁, c₂] vs ↔ ∃ v₁ v₂, vs = [v₁, v₂] ∧
      (∃ y ∈ H.component x c₁, OrdMeans H μ y v₁) ∧
      (∃ y ∈ H.component x c₂, OrdMeans H μ y v₂) := by
  constructor
  · intro h
    cases h with
    | cons hy₁ hm₁ ht =>
      cases ht with
      | cons hy₂ hm₂ ht' =>
        cases ht'
        exact ⟨_, _, rfl, ⟨_, hy₁, hm₁⟩, ⟨_, hy₂, hm₂⟩⟩
  · rintro ⟨v₁, v₂, rfl, ⟨y₁, hy₁, hm₁⟩, ⟨y₂, hy₂, hm₂⟩⟩
    exact OrdMeansTup.cons hy₁ hm₁ (OrdMeansTup.cons hy₂ hm₂ OrdMeansTup.nil)

/-- **Harel's binary product at the top level.**  For a blob with exactly two orthogonal
components, labelled `c₁, c₂`, forgetting the order of Cascade's label-ordered meaning pairs gives
exactly Harel's unordered product `U₁ ⊗ U₂` of the component unions, where `Uᵢ` is the set of
Cascade meaning values of the members of component `cᵢ` (themselves possibly ordered tuples:
this is a one-level statement, not a translation of nested meanings). -/
theorem binary_forget_image {D : Type} (μ : Fin n → List D) {x : Fin n} {c₁ c₂ : ℕ}
    (hp : H.partitioned x = true) (hl : H.labels x = [c₁, c₂]) :
    {u | ∃ v₁ v₂, OrdMeans H μ x (.tup [v₁, v₂]) ∧ u = forget (v₁, v₂)} =
      uprod {v | ∃ y ∈ H.component x c₁, OrdMeans H μ y v}
        {v | ∃ y ∈ H.component x c₂, OrdMeans H μ y v} := by
  ext u
  simp only [uprod, Set.mem_ofPred_eq, forget]
  constructor
  · rintro ⟨v₁, v₂, hm, rfl⟩
    rcases ordMeans_cases H μ hm with ⟨_, _, _, he⟩ | ⟨_, hpf, _⟩ | ⟨_, vs, he, ht⟩
    · cases he
    · rw [hp] at hpf; cases hpf
    · rw [hl, ordMeansTup_two] at ht
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ht
      cases he
      exact ⟨_, h₁, _, h₂, rfl⟩
  · rintro ⟨v₁, h₁, v₂, h₂, rfl⟩
    refine ⟨v₁, v₂, OrdMeans.prod hp ?_, rfl⟩
    rw [hl, ordMeansTup_two]
    exact ⟨v₁, v₂, rfl, h₁, h₂⟩

/-- At the top level of a two-component blob, Cascade's label-ordered meaning pairs are exactly
the pairs of member meanings of the two components. -/
theorem means_pairs_eq_prod {D : Type} (μ : Fin n → List D) {x : Fin n} {c₁ c₂ : ℕ}
    (hp : H.partitioned x = true) (hl : H.labels x = [c₁, c₂]) :
    {p : Value D × Value D | OrdMeans H μ x (.tup [p.1, p.2])} =
      {v | ∃ y ∈ H.component x c₁, OrdMeans H μ y v} ×ˢ
        {v | ∃ y ∈ H.component x c₂, OrdMeans H μ y v} := by
  ext ⟨v₁, v₂⟩
  simp only [Set.mem_ofPred_eq, Set.mem_prod]
  constructor
  · intro hm
    rcases ordMeans_cases H μ hm with ⟨_, _, _, he⟩ | ⟨_, hpf, _⟩ | ⟨_, vs, he, ht⟩
    · cases he
    · rw [hp] at hpf; cases hpf
    · rw [hl, ordMeansTup_two] at ht
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ht
      cases he
      exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine OrdMeans.prod hp ?_
    rw [hl, ordMeansTup_two]
    exact ⟨v₁, v₂, rfl, h₁, h₂⟩

/-- **Injectivity at Cascade's level**: forgetting the order of Cascade's top-level meaning pairs
of a two-component blob is injective exactly when the two component unions (sets of Cascade
meaning values) share at most one element. -/
theorem means_forget_injOn_iff {D : Type} (μ : Fin n → List D) {x : Fin n} {c₁ c₂ : ℕ}
    (hp : H.partitioned x = true) (hl : H.labels x = [c₁, c₂]) :
    Set.InjOn forget {p : Value D × Value D | OrdMeans H μ x (.tup [p.1, p.2])} ↔
      ({v | ∃ y ∈ H.component x c₁, OrdMeans H μ y v} ∩
        {v | ∃ y ∈ H.component x c₂, OrdMeans H μ y v}).Subsingleton := by
  rw [means_pairs_eq_prod H μ hp hl]
  exact forget_injOn_iff _ _

/-! ## Ordered tuples against the set-of-entries reading: concrete discriminators -/

mutual
/-- The set of entries of a Cascade meaning value (nested tuples flattened). -/
def entries {D : Type} : Value D → Set D
  | .atom d => {d}
  | .tup es => entriesList es
/-- The union of the entry sets of a list of values. -/
def entriesList {D : Type} : List (Value D) → Set D
  | [] => ∅
  | e :: es => entries e ∪ entriesList es
end

/-- Reading a Cascade value as a set-of-entries value. -/
def toSVal {D : Type} : Value D → SVal D
  | .atom d => .atom d
  | .tup es => .tuple (entries (.tup es))

/-- **Degenerate pairs collapse in the set-of-entries reading.**  In `Hgap` (which satisfies
Harel's printed clause), Cascade's meaning of blob 0 is the single degenerate pair `(0, 0)`;
read as a set of entries it is the one-element tuple `{0}`, indistinguishable from the entry
set of the atom `0`. -/
theorem degenerate_pair_collapses :
    ordMeaning FinHigraph.Separations.Hgap FinHigraph.Separations.μgap 0 =
        [.tup [.atom 0, .atom 0]] ∧
      entries (Value.tup [.atom (0 : Fin 1), .atom 0]) = entries (Value.atom 0) := by
  refine ⟨by decide, ?_⟩
  ext d
  simp [entries, entriesList]

/-- **Distinct ordered triples, one entry set.**  In `Hm` Cascade's meaning of blob 0 contains
both `(0, 0, 1)` and `(0, 1, 1)`; their entry sets coincide. -/
theorem ordered_triples_identified :
    OrdMeans FinHigraph.Separations.Hm FinHigraph.Separations.μm 0
        (.tup [.atom 0, .atom 0, .atom 1]) ∧
      OrdMeans FinHigraph.Separations.Hm FinHigraph.Separations.μm 0
        (.tup [.atom 0, .atom 1, .atom 1]) ∧
      (Value.tup [.atom (0 : Fin 2), .atom 0, .atom 1] ≠ .tup [.atom 0, .atom 1, .atom 1]) ∧
      entries (Value.tup [.atom (0 : Fin 2), .atom 0, .atom 1]) =
        entries (Value.tup [.atom 0, .atom 1, .atom 1]) := by
  have h : FinHigraph.Separations.Hm.acyclicCheck = true := by decide
  refine ⟨?_, ?_, by decide, ?_⟩
  · rw [← mem_ordMeaning _ _ h]; decide
  · rw [← mem_ordMeaning _ _ h]; decide
  · ext d
    simp only [entries, entriesList, Set.union_empty, Set.mem_union, Set.mem_singleton_iff]
    tauto

/-! ## The general correspondence: flattening Cascade's meaning gives the set-of-entries reading -/

section Flatten

instance {D : Type} : Inhabited (Value D) := ⟨.tup []⟩

variable {D : Type} (μ : Fin n → List D)
  (hdisj : ∀ x y : Fin n, H.sub x = [] → H.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y)

theorem sval_entries_toSVal (v : Value D) : (toSVal v).entries = entries v := by
  cases v <;> rfl

theorem mem_entriesList_map {α : Type} (f : α → Value D) (d : D) :
    ∀ cs : List α, d ∈ entriesList (cs.map f) ↔ ∃ c ∈ cs, d ∈ entries (f c)
  | [] => by simp [entriesList]
  | c :: cs => by
    simp only [List.map_cons, entriesList, Set.mem_union, mem_entriesList_map f d cs,
      List.mem_cons]
    constructor
    · rintro (h | ⟨c', hc', h⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨c', Or.inr hc', h⟩
    · rintro ⟨c', rfl | hc', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', hc', h⟩

theorem ordMeansTup_of_forall {x : Fin n} (f : ℕ → Value D) : ∀ cs : List ℕ,
    (∀ c ∈ cs, ∃ y ∈ H.component x c, OrdMeans H μ y (f c)) →
      OrdMeansTup H μ x cs (cs.map f)
  | [], _ => OrdMeansTup.nil
  | c :: cs, h => by
    obtain ⟨y, hy, hm⟩ := h c (by simp)
    exact OrdMeansTup.cons hy hm (ordMeansTup_of_forall f cs (fun c' hc' => h c' (by simp [hc'])))

theorem forall₂_eq_map {α β : Type} [DecidableEq α] [Inhabited β] {R : α → β → Prop} :
    ∀ {cs : List α} {vs : List β}, cs.Nodup → List.Forall₂ R cs vs →
      ∃ g : α → β, vs = cs.map g ∧ ∀ c ∈ cs, R c (g c)
  | [], [], _, _ => ⟨fun _ => default, rfl, by simp⟩
  | c :: cs, v :: vs, hnd, List.Forall₂.cons hr h => by
    obtain ⟨g, hg, hR⟩ := forall₂_eq_map (List.nodup_cons.mp hnd).2 h
    have hc : c ∉ cs := (List.nodup_cons.mp hnd).1
    refine ⟨fun c' => if c' = c then v else g c', ?_, ?_⟩
    · simp only [List.map_cons, ite_true, hg, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro c' hc'
      have : c' ≠ c := fun e => hc (e ▸ hc')
      simp [this]
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc''
      · simpa using hr
      · have : c' ≠ c := fun e => hc (e ▸ hc'')
        simpa [this] using hR c' hc''

/-- The component label of an orthogonal component of `x` (a class of `π(x)`). -/
def classLabel (x : Fin n) : Quotient ((toSource H).π x) → ℕ :=
  Quotient.lift (fun y => H.comp x y.1) (fun _ _ h => h)

theorem classLabel_mk (x : Fin n) (y : (toSource H).σ x) :
    classLabel H x (Quotient.mk _ y) = H.comp x y.1 := rfl

theorem classLabel_mem (x : Fin n) (C : Quotient ((toSource H).π x)) :
    classLabel H x C ∈ H.labels x := by
  induction C using Quotient.inductionOn with
  | h y =>
    rw [classLabel_mk, labels, List.mem_dedup]
    exact List.mem_map.mpr ⟨y.1, y.2, rfl⟩

theorem exists_class_of_label {x : Fin n} {c : ℕ} (hc : c ∈ H.labels x) :
    ∃ C : Quotient ((toSource H).π x), classLabel H x C = c := by
  rw [labels, List.mem_dedup] at hc
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
  exact ⟨Quotient.mk _ ⟨y, hy⟩, rfl⟩

theorem class_eq_of_label {x : Fin n} {C C' : Quotient ((toSource H).π x)}
    (h : classLabel H x C = classLabel H x C') : C = C' := by
  induction C using Quotient.inductionOn with
  | h y =>
    induction C' using Quotient.inductionOn with
    | h y' => exact Quotient.sound h

/-- **Flattening Cascade's meaning gives the set-of-entries reading (→).**  Every value of the
set-of-entries reading of Harel's meaning is the flattening of a Cascade (label-ordered, nested)
meaning value.  Holds for every presentation: any nesting depth, any number of components. -/
theorem exists_ordMeans_of_setMeans {x : Fin n} {w : SVal D}
    (h : SetMeans (toSource H) (toModel H μ hdisj) x w) :
    ∃ v, OrdMeans H μ x v ∧ toSVal v = w := by
  induction h with
  | @atom x hx d hd =>
    exact ⟨.atom d, OrdMeans.atom ((mem_atoms_iff H x).mp hx) hd, rfl⟩
  | @union x y v hx hnp hy _ ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    refine ⟨u, OrdMeans.union (fun e => hx ((mem_atoms_iff H x).mpr e)) ?_ hy hu, rfl⟩
    cases hpb : H.partitioned x
    · rfl
    · exact absurd ((partitioned_iff H x).mpr hpb) hnp
  | @product x hp rep hrep pick hm ih =>
    classical
    choose vC hvC hvE using ih
    obtain ⟨y0, -, -⟩ := id hp
    let Cof : ℕ → Quotient ((toSource H).π x) := fun c =>
      if hc : c ∈ H.labels x then Classical.choose (exists_class_of_label H hc)
      else Quotient.mk _ y0
    have hCof : ∀ c ∈ H.labels x, classLabel H x (Cof c) = c := by
      intro c hc
      simp only [Cof, dite_eq_left hc]
      exact Classical.choose_spec (exists_class_of_label H hc)
    have hlab : ∀ C, H.comp x (rep C).1 = classLabel H x C := by
      intro C
      rw [← classLabel_mk, hrep]
    let f : ℕ → Value D := fun c => vC (Cof c)
    refine ⟨.tup ((H.labels x).map f), OrdMeans.prod ((partitioned_iff H x).mp hp) ?_, ?_⟩
    · refine ordMeansTup_of_forall H μ f (H.labels x) (fun c hc => ?_)
      refine ⟨(rep (Cof c)).1, ?_, hvC (Cof c)⟩
      rw [mem_component_iff]
      exact ⟨(rep (Cof c)).2, (hlab (Cof c)).trans (hCof c hc)⟩
    · show SVal.tuple (entriesList ((H.labels x).map f)) = SVal.tuple (⋃ C, (pick C).entries)
      congr 1
      ext d
      rw [mem_entriesList_map, Set.mem_iUnion]
      constructor
      · rintro ⟨c, -, hd⟩
        refine ⟨Cof c, ?_⟩
        rw [← hvE (Cof c), sval_entries_toSVal]
        exact hd
      · rintro ⟨C, hd⟩
        refine ⟨classLabel H x C, classLabel_mem H x C, ?_⟩
        have hC : Cof (classLabel H x C) = C :=
          class_eq_of_label H ((hCof _ (classLabel_mem H x C)))
        show d ∈ entries (vC (Cof (classLabel H x C)))
        rw [hC, ← sval_entries_toSVal, hvE C]
        exact hd

/-- **Flattening Cascade's meaning gives the set-of-entries reading (←).**  The flattening of
every Cascade meaning value is a value of the set-of-entries reading. -/
theorem setMeans_of_ordMeans {x : Fin n} {v : Value D} (h : OrdMeans H μ x v) :
    SetMeans (toSource H) (toModel H μ hdisj) x (toSVal v) := by
  classical
  induction h using OrdMeans.rec (motive_2 := fun x cs vs _ =>
      List.Forall₂ (fun c v => ∃ y ∈ H.component x c,
        SetMeans (toSource H) (toModel H μ hdisj) y (toSVal v)) cs vs) with
  | @atom x d hs hd => exact SetMeans.atom ((mem_atoms_iff H x).mpr hs) hd
  | @union x y v hne hpf hy _ ih =>
    refine SetMeans.union (fun hA => hne ((mem_atoms_iff H x).mp hA)) ?_ hy ih
    intro hp
    rw [partitioned_iff, hpf] at hp
    cases hp
  | @prod x vs hp _ ih =>
    have hnd : (H.labels x).Nodup := List.nodup_dedup _
    obtain ⟨g, rfl, hg⟩ := forall₂_eq_map hnd ih
    have hrepE : ∀ C : Quotient ((toSource H).π x), ∃ y : (toSource H).σ x,
        Quotient.mk _ y = C ∧ SetMeans (toSource H) (toModel H μ hdisj) y.1
          (toSVal (g (classLabel H x C))) := by
      intro C
      obtain ⟨y, hy, hS⟩ := hg _ (classLabel_mem H x C)
      rw [mem_component_iff] at hy
      refine ⟨⟨y, hy.1⟩, class_eq_of_label H ?_, hS⟩
      rw [classLabel_mk]; exact hy.2
    choose rep hrep hm using hrepE
    have key := SetMeans.product ((partitioned_iff H x).mpr hp) rep hrep
      (fun C => toSVal (g (classLabel H x C))) hm
    have e : toSVal (Value.tup ((H.labels x).map g)) =
        SVal.tuple (⋃ C, (toSVal (g (classLabel H x C))).entries) := by
      show SVal.tuple (entriesList ((H.labels x).map g)) = _
      congr 1
      ext d
      rw [mem_entriesList_map, Set.mem_iUnion]
      constructor
      · rintro ⟨c, hc, hd⟩
        obtain ⟨C, hC⟩ := exists_class_of_label H hc
        exact ⟨C, by rw [sval_entries_toSVal, hC]; exact hd⟩
      · rintro ⟨C, hd⟩
        rw [sval_entries_toSVal] at hd
        exact ⟨_, classLabel_mem H x C, hd⟩
    rw [e]; exact key
  | nil => exact List.Forall₂.nil
  | @cons x y c cs v vs hy _ _ ih₁ ih₂ => exact List.Forall₂.cons ⟨y, hy, ih₁⟩ ih₂

/-- **The general correspondence.**  For every finite presentation (any nesting depth, any number
of orthogonal components), the values of the set-of-entries reading of Harel's meaning are
exactly the flattenings of Cascade's label-ordered meaning values.  Flattening is not injective
(`degenerate_pair_collapses`, `ordered_triples_identified`, `forget_not_injOn`): Cascade's meaning
refines the set-of-entries reading and does not coincide with it. -/
theorem setMeans_iff_exists_ordMeans (x : Fin n) (w : SVal D) :
    SetMeans (toSource H) (toModel H μ hdisj) x w ↔ ∃ v, OrdMeans H μ x v ∧ toSVal v = w :=
  ⟨exists_ordMeans_of_setMeans H μ hdisj, fun ⟨_, hv, hw⟩ => hw ▸ setMeans_of_ordMeans H μ hdisj hv⟩

end Flatten


/-! ## Edges -/

/-- Harel's `E` of the source is the edge list (as a relation on blobs).  Harel's `E_M` relates
the *meanings* of blobs as wholes; Cascade supplies element-level link meanings separately and
derives none from `E`. -/
theorem mem_E_iff (x y : Fin n) : (x, y) ∈ (toSource H).E ↔ (x, y) ∈ H.edge := Iff.rfl

/-! ## The edge countermodel in Cascade's finite presentation

`Cascade.FinHigraph.Separations.Hedge` presents the situation of `PriorArt.Harel.CounterEM`:
blob `0` with the atomic subblobs `1` and `2` in one component, the single edge `0 → 1`, and a list
model with one element in blob `1` and none in blob `2`.  Its source higraph satisfies Harel's
restrictions on `σ` and on orthogonal components, blobs `0` and `1` have the same meaning under the
set-of-entries reading (because they have the same label-ordered meaning), and no relation on
meanings satisfies the clause defining `E_M`. -/

/-- The list model of `Hedge` has disjoint atomic values. -/
theorem hedge_atomicDisjoint :
    ∀ x y : Fin 3, FinHigraph.Separations.Hedge.sub x = [] → FinHigraph.Separations.Hedge.sub y = [] →
      x ≠ y → ∀ d ∈ FinHigraph.Separations.μedge x, d ∉ FinHigraph.Separations.μedge y := by
  decide

/-- In the source of `Hedge`, blobs `0` and `1` have the same meaning. -/
theorem hedge_meaningSet_eq :
    PriorArt.Harel.meaningSet (toSource FinHigraph.Separations.Hedge)
        (toModel FinHigraph.Separations.Hedge FinHigraph.Separations.μedge hedge_atomicDisjoint) 0 =
      PriorArt.Harel.meaningSet (toSource FinHigraph.Separations.Hedge)
        (toModel FinHigraph.Separations.Hedge FinHigraph.Separations.μedge hedge_atomicDisjoint) 1 := by
  have hc := FinHigraph.Separations.edge_not_function_of_meaning.1
  have he := FinHigraph.Separations.edge_not_function_of_meaning.2.2.2.1
  ext w
  simp only [PriorArt.Harel.meaningSet, Set.mem_ofPred_eq]
  rw [setMeans_iff_exists_ordMeans, setMeans_iff_exists_ordMeans]
  constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, ?_, rfl⟩
  · rw [← mem_ordMeaning _ _ hc] at hv ⊢; rwa [← he]
  · rw [← mem_ordMeaning _ _ hc] at hv ⊢; rwa [he]

/-- **The finite presentation of the edge countermodel.**  The source higraph of `Hedge` is
cycle-free and orthogonally disjoint, and with the model of `μedge` no relation on meanings
satisfies Harel's clause `(μ(x), μ(y)) ∈ E_M ↔ (x, y) ∈ E`: the conclusion of
`PriorArt.Harel.CounterEM.no_induced_relation`, for Cascade's presentation. -/
theorem hedge_no_induced_relation :
    CycleFree (toSource FinHigraph.Separations.Hedge) ∧
      OrthogonalDisjoint (toSource FinHigraph.Separations.Hedge) ∧
      ¬ ∃ R, PriorArt.Harel.InducesEdges (toSource FinHigraph.Separations.Hedge)
        (toModel FinHigraph.Separations.Hedge FinHigraph.Separations.μedge hedge_atomicDisjoint) R := by
  have h := FinHigraph.Separations.edge_not_function_of_meaning
  refine ⟨cycleFree_of_check _ h.1, (orthogonalDisjoint_iff _ h.1).mp h.2.1, fun hR => ?_⟩
  have hc := (PriorArt.Harel.exists_inducesEdges_iff _ _).mp hR
  exact h.2.2.2.2.2 ((mem_E_iff _ 1 1).mp
    (hc 0 1 1 1 hedge_meaningSet_eq rfl ((mem_E_iff _ 0 1).mpr h.2.2.2.2.1)))

end Cascade.Correspondence.Harel
