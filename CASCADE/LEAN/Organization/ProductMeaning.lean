import Organization.CellGen

/-!
# Organization.ProductMeaning — product meaning for every classification

`Organization.CellGen.Spec.prodOrg` presents a finite classification with Harel's product reading:
the root is partitioned into one orthogonal component per perspective (blob `1 + p`), and below each
perspective sit its classes and below them the realized cells, as in the cell organization.  This
module proves what that presentation means for **every** classification.

## Meaning (no hypothesis on overlap)

* `Spec.persp_meaning`: a perspective blob means the listed bearers that perspective classifies
  (`Spec.Bearer`), as domain elements — the region below it has no partitioned blob.
* `Spec.root_meaning`: with at least two perspectives the root means exactly the **label-ordered
  tuples** `(b₀, …, b_{np−1})`, one entry per perspective, entry `p` a listed bearer classified by
  `p` — the reading of `Cascade.FinHigraph.OrdMeans` at a blob whose components are the perspectives.
* `Spec.root_meaning_empty_iff`: the root's meaning is empty **iff** some perspective classifies no
  listed bearer (annihilation, with its converse).
* `Spec.root_const_not_member`: every listed bearer classified by an existing perspective is a
  constituent of the root and none is a member of its meaning.
* `Spec.root_meaning_union`: with at most one perspective the root is not partitioned and means the
  union; members are constituents.
* `Spec.root_setMeans_iff`: in Harel's own set-of-entries reading (on the higraph source) the root
  means the sets `{b₀, …, b_{np−1}}`; under one perspective per bearer the flattening is injective on
  the root's meaning (`Spec.root_entries_injective`), so the ordered and unordered products are in
  bijection there.

None of these needs well-formedness: the meaning of a partitioned blob is defined for every
presentation.

## Well-formedness (the exact hypothesis)

* `Spec.prod_wellFormed_iff`: the product organization passes `Cascade.Org.wellFormed` **iff** no
  listed bearer is classified by two different *existing* perspectives (`Spec.OnePersp`).  Then the
  reflexive clause holds as well (`Spec.prod_disjointStar_iff`); on the higraph source the printed
  and reflexive clauses are both equivalent to `OnePersp` (`Spec.prod_source_clauses`).
  `Spec.prod_shared_not_disjointSource` is the contrapositive of one direction.
* The boundary: a bearer in no class, several classes of one perspective, a class tagged with no
  existing perspective, a perspective with no class — none breaks well-formedness
  (`Boundary.unclassified`, `Px.overlap_within_perspective`, `Boundary.untagged_class`).  At most one
  class per bearer is sufficient, not necessary; the criterion is about perspective tags.

## General meaning lemmas for finite presentations

`Cascade.FinHigraph.ordMeans_partitioned_iff` (a partitioned blob means the label-ordered tuples
of its components' unions), `ordMeansTup_iff`, `ordMeans_atom_of_unpartitioned`,
`ordMeans_atomic_iff`.  Nested orthogonality is iteration of the first: the hand-built `Nx` has a
partitioned blob inside a partitioned blob and its nested tuples are derived that way
(`Nx.nested_meaning`).

## Instances

`Px.root_meaning`, `Px.const_not_member`, `Px.annihilated`, `Px.prod_wellFormed`,
`Px.overlap_within_perspective` are derived from the general theorems.
-/

namespace Cascade.FinHigraph

section General
variable {n : ℕ} {D : Type} (H : FinHigraph n) (μ : Fin n → List D)

theorem ordMeans_atom_of_unpartitioned {x : Fin n} {v : Value D} (h : OrdMeans H μ x v)
    (hreg : ∀ y, H.SubStar x y → H.partitioned y = false) : ∃ d, v = .atom d := by
  suffices key : ∀ x' (v : Value D), OrdMeans H μ x' v →
      (∀ y, H.SubStar x' y → H.partitioned y = false) → ∃ d, v = .atom d from key x v h hreg
  intro x' v hv
  induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | atom _ _ => exact fun _ => ⟨_, rfl⟩
  | union _ _ hy _ ih => exact fun hreg => ih (fun z hz => hreg z (Relation.ReflTransGen.head hy hz))
  | prod hp _ _ => intro hreg; rw [hreg _ Relation.ReflTransGen.refl] at hp; cases hp
  | nil => trivial
  | cons _ _ _ _ _ => trivial

theorem ordMeansTup_iff {x : Fin n} : ∀ (cs : List ℕ) (vs : List (Value D)),
    OrdMeansTup H μ x cs vs ↔
      List.Forall₂ (fun c v => ∃ y ∈ H.component x c, OrdMeans H μ y v) cs vs
  | [], vs => by
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; exact .nil
  | c :: cs, vs => by
    constructor
    · intro h
      cases h with
      | cons hy hm ht => exact .cons ⟨_, hy, hm⟩ ((ordMeansTup_iff cs _).1 ht)
    · intro h
      cases h with
      | cons h1 h2 =>
        obtain ⟨y, hy, hm⟩ := h1
        exact .cons hy hm ((ordMeansTup_iff cs _).2 h2)

theorem ordMeans_partitioned_iff {x : Fin n} (hp : H.partitioned x = true) (v : Value D) :
    OrdMeans H μ x v ↔ ∃ vs, v = .tup vs ∧
      List.Forall₂ (fun c v => ∃ y ∈ H.component x c, OrdMeans H μ y v) (H.labels x) vs := by
  constructor
  · intro h
    rcases ordMeans_cases H μ h with ⟨hs, _⟩ | ⟨_, hpf, _⟩ | ⟨_, vs, rfl, ht⟩
    · rw [H.partitioned_false_of_sub_nil hs] at hp; cases hp
    · rw [hp] at hpf; cases hpf
    · exact ⟨vs, rfl, (ordMeansTup_iff H μ _ _).1 ht⟩
  · rintro ⟨vs, rfl, h⟩
    exact OrdMeans.prod hp ((ordMeansTup_iff H μ _ _).2 h)

theorem ordMeans_atomic_iff {x : Fin n} (hx : H.sub x = []) (v : Value D) :
    OrdMeans H μ x v ↔ ∃ d ∈ μ x, v = .atom d := by
  constructor
  · intro h
    rcases ordMeans_cases H μ h with ⟨_, d, hd, rfl⟩ | ⟨hne, _⟩ | ⟨hp, _⟩
    · exact ⟨d, hd, rfl⟩
    · exact absurd hx hne
    · rw [H.partitioned_false_of_sub_nil hx] at hp; cases hp
  · rintro ⟨d, hd, rfl⟩; exact OrdMeans.atom hx hd

end General

end Cascade.FinHigraph

namespace Organization.CellGen
open Cascade Cascade.FinHigraph

theorem forall₂_congr_mem {α β : Type} {R R' : α → β → Prop} :
    ∀ {l : List α} {u : List β}, (∀ a ∈ l, ∀ b, R a b ↔ R' a b) →
      (List.Forall₂ R l u ↔ List.Forall₂ R' l u)
  | [], u, _ => by constructor <;> intro h <;> cases h <;> exact .nil
  | a :: l, u, h => by
    have hl : ∀ a' ∈ l, ∀ b, R a' b ↔ R' a' b := fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    constructor
    · intro h'; cases h' with
      | cons h1 h2 => exact .cons ((h a List.mem_cons_self _).1 h1) ((forall₂_congr_mem hl).1 h2)
    · intro h'; cases h' with
      | cons h1 h2 => exact .cons ((h a List.mem_cons_self _).2 h1) ((forall₂_congr_mem hl).2 h2)

theorem forall₂_range_iff {β : Type} {R : ℕ → β → Prop} {m : ℕ} {vs : List β} :
    List.Forall₂ R (List.range m) vs ↔ ∃ g : Fin m → β, vs = List.ofFn g ∧ ∀ i : Fin m, R i (g i) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hl, h⟩
    simp only [List.length_range] at hl
    refine ⟨fun i => vs.get ⟨i, hl ▸ i.2⟩, ?_, fun i => ?_⟩
    · apply List.ext_get (by simp [hl])
      intro i h1 h2; simp
    · have := h i (by simp) (hl ▸ i.2); simpa using this
  · rintro ⟨g, rfl, hg⟩
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simpa using hg ⟨i, by simpa using h1⟩

theorem toFin_map_val {m : ℕ} : ∀ {l : List ℕ}, (∀ v ∈ l, v < m) → (toFin m l).map Fin.val = l
  | [], _ => rfl
  | a :: l, h => by
    have ha : a < m := h a List.mem_cons_self
    have ih := toFin_map_val (l := l) (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [toFin, List.filterMap_cons, ha, ↓reduceDIte, List.map_cons] at ih ⊢
    rw [ih]

namespace Spec
variable (S : Spec)

/-- Bearer `b` is classified by perspective `p`: it is in some class tagged `p`. -/
def InPersp (p b : ℕ) : Prop := ∃ k < S.K, S.ks.getD k 0 = p ∧ S.cls k b = true

/-- `b` is a listed bearer classified by perspective `p`. -/
def Bearer (p b : ℕ) : Prop := b ∈ S.bs ∧ S.InPersp p b

instance (p b : ℕ) : Decidable (S.InPersp p b) := by unfold InPersp; infer_instance
instance (p b : ℕ) : Decidable (S.Bearer p b) := by unfold Bearer; infer_instance

/-- **One perspective per bearer**: no listed bearer is classified by two different existing
perspectives. -/
def OnePersp : Prop :=
  ∀ b ∈ S.bs, ∀ p < S.np, ∀ p' < S.np, S.InPersp p b → S.InPersp p' b → p = p'

instance : Decidable S.OnePersp := by unfold OnePersp; infer_instance

theorem prodOrg_eq : S.prodOrg = ⟨S.n, S.prodH, S.μF⟩ := rfl

theorem prodH_sub : S.prodH.sub = S.H.sub := rfl

theorem prod_rankOK : S.prodH.RankOK (fun x => S.rankN x.val) :=
  fun x y hy => S.rank_sub x.val y.val (mem_toFin.1 hy)

/-- Only the root can be partitioned in the product presentation. -/
theorem prod_partitioned_root {y : Fin S.n} (h : S.prodH.partitioned y = true) : y.val = 0 := by
  by_contra hy
  have hl : ((S.prodH.sub y).map (S.prodH.comp y)).dedup.length ≤ 1 := by
    apply len_le_one (List.nodup_dedup _)
    intro c hc
    simp only [List.mem_dedup, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    simp [prodH, hy]
  unfold FinHigraph.partitioned FinHigraph.labels at h
  simp only [decide_eq_true_eq] at h; omega

/-- The root's component labels are the perspective blobs' numbers, in order. -/
theorem prod_labels_root : S.prodH.labels S.rootF = (List.range S.np).map S.perspB := by
  unfold FinHigraph.labels
  have : (S.prodH.sub S.rootF).map (S.prodH.comp S.rootF) = (S.prodH.sub S.rootF).map Fin.val := by
    apply List.map_congr_left; intro y _; simp [prodH, rootF]
  rw [this]
  show ((toFin S.n (S.subN 0)).map Fin.val).dedup = _
  rw [toFin_map_val S.subN_zero_lt, subN_zero]
  apply List.Nodup.dedup
  exact (List.nodup_range).map (fun a b h => by unfold perspB at h; omega)

theorem root_partitioned_iff : S.prodH.partitioned S.rootF = true ↔ 2 ≤ S.np := by
  unfold FinHigraph.partitioned; rw [prod_labels_root]; simp

theorem mem_component_root {p : ℕ} (hp : p < S.np) (y : Fin S.n) :
    y ∈ S.prodH.component S.rootF (S.perspB p) ↔ y = S.perspF hp := by
  rw [FinHigraph.mem_component_iff, S.prodH_sub, mem_sub_root]
  simp only [prodH, rootF, ite_true]
  constructor
  · rintro ⟨-, h⟩; exact Fin.ext h
  · rintro rfl; exact ⟨⟨p, hp, rfl⟩, rfl⟩

/-- Reflexive descent from a perspective never returns to the root. -/
theorem subStar_persp_ne_root {p : ℕ} (hp : p < S.np) {y : Fin S.n}
    (h : S.prodH.SubStar (S.perspF hp) y) : y.val ≠ 0 := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · simp [perspF, perspB]
  · have := S.prodH.rank_lt_of_subPlus S.prod_rankOK h
    have h2 : S.rankN (S.perspF hp).val = 2 := S.rankN_persp hp
    intro h0; rw [h0, rankN_zero] at this; omega

/-- **The meaning of a perspective blob** in the product organization: the listed bearers it
classifies, as domain elements. -/
theorem persp_meaning {p : ℕ} (hp : p < S.np) (v : Value ℕ) :
    OrdMeans S.prodH S.μF (S.perspF hp) v ↔ ∃ b, v = .atom b ∧ S.Bearer p b := by
  have hreg : ∀ y, S.prodH.SubStar (S.perspF hp) y → S.prodH.partitioned y = false := by
    intro y hy
    cases h : S.prodH.partitioned y
    · rfl
    · exact absurd (S.prod_partitioned_root h) (S.subStar_persp_ne_root hp hy)
  have key : ∀ b, OrdMeans S.prodH S.μF (S.perspF hp) (.atom b) ↔ S.Bearer p b := by
    intro b
    rw [means_atom_iff_constituent_of_unpartitioned _ _ hreg]
    rw [constituent_pi_blind S.H S.μF S.prodH S.prodH_sub]
    rw [show ConstituentOf S.H S.μF (S.perspF hp) b ↔ _ from S.const_persp_iff hp b]
    simp only [Bearer, InPersp]
    constructor
    · rintro ⟨hb, k, hk, h1, h2⟩; exact ⟨hb, k, hk, h1, h2⟩
    · rintro ⟨hb, k, hk, h1, h2⟩; exact ⟨hb, k, hk, h1, h2⟩
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := ordMeans_atom_of_unpartitioned _ _ h hreg
    exact ⟨b, rfl, (key b).1 h⟩
  · rintro ⟨b, rfl, hb⟩; exact (key b).2 hb

/-- **Product meaning of a classification.**  With at least two perspectives, the root of the
product organization means exactly the label-ordered tuples with one entry per perspective, the
entry for perspective `p` a listed bearer that `p` classifies.  No hypothesis on how the
perspectives overlap is needed for this; well-formedness is a separate matter
(`prod_wellFormed_iff`). -/
theorem root_meaning (h2 : 2 ≤ S.np) (v : Value ℕ) :
    OrdMeans S.prodH S.μF S.rootF v ↔
      ∃ f : Fin S.np → ℕ, v = .tup (List.ofFn fun p => .atom (f p)) ∧ ∀ p : Fin S.np, S.Bearer p (f p) := by
  rw [ordMeans_partitioned_iff _ _ ((S.root_partitioned_iff).2 h2)]
  rw [prod_labels_root]
  simp only [List.forall₂_map_left_iff]
  have hc : ∀ p ∈ List.range S.np, ∀ w : Value ℕ,
      (∃ y ∈ S.prodH.component S.rootF (S.perspB p), OrdMeans S.prodH S.μF y w) ↔
        ∃ b, w = .atom b ∧ S.Bearer p b := by
    intro p hp w
    have hp' := List.mem_range.1 hp
    rw [← S.persp_meaning hp' w]
    constructor
    · rintro ⟨y, hy, hm⟩; rw [(S.mem_component_root hp' y).1 hy] at hm; exact hm
    · intro hm; exact ⟨_, (S.mem_component_root hp' _).2 rfl, hm⟩
  simp only [forall₂_congr_mem hc, forall₂_range_iff]
  constructor
  · rintro ⟨vs, rfl, g, rfl, hg⟩
    choose f hf using hg
    refine ⟨f, ?_, fun p => (hf p).2⟩
    congr 1; congr 1; funext p; exact (hf p).1
  · rintro ⟨f, rfl, hf⟩
    exact ⟨_, rfl, fun p => .atom (f p), rfl, fun p => ⟨f p, rfl, hf p⟩⟩


/-- Reflexive descent from the root: the root, or reflexive descent from a perspective. -/
theorem subStar_root {a : Fin S.n} (h : S.H.SubStar S.rootF a) :
    a = S.rootF ∨ ∃ p, ∃ hp : p < S.np, S.H.SubStar (S.perspF hp) a := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hc, hca⟩
  · exact Or.inl rfl
  · obtain ⟨p, hp, e⟩ := S.mem_sub_root.1 hc
    have : c = S.perspF hp := Fin.ext e
    subst this
    exact Or.inr ⟨p, hp, hca⟩

theorem μF_root : S.μF S.rootF = [] := by simp [μF, rootF, μN]

/-- **Constituency of the root**: a listed bearer classified by some existing perspective (in the
cell organization and in the product organization alike: constituency is blind to `π`). -/
theorem root_const_iff (b : ℕ) :
    ConstituentOf S.H S.μF S.rootF b ↔ ∃ p < S.np, S.Bearer p b := by
  constructor
  · rintro ⟨a, ha, hat, hb⟩
    rcases S.subStar_root ha with rfl | ⟨p, hp, hpa⟩
    · rw [μF_root] at hb; simp at hb
    · have := (S.const_persp_iff hp b).1 ⟨a, hpa, hat, hb⟩
      obtain ⟨hb, k, hk, h1, h2⟩ := this
      exact ⟨p, hp, hb, k, hk, h1, h2⟩
  · rintro ⟨p, hp, hb, k, hk, h1, h2⟩
    obtain ⟨a, ha, hat, hba⟩ := (S.const_persp_iff hp b).2 ⟨hb, k, hk, h1, h2⟩
    refine ⟨a, Relation.ReflTransGen.head ?_ ha, hat, hba⟩
    show S.perspF hp ∈ S.prodH.sub S.rootF
    exact S.mem_sub_root.2 ⟨p, hp, rfl⟩

/-- **Constituent, not member**: with at least two perspectives no bearer is an element of the
root's meaning, while every listed bearer classified by an existing perspective is a constituent. -/
theorem root_const_not_member (h2 : 2 ≤ S.np) (b : ℕ) :
    (ConstituentOf S.prodH S.μF S.rootF b ↔ ∃ p < S.np, S.Bearer p b) ∧
      ¬ OrdMeans S.prodH S.μF S.rootF (.atom b) :=
  ⟨(constituent_pi_blind S.H S.μF S.prodH S.prodH_sub _ _).trans (S.root_const_iff b),
    not_means_atom_of_partitioned _ _ ((S.root_partitioned_iff).2 h2) b⟩

/-- **At most one perspective, no product**: with fewer than two perspectives the root is not
partitioned, and its meaning is the union — its members are its constituents. -/
theorem root_meaning_union (h1 : S.np ≤ 1) (v : Value ℕ) :
    OrdMeans S.prodH S.μF S.rootF v ↔ ∃ b, v = .atom b ∧ ∃ p < S.np, S.Bearer p b := by
  have hreg : ∀ y, S.prodH.SubStar S.rootF y → S.prodH.partitioned y = false := by
    intro y _
    cases h : S.prodH.partitioned y
    · rfl
    · have hy := S.prod_partitioned_root h
      have : y = S.rootF := Fin.ext hy
      subst this
      have := (S.root_partitioned_iff).1 h; omega
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := ordMeans_atom_of_unpartitioned _ _ h hreg
    refine ⟨b, rfl, ?_⟩
    rw [means_atom_iff_constituent_of_unpartitioned _ _ hreg,
      constituent_pi_blind S.H S.μF S.prodH S.prodH_sub] at h
    exact (S.root_const_iff b).1 h
  · rintro ⟨b, rfl, h⟩
    rw [means_atom_iff_constituent_of_unpartitioned _ _ hreg,
      constituent_pi_blind S.H S.μF S.prodH S.prodH_sub]
    exact (S.root_const_iff b).2 h

/-- **Annihilation, exactly**: with at least two perspectives the root's meaning is empty iff some
existing perspective classifies no listed bearer. -/
theorem root_meaning_empty_iff (h2 : 2 ≤ S.np) :
    (∀ v, ¬ OrdMeans S.prodH S.μF S.rootF v) ↔ ∃ p < S.np, ∀ b, ¬ S.Bearer p b := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    choose f hf using fun p : Fin S.np => hne p p.2
    exact h _ ((S.root_meaning h2 _).2 ⟨f, rfl, hf⟩)
  · rintro ⟨p, hp, hno⟩ v hv
    obtain ⟨f, -, hf⟩ := (S.root_meaning h2 v).1 hv
    exact hno _ (hf ⟨p, hp⟩)

/-! ### Ordered and unordered products -/

theorem entriesList_map_atom (l : List ℕ) :
    Cascade.Correspondence.Harel.entriesList (l.map Value.atom) = {d | d ∈ l} := by
  induction l with
  | nil => ext d; simp [Cascade.Correspondence.Harel.entriesList]
  | cons a l ih =>
    simp only [List.map_cons, Cascade.Correspondence.Harel.entriesList,
      Cascade.Correspondence.Harel.entries, ih]
    ext d; simp [eq_comm]

theorem entries_tuple (f : Fin S.np → ℕ) :
    Cascade.Correspondence.Harel.entries (.tup (List.ofFn fun p => Value.atom (f p))) = Set.range f := by
  show Cascade.Correspondence.Harel.entriesList _ = _
  rw [show (List.ofFn fun p => Value.atom (f p)) = (List.ofFn f).map Value.atom by
      rw [List.map_ofFn]; rfl, entriesList_map_atom]
  ext d; simp [List.mem_ofFn]

/-- Disjoint atomic meanings of the product presentation, as `toModel` asks for. -/
theorem prod_hdisj : ∀ x y : Fin S.n, S.prodH.sub x = [] → S.prodH.sub y = [] → x ≠ y →
    ∀ d ∈ S.μF x, d ∉ S.μF y := S.hdisj

/-- **In Harel's own reading the root means sets of entries**: on the higraph source of the product
presentation, under the set-of-entries reading of Harel's product, the root means exactly the sets
`{b₀, …, b_{np−1}}` with `b_p` a listed bearer classified by `p`. -/
theorem root_setMeans_iff (h2 : 2 ≤ S.np) (w : Cascade.PriorArt.Harel.SVal ℕ) :
    Cascade.PriorArt.Harel.SetMeans (Cascade.Correspondence.Harel.toSource S.prodH)
        (Cascade.Correspondence.Harel.toModel S.prodH S.μF S.prod_hdisj) S.rootF w ↔
      ∃ f : Fin S.np → ℕ, w = .tuple (Set.range f) ∧ ∀ p : Fin S.np, S.Bearer p (f p) := by
  rw [Cascade.Correspondence.Harel.setMeans_iff_exists_ordMeans]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨f, rfl, hf⟩ := (S.root_meaning h2 v).1 hv
    exact ⟨f, by rw [Cascade.Correspondence.Harel.toSVal, entries_tuple], hf⟩
  · rintro ⟨f, rfl, hf⟩
    exact ⟨_, (S.root_meaning h2 _).2 ⟨f, rfl, hf⟩, by rw [Cascade.Correspondence.Harel.toSVal, entries_tuple]⟩

/-- **Under one perspective per bearer the unordered reading loses nothing**: two root tuples with
the same set of entries are equal, because each entry is recovered as the unique entry that its
perspective classifies.  So Harel's unordered product and the label-ordered meaning are in
bijection at the root of every well-formed product organization. -/
theorem root_entries_injective (hO : S.OnePersp) (h2 : 2 ≤ S.np) {v w : Value ℕ}
    (hv : OrdMeans S.prodH S.μF S.rootF v) (hw : OrdMeans S.prodH S.μF S.rootF w)
    (he : Cascade.Correspondence.Harel.entries v = Cascade.Correspondence.Harel.entries w) : v = w := by
  obtain ⟨f, rfl, hf⟩ := (S.root_meaning h2 v).1 hv
  obtain ⟨g, rfl, hg⟩ := (S.root_meaning h2 w).1 hw
  rw [entries_tuple, entries_tuple] at he
  have hfg : f = g := by
    funext p
    obtain ⟨q, hq⟩ : f p ∈ Set.range g := he ▸ ⟨p, rfl⟩
    have hb : S.Bearer q (f p) := hq ▸ hg q
    have hpq : (p : ℕ) = q := hO (f p) (hf p).1 p p.2 q q.2 (hf p).2 hb.2
    rw [← hq, Fin.ext hpq]
  rw [hfg]

/-! ### Well-formedness of the product organization -/

/-- Strict descendants of a perspective: its classes and the cells below them. -/
theorem subPlus_persp {p : ℕ} (hp : p < S.np) {a : Fin S.n} (h : S.H.SubPlus (S.perspF hp) a) :
    ∃ k, ∃ hk : k < S.K, S.ks.getD k 0 = p ∧
      (a = S.clsF hk ∨ ∃ j, ∃ hj : j < S.nS, (S.sigs.getD j []).getD k false = true ∧ a = S.cellF hj) := by
  obtain ⟨c, hc, hca⟩ := Relation.TransGen.head'_iff.1 h
  have hm := S.mem_sub.1 hc
  simp only [perspF] at hm; rw [S.subN_persp hp] at hm
  obtain ⟨k, hk, he⟩ := List.mem_map.1 hm
  simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hk
  have hcF : c = S.clsF hk.1 := Fin.ext he.symm
  subst hcF
  exact ⟨k, hk.1, hk.2, S.subStar_cls hk.1 hca⟩

theorem sig_getD_listed {j : ℕ} (hj : j < S.nS) : ∃ b ∈ S.bs, S.sigs.getD j [] = S.sigOf b := by
  obtain ⟨b, hb, he⟩ := S.mem_sigs_iff.1 (S.getD_mem_sigs hj)
  exact ⟨b, hb, he.symm⟩

/-- Under one perspective per bearer, the reflexive descendants of two different perspectives are
disjoint. -/
theorem persp_star_disjoint (hO : S.OnePersp) {p p' : ℕ} (hp : p < S.np) (hp' : p' < S.np)
    (hne : p ≠ p') {a : Fin S.n} (ha : S.H.SubStar (S.perspF hp) a)
    (ha' : S.H.SubStar (S.perspF hp') a) : False := by
  have hval : ∀ {q} (hq : q < S.np) {a : Fin S.n}, S.H.SubStar (S.perspF hq) a →
      a = S.perspF hq ∨ ∃ k, ∃ hk : k < S.K, S.ks.getD k 0 = q ∧
        (a = S.clsF hk ∨ ∃ j, ∃ hj : j < S.nS, (S.sigs.getD j []).getD k false = true ∧ a = S.cellF hj) := by
    intro q hq a h
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (S.subPlus_persp hq h)
  rcases hval hp ha with rfl | ⟨k, hk, hkp, rfl | ⟨j, hj, hjk, rfl⟩⟩ <;>
    rcases hval hp' ha' with e | ⟨k', hk', hkp', e | ⟨j', hj', hjk', e⟩⟩
  · exact hne (by simpa [perspF, perspB] using congrArg Fin.val e)
  · have := congrArg Fin.val e; simp [perspF, perspB, clsF, clsB] at this; omega
  · have := congrArg Fin.val e; simp [perspF, perspB, cellF, cellB] at this; omega
  · have := congrArg Fin.val e; simp [perspF, perspB, clsF, clsB] at this; omega
  · have := congrArg Fin.val e; simp [clsF, clsB] at this; subst this; exact hne (hkp.symm.trans hkp')
  · have := congrArg Fin.val e; simp [cellF, cellB, clsF, clsB] at this; omega
  · have := congrArg Fin.val e; simp [perspF, perspB, cellF, cellB] at this; omega
  · have := congrArg Fin.val e; simp [cellF, cellB, clsF, clsB] at this; omega
  · have := congrArg Fin.val e; simp [cellF, cellB] at this; subst this
    obtain ⟨b, hb, hsb⟩ := S.sig_getD_listed hj
    rw [hsb, S.sigOf_getD hk] at hjk
    rw [hsb, S.sigOf_getD hk'] at hjk'
    exact hne (hO b hb p hp p' hp' ⟨k, hk, hkp, hjk⟩ ⟨k', hk', hkp', hjk'⟩)

theorem prod_comp_root {y : Fin S.n} : S.prodH.comp S.rootF y = y.val := by simp [prodH, rootF]

theorem prod_comp_ne_root {x y : Fin S.n} (hx : x.val ≠ 0) : S.prodH.comp x y = 0 := by
  simp [prodH, hx]

/-- The reflexive clause holds under one perspective per bearer. -/
theorem prod_disjointStar (hO : S.OnePersp) : S.prodH.disjointStar = true := by
  unfold FinHigraph.disjointStar
  rw [decide_eq_true_iff]
  intro x y hy z hz hc a ha hb
  have hx : x.val = 0 := by
    by_contra hx; exact hc ((S.prod_comp_ne_root hx).trans (S.prod_comp_ne_root hx).symm)
  have hxr : x = S.rootF := Fin.ext hx
  subst hxr
  obtain ⟨p, hp, ey⟩ := S.mem_sub_root.1 hy
  obtain ⟨p', hp', ez⟩ := S.mem_sub_root.1 hz
  have hyF : y = S.perspF hp := Fin.ext ey
  have hzF : z = S.perspF hp' := Fin.ext ez
  subst hyF hzF
  have hne : p ≠ p' := by
    intro e; subst e; exact hc rfl
  rw [← S.prodH.subStar_iff_mem_desc S.prod_acyclic] at ha hb
  exact S.persp_star_disjoint hO hp hp' hne ha hb

/-- **Well-formedness of the product organization, exactly**: Harel's printed clause holds iff no
listed bearer is classified by two different existing perspectives — and then the reflexive clause
holds too. -/
theorem prod_disjointSource_iff : S.prodH.disjointSource = true ↔ S.OnePersp := by
  constructor
  · intro h b hb p hp p' hp' ⟨k, hk, hkp, hck⟩ ⟨k', hk', hkp', hck'⟩
    by_contra hne
    have := S.prod_shared_not_disjointSource hb hk hk' (hkp ▸ hp) (hkp' ▸ hp')
      (by rw [hkp, hkp']; exact hne) hck hck'
    rw [h] at this; cases this
  · intro hO; exact S.prodH.disjointSource_of_disjointStar (S.prod_disjointStar hO)

theorem prod_disjointStar_iff : S.prodH.disjointStar = true ↔ S.OnePersp :=
  ⟨fun h => S.prod_disjointSource_iff.1 (S.prodH.disjointSource_of_disjointStar h), S.prod_disjointStar⟩

/-- **The product organization is well formed iff every listed bearer is classified by at most one
existing perspective.**  Bearers in no class, classes tagged with no existing perspective, and
perspectives with no class are all allowed. -/
theorem prod_wellFormed_iff : S.prodOrg.wellFormed = true ↔ S.OnePersp := by
  rw [Cascade.Org.wellFormed_eq_pairs]
  have ha : S.prodOrg.atomicPairs = true := S.atomicPairs
  have hc : S.prodOrg.H.acyclicCheck = true := S.prod_acyclic
  rw [ha, hc, Bool.true_and, Bool.and_true]
  exact S.prod_disjointSource_iff

/-- In Harel's own terms: on the higraph source of the product presentation, the printed and the
reflexive orthogonal-disjointness clauses are each equivalent to one perspective per bearer. -/
theorem prod_source_clauses :
    (Cascade.PriorArt.Harel.OrthogonalDisjoint (Cascade.Correspondence.Harel.toSource S.prodH) ↔ S.OnePersp) ∧
      (Cascade.PriorArt.Harel.ReflexiveOrthogonalDisjoint (Cascade.Correspondence.Harel.toSource S.prodH) ↔
        S.OnePersp) :=
  ⟨(Cascade.Correspondence.Harel.orthogonalDisjoint_iff _ S.prod_acyclic).symm.trans S.prod_disjointSource_iff,
    (Cascade.Correspondence.Harel.reflexiveOrthogonalDisjoint_iff _ S.prod_acyclic).symm.trans
      S.prod_disjointStar_iff⟩

end Spec
/-! ### The boundary of the well-formedness criterion -/

namespace Boundary

/-- Two perspectives; bearer `300` is listed but in no class. -/
def unclassifiedSpec : Spec where
  np := 2
  ks := [0, 1]
  bs := [100, 200, 300]
  cls k b := (k == 0 && b == 100) || (k == 1 && b == 200)

/-- **A bearer in no class** leaves the product organization well formed; it is in no tuple of the
root's meaning and is not a constituent of the root, while the generator gives it a cell of the
empty signature that lies below no class. -/
theorem unclassified :
    unclassifiedSpec.prodOrg.wellFormed = true ∧
      ¬ ConstituentOf unclassifiedSpec.prodH unclassifiedSpec.μF unclassifiedSpec.rootF 300 ∧
      (∀ v, OrdMeans unclassifiedSpec.prodH unclassifiedSpec.μF unclassifiedSpec.rootF v →
        ∀ f : Fin 2 → ℕ, v = .tup (List.ofFn fun p => .atom (f p)) → ∀ p, f p ≠ 300) ∧
      [false, false] ∈ unclassifiedSpec.sigs := by
  refine ⟨unclassifiedSpec.prod_wellFormed_iff.2 (by decide), fun h => ?_, ?_, by decide⟩
  · rw [constituent_pi_blind unclassifiedSpec.H _ _ unclassifiedSpec.prodH_sub,
      unclassifiedSpec.root_const_iff] at h
    revert h; decide
  · intro v hv f hf p hp
    obtain ⟨g, hg, hgb⟩ := (unclassifiedSpec.root_meaning (by decide) v).1 hv
    rw [hf] at hg
    have hfg : f = g := by
      have := List.ofFn_injective (Value.tup.inj hg)
      funext i; exact Value.atom.inj (congrFun this i)
    subst hfg
    obtain ⟨-, k, -, -, hc⟩ := hgb p
    rw [hp] at hc; simp [unclassifiedSpec] at hc

/-- Two perspectives; bearer `100` is in class `0` of perspective `0` and in class `1`, tagged `5`,
which names no perspective; bearer `200` is in class `2` of perspective `1`. -/
def untaggedSpec : Spec where
  np := 2
  ks := [0, 5, 1]
  bs := [100, 200]
  cls k b := ((k == 0 || k == 1) && b == 100) || (k == 2 && b == 200)

/-- **A class tagged with no existing perspective** does not break well-formedness, although its
bearer is also classified by perspective `0`: the criterion is about perspective tags, not about the
number of classes of a bearer. -/
theorem untagged_class :
    untaggedSpec.prodOrg.wellFormed = true ∧ untaggedSpec.cls 0 100 = true ∧
      untaggedSpec.cls 1 100 = true := ⟨untaggedSpec.prod_wellFormed_iff.2 (by decide), rfl, rfl⟩

end Boundary

/-! ### Product meaning on instances, derived -/

namespace Px
/-- Two perspectives, one class each; bearer `100` in perspective `0`, bearer `200` in perspective
`1`. -/
def spec : Spec where
  np := 2
  ks := [0, 1]
  bs := [100, 200]
  cls k b := (k == 0 && b == 100) || (k == 1 && b == 200)

/-- The product organization is well formed (`Spec.prod_wellFormed_iff`). -/
theorem prod_wellFormed : spec.prodOrg.wellFormed = true := spec.prod_wellFormed_iff.2 (by decide)

theorem n_eq : spec.n = 7 := by decide

/-- The root is partitioned (`Spec.root_partitioned_iff`). -/
theorem root_partitioned : spec.prodH.partitioned ⟨0, by decide⟩ = true :=
  spec.root_partitioned_iff.2 (by decide)

/-- Perspective `p` classifies exactly bearer `100 (p + 1)`. -/
theorem bearer_iff (p b : ℕ) (hp : p < 2) : spec.Bearer p b ↔ b = 100 * (p + 1) := by
  constructor
  · rintro ⟨hb, k, hk, hkp, hc⟩
    simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at hb
    have hk2 : k < 2 := hk
    interval_cases p <;> interval_cases k <;> rcases hb with rfl | rfl <;> simp_all [spec]
  · intro h; subst h
    refine ⟨by interval_cases p <;> simp [spec], p, hp, by interval_cases p <;> rfl,
      by interval_cases p <;> rfl⟩

/-- **The root means tuples**, one entry per perspective, in label order (from `Spec.root_meaning`). -/
theorem root_meaning (v : Value Nat) :
    OrdMeans spec.prodOrg.H spec.prodOrg.μ ⟨0, by decide⟩ v ↔
      v = .tup [.atom 100, .atom 200] := by
  show OrdMeans spec.prodH spec.μF spec.rootF v ↔ _
  rw [spec.root_meaning (by decide)]
  constructor
  · rintro ⟨f, rfl, hf⟩
    have h0 := (bearer_iff 0 _ (by decide)).1 (hf ⟨0, by decide⟩)
    have h1 := (bearer_iff 1 _ (by decide)).1 (hf ⟨1, by decide⟩)
    have e : ∀ g : Fin spec.np → Value ℕ, List.ofFn g = [g ⟨0, by decide⟩, g ⟨1, by decide⟩] :=
      fun g => rfl
    rw [e, h0, h1]
  · rintro rfl
    exact ⟨fun p => 100 * (p.val + 1), rfl, fun p => (bearer_iff p _ p.2).2 rfl⟩

/-- **Constituent, not member** (from `Spec.root_const_not_member`). -/
theorem const_not_member (b : Nat) (hb : b = 100 ∨ b = 200) :
    ConstituentOf spec.prodOrg.H spec.prodOrg.μ ⟨0, by decide⟩ b ∧
      ¬ OrdMeans spec.prodOrg.H spec.prodOrg.μ ⟨0, by decide⟩ (.atom b) := by
  have h := spec.root_const_not_member (by decide) b
  refine ⟨h.1.2 ?_, h.2⟩
  rcases hb with rfl | rfl
  · exact ⟨0, by decide, (bearer_iff 0 100 (by decide)).2 rfl⟩
  · exact ⟨1, by decide, (bearer_iff 1 200 (by decide)).2 rfl⟩

/-- A third perspective with no classified bearer. -/
def spec0 : Spec := { spec with np := 3, ks := [0, 1, 2] }

/-- **Annihilation**: the empty third perspective empties the root's meaning
(`Spec.root_meaning_empty_iff`), while the root's constituents are unchanged. -/
theorem annihilated :
    spec0.prodOrg.wellFormed = true ∧
      ordMeaning spec0.prodOrg.H spec0.prodOrg.μ ⟨0, by decide⟩ = [] ∧
      spec0.prodOrg.constSet ⟨0, by decide⟩ = [100, 200] := by
  refine ⟨spec0.prod_wellFormed_iff.2 (by decide), ?_, by decide⟩
  show ordMeaning spec0.prodH spec0.μF spec0.rootF = []
  apply List.eq_nil_iff_forall_not_mem.2
  intro v hv
  rw [mem_ordMeaning _ _ spec0.prod_acyclic] at hv
  refine (spec0.root_meaning_empty_iff (by decide)).2 ⟨2, by decide, fun b => ?_⟩ v hv
  rintro ⟨-, k, hk, hkp, hc⟩
  have hk3 : k < 3 := hk
  interval_cases k <;> simp_all [spec0, spec]

/-- Bearer `100` in two classes of the *same* perspective. -/
def specW : Spec where
  np := 2
  ks := [0, 0, 1]
  bs := [100, 200]
  cls k b := ((k == 0 || k == 1) && b == 100) || (k == 2 && b == 200)

/-- **Overlap within one perspective is allowed**: the product organization is well formed
(`Spec.prod_wellFormed_iff`) and its root still means the single tuple `(100, 200)`.  The executable
interpreter lists that tuple once per class through which it is reached (hence `dedup`): list
multiplicity of a computed meaning is not a count. -/
theorem overlap_within_perspective :
    specW.prodOrg.wellFormed = true ∧
      (ordMeaning specW.prodOrg.H specW.prodOrg.μ ⟨0, by decide⟩).dedup = [.tup [.atom 100, .atom 200]] := by
  exact ⟨specW.prod_wellFormed_iff.2 (by decide), by decide⟩

end Px

/-! ### Nested orthogonality (`Nx`), hand-built: a partitioned blob inside a partitioned blob -/

namespace Nx
/-- `0` root, partitioned into `1` and `2`; `1` partitioned into atoms `3` and `4`; `2` an atom.
Model: `3 ↦ [10]`, `4 ↦ [11]`, `2 ↦ [12]`. -/
def H : FinHigraph 5 :=
  ⟨fun x => match x.val with | 0 => [1, 2] | 1 => [3, 4] | _ => [],
   fun x y => if x.val = 0 then (if y.val = 1 then 0 else 1) else if x.val = 1 then (if y.val = 3 then 0 else 1) else 0,
   []⟩
/-- The model of `Nx`. -/
def μ : Fin 5 → List ℕ := fun x => match x.val with | 2 => [12] | 3 => [10] | 4 => [11] | _ => []
def O : Cascade.Org := ⟨5, H, μ⟩

theorem wellFormed : O.wellFormed = true := by decide

/-- One entry of a two-component tuple drawn from each component. -/
theorem forall₂_pair {α β : Type} {R : α → β → Prop} {a b : α} {vs : List β} :
    List.Forall₂ R [a, b] vs ↔ ∃ v w, vs = [v, w] ∧ R a v ∧ R b w := by
  constructor
  · intro h
    cases h with
    | cons h1 h2 => cases h2 with
      | cons h3 h4 => cases h4; exact ⟨_, _, rfl, h1, h3⟩
  · rintro ⟨v, w, rfl, h1, h2⟩; exact .cons h1 (.cons h2 .nil)

theorem inner_meaning (v : Value Nat) :
    OrdMeans O.H O.μ ⟨1, by decide⟩ v ↔ v = .tup [.atom 10, .atom 11] := by
  show OrdMeans H μ 1 v ↔ _
  rw [ordMeans_partitioned_iff _ _ (by decide), show H.labels 1 = [0, 1] by decide]
  have c0 : H.component 1 0 = [3] := by decide
  have c1 : H.component 1 1 = [4] := by decide
  simp only [forall₂_pair, c0, c1, List.mem_singleton, exists_eq_left,
    ordMeans_atomic_iff H μ (x := 3) rfl, ordMeans_atomic_iff H μ (x := 4) rfl]
  constructor
  · rintro ⟨vs, rfl, v, w, rfl, ⟨d, hd, rfl⟩, ⟨e, he, rfl⟩⟩
    rw [show μ 3 = [10] from rfl, List.mem_singleton] at hd
    rw [show μ 4 = [11] from rfl, List.mem_singleton] at he
    subst hd he; rfl
  · rintro rfl; exact ⟨_, rfl, _, _, rfl, ⟨10, by simp [μ], rfl⟩, ⟨11, by simp [μ], rfl⟩⟩

/-- **Nested orthogonality gives nested tuples**, by two applications of
`Cascade.FinHigraph.ordMeans_partitioned_iff`. -/
theorem nested_meaning (v : Value Nat) :
    OrdMeans O.H O.μ ⟨0, by decide⟩ v ↔ v = .tup [.tup [.atom 10, .atom 11], .atom 12] := by
  show OrdMeans H μ 0 v ↔ _
  rw [ordMeans_partitioned_iff _ _ (by decide), show H.labels 0 = [0, 1] by decide]
  have c0 : H.component 0 0 = [1] := by decide
  have c1 : H.component 0 1 = [2] := by decide
  simp only [forall₂_pair, c0, c1, List.mem_singleton, exists_eq_left,
    ordMeans_atomic_iff H μ (x := 2) rfl]
  have hi : ∀ w, OrdMeans H μ 1 w ↔ w = .tup [.atom 10, .atom 11] := inner_meaning
  simp only [hi]
  constructor
  · rintro ⟨vs, rfl, v, w, rfl, rfl, ⟨d, hd, rfl⟩⟩
    rw [show μ 2 = [12] from rfl, List.mem_singleton] at hd
    subst hd; rfl
  · rintro rfl; exact ⟨_, rfl, _, _, rfl, rfl, ⟨12, by simp [μ], rfl⟩⟩

/-- Component participation (the `inComponent` atom) at both levels. -/
theorem in_components :
    O.compMember ⟨0, by decide⟩ 0 10 = true ∧ O.compMember ⟨0, by decide⟩ 1 12 = true ∧
      O.compMember ⟨1, by decide⟩ 1 11 = true ∧ O.compMember ⟨1, by decide⟩ 1 10 = false := by decide

end Nx

end Organization.CellGen
