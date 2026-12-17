import Research.WindowCofinality

/-!
# B065 — exact realization of compatible window families

Nothing here is adopted.  Plain product setting, reusing
`Research.WindowGluing.{res, resSub, PairwiseCompatible}`,
`Research.B047.DirectedFiniteLocal.exists_agree` and
`Research.WindowCofinality.{CountablyCofinal, labels, extend, cofinal_of_labels}`.

Constituents `P`, value types `V p`, windows `U : ι → Set P`, local sets
`e i : Set (∀ p : U i, V p)`.

* Compatibility is `Research.WindowGluing.PairwiseCompatible U e` (agreement of images on every
  pairwise overlap).  `pairwise_iff_subCompatible`: on a directed family it is the commission's
  compatibility along inclusions — whenever `U i ⊆ U j`, restricting `e j` to `U i` gives exactly
  `e i`; every family here is directed, so there is one notion.
* `ExactlyRealized U e`: every `z ∈ e i` is the restriction of a whole `g`
  (`∀ j, res (U j) g ∈ e j`).
* `exact_iff_cofinal`: for a nonempty directed cover, exact realization of every nonempty
  compatible family for every choice of value types ⇔ `CountablyCofinal U`.
* `exact_of_compact_closed`: compact T1 value spaces and closed local sets: every compatible
  family is exactly realized, on any directed cover (no cofinality).  `exact_of_finite_closed`:
  the finite discrete case.
* `exact_of_countable_infinite`: finite windows, fixed value types, at most countably many
  constituents with infinite value type: every compatible family is exactly realized.
  `not_exact_of_uncountable_infinite`: uncountably many infinite-valued constituents give a
  nonempty compatible family with no whole.  `exact_iff_countable_infinite` combines them.
-/

set_option autoImplicit false

namespace Research.B065.WindowRealization

open Cascade.Answer Research.WindowGluing Research.B026.Factor Research.WindowCofinality
open Research.B047.DirectedFiniteLocal (exists_agree)

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

/-- Exact realization: every admitted local reading is the restriction of a whole, i.e. of a
full assignment all of whose window readings are admitted. -/
def ExactlyRealized (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p)) : Prop :=
  ∀ i, ∀ z ∈ e i, ∃ g : ∀ p, V p, (∀ j, res (U j) g ∈ e j) ∧ res (U i) g = z

/-- A compatible family restricts exactly along inclusions: when `U i ⊆ U j`, the restriction of
`e j` to `U i` is exactly `e i` (image equality).  No directedness is needed for this half. -/
theorem subCompatible_of_pairwise {e : ∀ i, Set (∀ p : U i, V p)}
    (hc : PairwiseCompatible U e) : ∀ i j (h : U i ⊆ U j), Field (e j) (resSub h) = e i := by
  intro i j h
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hwy⟩ := exists_agree hc i j hy
    have hwe : w = resSub h y := funext fun p => hwy p.1 p.2 (h p.2)
    rw [← hwe]
    exact hw
  · intro hz
    obtain ⟨w, hw, hwz⟩ := exists_agree hc j i hz
    exact ⟨w, hw, funext fun p => hwz p.1 (h p.2) p.2⟩

/-- On a directed family, compatibility (`PairwiseCompatible`: agreement of images on every
pairwise overlap) is compatibility along inclusions, the commission's form: whenever `U i ⊆ U j`,
restricting `e j` to `U i` gives exactly `e i`.  Off directed families the inclusion form is
weaker (two incomparable windows are not constrained by it at all), so it is a criterion for
`PairwiseCompatible` on directed families and not a second notion. -/
theorem pairwise_iff_subCompatible (hd : Directed (· ⊆ ·) U)
    (e : ∀ i, Set (∀ p : U i, V p)) :
    PairwiseCompatible U e ↔ ∀ i j (h : U i ⊆ U j), Field (e j) (resSub h) = e i := by
  refine ⟨subCompatible_of_pairwise, fun hs i j => ?_⟩
  obtain ⟨k, hik, hjk⟩ := hd i j
  rw [← hs i k hik, ← hs j k hjk]
  simp only [Cascade.Answer.Field, Set.image_image]
  rfl

/-! ## 1. Universal exact realization is countable cofinality -/

/-- **For a nonempty directed cover: every nonempty compatible family, for every choice of value
types, is exactly realized iff some countable sequence of windows is cofinal.** -/
theorem exact_iff_cofinal [Nonempty ι] (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i) :
    (∀ (V : P → Type) (e : ∀ i, Set (∀ p : U i, V p)), (∀ i, (e i).Nonempty) →
        PairwiseCompatible U e → ExactlyRealized U e) ↔ CountablyCofinal U := by
  constructor
  · intro h
    let i := Classical.arbitrary ι
    obtain ⟨z, hz⟩ := labels_nonempty U i
    obtain ⟨g, hg, -⟩ := h (fun _ => ℕ × ι) (fun i => labels U (U i))
      (fun i => labels_nonempty U i) (labels_compatible U) i z hz
    exact cofinal_of_labels hd hv hg
  · intro h V e _ hs i z hz
    exact extend hd hv h hs i hz

/-- **The single window-label family decides.** For a nonempty directed cover, the labels
family (each point a number and the name of a window containing it; boundedly many numbers per
window; equal numbers name the same window) is nonempty and compatible, and it has a whole iff
the cover is countably cofinal. -/
theorem labels_whole_iff_cofinal [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) :
    (∀ i, (labels U (U i)).Nonempty) ∧
      PairwiseCompatible (V := fun _ => ℕ × ι) U (fun i => labels U (U i)) ∧
      ((∃ g : P → ℕ × ι, ∀ i, res (V := fun _ => ℕ × ι) (U i) g ∈ labels U (U i)) ↔
        CountablyCofinal U) :=
  ⟨labels_nonempty U, labels_compatible U, (cofinal_iff_one_test hd hv).symm⟩

/-! ## 2. Compact value spaces and closed local sets -/

/-- **Compactness and closedness suffice on any directed cover.** If every value space is
compact and T1 and every local set is closed in the product topology on its window, every
compatible family is exactly realized.  No cofinality, no size restriction on windows. -/
theorem exact_of_compact_closed [∀ p, TopologicalSpace (V p)] [∀ p, CompactSpace (V p)]
    [∀ p, T1Space (V p)] (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    {e : ∀ i, Set (∀ p : U i, V p)} (hcl : ∀ i, IsClosed (e i)) (hc' : PairwiseCompatible U e) :
    ExactlyRealized U e := by
  classical
  have hc := subCompatible_of_pairwise hc'
  intro K z hz
  haveI : Nonempty ι := ⟨K⟩
  have hne : ∀ p, Nonempty (V p) := by
    intro p
    obtain ⟨j, hj⟩ := hv p
    obtain ⟨w, -, -⟩ := exists_agree hc' j K hz
    exact ⟨w ⟨p, hj⟩⟩
  have hres : ∀ i, Continuous (res (V := V) (U i)) := fun i =>
    continuous_pi fun p => continuous_apply p.1
  let s0 : Set (∀ p, V p) := res (U K) ⁻¹' {z}
  let t : ι → Set (∀ p, V p) := fun i => res (U i) ⁻¹' e i
  have hs0 : IsCompact s0 := (isClosed_singleton.preimage (hres K)).isCompact
  have ht : ∀ i, IsClosed (t i) := fun i => (hcl i).preimage (hres i)
  obtain ⟨g, hg0, hg⟩ := hs0.inter_iInter_nonempty t ht (by
    intro u
    obtain ⟨k, hk⟩ := hd.finset_le (insert K u)
    have hKk : U K ⊆ U k := hk K (Finset.mem_insert_self _ _)
    obtain ⟨y, hy, hyz⟩ := exists_agree hc' k K hz
    let g : ∀ p, V p := fun p =>
      if hp : p ∈ U k then y ⟨p, hp⟩ else Classical.choice (hne p)
    have hgk : ∀ i, U i ⊆ U k → res (U i) g ∈ e i := by
      intro i hik
      have hgy : res (U i) g = resSub hik y := by
        funext p
        simp only [res, resSub, g]
        rw [dif_pos (hik p.2)]
      rw [hgy, ← hc i k hik]
      exact ⟨y, hy, rfl⟩
    refine ⟨g, ?_, ?_⟩
    · show res (U K) g = z
      funext p
      simp only [res, g]
      rw [dif_pos (hKk p.2)]
      exact hyz p.1 (hKk p.2) p.2
    · simp only [Set.mem_iInter]
      intro i hi
      exact hgk i (hk i (Finset.mem_insert_of_mem hi)))
  simp only [Set.mem_iInter] at hg
  exact ⟨g, hg, hg0⟩

/-- **Finite value types, closed local sets.** With each value type finite and discrete, every
compatible family of closed local sets is exactly realized on any directed cover. -/
theorem exact_of_finite_closed [∀ p, TopologicalSpace (V p)] [∀ p, DiscreteTopology (V p)]
    [∀ p, Finite (V p)] (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    {e : ∀ i, Set (∀ p : U i, V p)} (hcl : ∀ i, IsClosed (e i)) (hc : PairwiseCompatible U e) :
    ExactlyRealized U e :=
  exact_of_compact_closed hd hv hcl hc

/-- Consistency check against B047: with finite windows and finite discrete value types every
local set is closed, so every compatible family is exactly realized.  (This is the case "no
infinite value type" of `exact_of_countable_infinite` below; kept unnamed as the second proof.) -/
example [∀ p, Finite (V p)] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) (hfin : ∀ i, (U i).Finite)
    {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e) : ExactlyRealized U e := by
  letI : ∀ p, TopologicalSpace (V p) := fun _ => ⊥
  haveI : ∀ p, DiscreteTopology (V p) := fun _ => ⟨rfl⟩
  refine exact_of_finite_closed hd hv (fun i => ?_) hc
  haveI : Finite (U i) := (hfin i).to_subtype
  exact isClosed_discrete _

/-! ## 3. Finite windows: countably many infinite-valued constituents -/

/-- **Finite windows, countably many infinite-valued constituents.** With fixed value types, a
directed cover by finite windows, and at most countably many constituents whose value type is
infinite, every compatible family is exactly realized. -/
theorem exact_of_countable_infinite (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (hfin : ∀ i, (U i).Finite) (hinf : {p | Infinite (V p)}.Countable)
    {e : ∀ i, Set (∀ p : U i, V p)} (hc' : PairwiseCompatible U e) : ExactlyRealized U e := by
  classical
  have hc := subCompatible_of_pairwise hc'
  intro K z hz
  haveI : Nonempty ι := ⟨K⟩
  have hne : ∀ p, Nonempty (V p) := by
    intro p
    obtain ⟨j, hj⟩ := hv p
    obtain ⟨w, -, -⟩ := exists_agree hc' j K hz
    exact ⟨w ⟨p, hj⟩⟩
  letI : ∀ p, TopologicalSpace (V p) := fun _ => ⊥
  haveI : ∀ p, DiscreteTopology (V p) := fun _ => ⟨rfl⟩
  -- an increasing chain of windows, starting at `K`, covering the infinite-valued constituents
  choose w hw using hv
  obtain ⟨c, hcr⟩ : ∃ c : ℕ → ι, w '' {p | Infinite (V p)} ⊆ Set.range c :=
    Set.countable_iff_exists_subset_range.mp (hinf.image w)
  choose b hb hb' using fun i j => hd i j
  let F : ℕ → ι := fun n => Nat.rec K (fun n v => b v (c n)) n
  have hmono : Monotone (fun n => U (F n)) :=
    monotone_nat_of_le_succ (fun n => hb (F n) (c n))
  have hFinf : ∀ p, Infinite (V p) → ∃ n, p ∈ U (F n) := by
    intro p hp
    obtain ⟨n, hn⟩ := hcr ⟨p, hp, rfl⟩
    refine ⟨n + 1, hb' (F n) (c n) ?_⟩
    rw [hn]
    exact hw p
  -- extend `z` along the chain
  choose step hs ha using fun n (x : ∀ p : U (F n), V p) (hx : x ∈ e (F n)) =>
    exists_agree hc' (F (n+1)) (F n) hx
  let xs : ∀ n, e (F n) := fun n => Nat.rec (motive := fun n => e (F n)) ⟨z, hz⟩
    (fun n x => ⟨step n x.1 x.2, hs n x.1 x.2⟩) n
  have coh : ∀ n m, n ≤ m → ∀ p (hn : p ∈ U (F n)) (hm' : p ∈ U (F m)),
      (xs m).1 ⟨p, hm'⟩ = (xs n).1 ⟨p, hn⟩ := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro p hp hp'; rfl
    | succ m hnm ih =>
      intro p hp hp'
      have hpM : p ∈ U (F m) := hmono hnm hp
      exact (ha m (xs m).1 (xs m).2 p hp' hpM).trans (ih p hp hpM)
  -- the chain reading, as a total function
  let A : P → Prop := fun p => ∃ n, p ∈ U (F n)
  let nA : P → ℕ := fun p => if hp : A p then Nat.find hp else 0
  have hnA : ∀ p, A p → p ∈ U (F (nA p)) := by
    intro p hp
    simp only [nA, dif_pos hp]
    exact Nat.find_spec hp
  let h0 : ∀ p, V p := fun p =>
    if hp : A p then (xs (nA p)).1 ⟨p, hnA p hp⟩ else Classical.choice (hne p)
  have hh0 : ∀ n p (hp : p ∈ U (F n)), h0 p = (xs n).1 ⟨p, hp⟩ := by
    intro n p hp
    have hA : A p := ⟨n, hp⟩
    simp only [h0, dif_pos hA]
    rcases le_total n (nA p) with hle | hle
    · exact coh n (nA p) hle p hp (hnA p hA)
    · exact (coh (nA p) n hle p (hnA p hA) hp).symm
  -- the compact set of completions of the chain reading
  let s : ∀ p, Set (V p) := fun p => if A p then {h0 p} else Set.univ
  let S0 : Set (∀ p, V p) := Set.pi Set.univ s
  have hS0 : IsCompact S0 := by
    refine isCompact_univ_pi fun p => ?_
    by_cases hp : A p
    · simp only [s, if_pos hp]
      exact isCompact_singleton
    · simp only [s, if_neg hp]
      haveI : Finite (V p) := not_infinite_iff_finite.mp fun hi => hp (hFinf p hi)
      exact isCompact_univ
  let t : ι → Set (∀ p, V p) := fun i => res (U i) ⁻¹' e i
  have ht : ∀ i, IsClosed (t i) := by
    intro i
    haveI : Finite (U i) := (hfin i).to_subtype
    exact (isClosed_discrete (e i)).preimage (continuous_pi fun p => continuous_apply p.1)
  obtain ⟨g, hg0, hg⟩ := hS0.inter_iInter_nonempty t ht (by
    intro u
    -- a chain stage containing every chain-covered point of the finitely many windows in `u`
    let N : ℕ := u.sup fun W => (hfin W).toFinset.sup nA
    have hN : ∀ W ∈ u, ∀ p ∈ U W, A p → p ∈ U (F N) := by
      intro W hW p hpW hp
      refine hmono ?_ (hnA p hp)
      exact (Finset.le_sup (f := nA) ((hfin W).mem_toFinset.mpr hpW)).trans
        (Finset.le_sup (f := fun W => (hfin W).toFinset.sup nA) hW)
    obtain ⟨k, hk⟩ := hd.finset_le (insert (F N) u)
    have hNk : U (F N) ⊆ U k := hk (F N) (Finset.mem_insert_self _ _)
    obtain ⟨y, hy, hyx⟩ := exists_agree hc' k (F N) (xs N).2
    let g : ∀ p, V p := fun p =>
      if A p then h0 p else if hp : p ∈ U k then y ⟨p, hp⟩ else Classical.choice (hne p)
    refine ⟨g, ?_, ?_⟩
    · intro p _
      by_cases hp : A p
      · simp only [g, s, if_pos hp]
        exact Set.mem_singleton _
      · simp only [s, if_neg hp]
        exact Set.mem_univ _
    · simp only [Set.mem_iInter]
      intro W hW
      have hWk : U W ⊆ U k := hk W (Finset.mem_insert_of_mem hW)
      have hgy : res (U W) g = resSub hWk y := by
        funext p
        simp only [res, resSub, g]
        by_cases hp : A p
        · rw [if_pos hp]
          have hpN := hN W hW p.1 p.2 hp
          rw [hh0 N p.1 hpN]
          exact (hyx p.1 (hWk p.2) hpN).symm
        · rw [if_neg hp, dif_pos (hWk p.2)]
      show res (U W) g ∈ e W
      rw [hgy, ← hc W k hWk]
      exact ⟨y, hy, rfl⟩)
  simp only [Set.mem_iInter] at hg
  refine ⟨g, hg, ?_⟩
  funext p
  have hA : A p := ⟨0, p.2⟩
  have hgp : g p.1 ∈ s p.1 := hg0 p.1 (Set.mem_univ _)
  simp only [s, if_pos hA] at hgp
  show g p.1 = z p
  rw [Set.mem_singleton_iff.mp hgp, hh0 0 p.1 p.2]
  rfl

/-- On each window: every infinite-valued constituent carries a coded natural number
(through a fixed embedding `ℕ ↪ V p`), distinct infinite-valued constituents distinct numbers. -/
def codes (emb : ∀ p, Infinite (V p) → ℕ ↪ V p) (A : Set P) : Set (∀ p : A, V p) :=
  {x | ∃ ℓ : A → ℕ, (∀ p : A, ∀ hp : Infinite (V p.1), x p = emb p.1 hp (ℓ p)) ∧
    ∀ p q : A, Infinite (V p.1) → Infinite (V q.1) → ℓ p = ℓ q → p = q}

theorem codes_nonempty [∀ p, Nonempty (V p)] (emb : ∀ p, Infinite (V p) → ℕ ↪ V p)
    {A : Set P} (hA : A.Finite) : (codes emb A).Nonempty := by
  classical
  haveI : Finite A := hA.to_subtype
  obtain ⟨ℓ, hℓ⟩ := exists_injective_nat A
  refine ⟨fun p => if hp : Infinite (V p.1) then emb p.1 hp (ℓ p)
    else Classical.arbitrary _, ℓ, fun p hp => by simp only [dif_pos hp],
    fun p q _ _ h => hℓ h⟩

theorem codes_image [∀ p, Nonempty (V p)] (emb : ∀ p, Infinite (V p) → ℕ ↪ V p)
    {A B : Set P} (h : A ⊆ B) (hB : B.Finite) :
    Field (codes emb B) (resSub h) = codes emb A := by
  classical
  haveI : Finite B := hB.to_subtype
  ext z
  constructor
  · rintro ⟨x, ⟨ℓ, hx, hℓ⟩, rfl⟩
    refine ⟨fun p => ℓ ⟨p.1, h p.2⟩, fun p hp => hx ⟨p.1, h p.2⟩ hp, ?_⟩
    intro p q hp hq hpq
    have := hℓ ⟨p.1, h p.2⟩ ⟨q.1, h q.2⟩ hp hq hpq
    exact Subtype.ext (Subtype.mk.inj this)
  · rintro ⟨ℓ, hz, hℓ⟩
    haveI : Finite A := Finite.Set.subset B h
    obtain ⟨c, hcinj⟩ := exists_injective_nat B
    obtain ⟨M, hM⟩ : ∃ M, ∀ a, ℓ a ≤ M := by
      obtain ⟨M, hM⟩ := (Set.finite_range ℓ).bddAbove
      exact ⟨M, fun a => hM ⟨a, rfl⟩⟩
    let ℓ' : B → ℕ := fun p => if hp : p.1 ∈ A then ℓ ⟨p.1, hp⟩ else M + 1 + c p
    let x : ∀ p : B, V p := fun p =>
      if hp : p.1 ∈ A then z ⟨p.1, hp⟩
      else if hi : Infinite (V p.1) then emb p.1 hi (ℓ' p) else Classical.arbitrary _
    refine ⟨x, ⟨ℓ', ?_, ?_⟩, ?_⟩
    · intro p hi
      by_cases hp : p.1 ∈ A
      · simp only [x, ℓ', dif_pos hp]
        exact hz ⟨p.1, hp⟩ hi
      · simp only [x, dif_neg hp, dif_pos hi]
    · intro p q hpi hqi hpq
      by_cases hp : p.1 ∈ A
      · by_cases hq : q.1 ∈ A
        · simp only [ℓ', dif_pos hp, dif_pos hq] at hpq
          have := hℓ ⟨p.1, hp⟩ ⟨q.1, hq⟩ hpi hqi hpq
          exact Subtype.ext (Subtype.mk.inj this)
        · simp only [ℓ', dif_pos hp, dif_neg hq] at hpq
          have := hM ⟨p.1, hp⟩
          omega
      · by_cases hq : q.1 ∈ A
        · simp only [ℓ', dif_neg hp, dif_pos hq] at hpq
          have := hM ⟨q.1, hq⟩
          omega
        · simp only [ℓ', dif_neg hp, dif_neg hq] at hpq
          exact hcinj (by omega)
    · funext p
      simp only [resSub, x, dif_pos p.2]

/-- **Uncountably many infinite-valued constituents defeat exact realization**, on any directed
cover by finite windows: the coded-distinct-numbers family is nonempty and compatible but has no
whole. -/
theorem not_exact_of_uncountable_infinite [∀ p, Nonempty (V p)] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) (hfin : ∀ i, (U i).Finite)
    (hinf : ¬ {p | Infinite (V p)}.Countable) :
    ∃ e : ∀ i, Set (∀ p : U i, V p), (∀ i, (e i).Nonempty) ∧ PairwiseCompatible U e ∧
      ¬ ∃ g : ∀ p, V p, ∀ i, res (U i) g ∈ e i := by
  classical
  let emb : ∀ p, Infinite (V p) → ℕ ↪ V p := fun p hp => @Infinite.natEmbedding _ hp
  refine ⟨fun i => codes emb (U i), fun i => codes_nonempty emb (hfin i),
    fun i j => (codes_image emb Set.inter_subset_left (hfin i)).trans
      (codes_image emb Set.inter_subset_right (hfin j)).symm, ?_⟩
  rintro ⟨g, hg⟩
  apply hinf
  -- the number coded at each infinite-valued constituent
  have hcode : ∀ p (hp : Infinite (V p)), ∃ n, emb p hp n = g p := by
    intro p hp
    obtain ⟨i, hi⟩ := hv p
    obtain ⟨ℓ, hx, -⟩ := hg i
    exact ⟨ℓ ⟨p, hi⟩, (hx ⟨p, hi⟩ hp).symm⟩
  let L : {p | Infinite (V p)} → ℕ := fun p => Classical.choose (hcode p.1 p.2)
  have hL : ∀ p, emb p.1 p.2 (L p) = g p.1 := fun p => Classical.choose_spec (hcode p.1 p.2)
  have hLinj : Function.Injective L := by
    intro p q hpq
    obtain ⟨i, hi⟩ := hv p.1
    obtain ⟨j, hj⟩ := hv q.1
    obtain ⟨k, hik, hjk⟩ := hd i j
    obtain ⟨ℓ, hx, hℓ⟩ := hg k
    have ep : L p = ℓ ⟨p.1, hik hi⟩ :=
      (emb p.1 p.2).injective ((hL p).trans (hx ⟨p.1, hik hi⟩ p.2))
    have eq' : L q = ℓ ⟨q.1, hjk hj⟩ :=
      (emb q.1 q.2).injective ((hL q).trans (hx ⟨q.1, hjk hj⟩ q.2))
    have := hℓ ⟨p.1, hik hi⟩ ⟨q.1, hjk hj⟩ p.2 q.2 (ep.symm.trans (hpq.trans eq'))
    exact Subtype.ext (Subtype.mk.inj this)
  haveI : Countable {p | Infinite (V p)} := hLinj.countable
  exact Set.to_countable _

/-- **Finite windows, fixed (inhabited) value types: every compatible family is exactly realized
iff at most countably many constituents have an infinite value type.** -/
theorem exact_iff_countable_infinite [∀ p, Nonempty (V p)] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) (hfin : ∀ i, (U i).Finite) :
    (∀ e : ∀ i, Set (∀ p : U i, V p), PairwiseCompatible U e → ExactlyRealized U e) ↔
      {p | Infinite (V p)}.Countable := by
  constructor
  · intro h
    by_contra hinf
    obtain ⟨e, hne, hc, hno⟩ := not_exact_of_uncountable_infinite hd hv hfin hinf
    obtain ⟨p, -⟩ : {p | Infinite (V p)}.Nonempty := by
      by_contra hem
      exact hinf (Set.not_nonempty_iff_eq_empty.mp hem ▸ Set.countable_empty)
    obtain ⟨i, -⟩ := hv p
    obtain ⟨z, hz⟩ := hne i
    obtain ⟨g, hg, -⟩ := h e hc i z hz
    exact hno ⟨g, hg⟩
  · exact fun hinf e hc => exact_of_countable_infinite hd hv hfin hinf hc

/-! ## Small and adverse cases -/

open Research.B047.DirectedFiniteLocal (W_directed) in
/-- Small case: on `ℕ` with all finite windows and `ℕ` values (every constituent
infinite-valued, countably many), every compatible family is exactly realized. -/
theorem nat_finite_windows_exact (e : ∀ F : Finset ℕ, Set (∀ p : W F, ℕ))
    (hc : PairwiseCompatible (V := fun _ => ℕ) W e) : ExactlyRealized (V := fun _ => ℕ) W e :=
  exact_of_countable_infinite W_directed W_cover (fun F => Finset.finite_toSet F)
    (Set.to_countable _) hc

open Research.B047.DirectedFiniteLocal (W_directed) in
/-- Adverse case, consistency with B026: all finite windows of `ℝ` are not countably cofinal
(otherwise `free_of_cofinal` would contradict `Uncountable.univ_jd_not_glue`). -/
theorem real_finite_windows_not_cofinal : ¬ CountablyCofinal (W (Q := ℝ)) := fun h =>
  (Uncountable.univ_jd_not_glue (Q := ℝ) not_countable).2.2
    (free_of_cofinal W_directed W_cover h _)

open Research.B047.DirectedFiniteLocal (W_directed) in
/-- Adverse case for §2 (compactness cannot be dropped): on `ℝ` with all finite windows and `ℕ`
values (discrete, not compact; every local set closed), some nonempty compatible family has no
whole. -/
theorem real_nat_not_exact :
    ∃ e : ∀ F : Finset ℝ, Set (∀ p : W F, ℕ), (∀ F, (e F).Nonempty) ∧
      PairwiseCompatible (V := fun _ => ℕ) W e ∧
        ¬ ∃ g : ℝ → ℕ, ∀ F, res (V := fun _ => ℕ) (W F) g ∈ e F :=
  not_exact_of_uncountable_infinite W_directed W_cover (fun F => Finset.finite_toSet F)
    (by
      have : {p : ℝ | Infinite ℕ} = Set.univ := Set.eq_univ_of_forall fun _ => inferInstance
      rw [this]
      exact fun h => not_countable (Set.countable_univ_iff.mp h))

end Research.B065.WindowRealization
