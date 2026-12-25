import CascadeMemory.Form.Glue.Windows.Cofinality

/-!
# Exact realization of compatible window families

Constituents `P`, value types `V p`, windows `U : ι → Set P`, local sets
`e i : Set (∀ p : U i, V p)`.

* Compatibility is `Cascade.Form.Glue.Windows.JoinDependency.PairwiseCompatible U e` (agreement of
  images on every pairwise overlap).  It implies compatibility along inclusions: whenever
  `U i ⊆ U j`, restricting `e j` to `U i` gives exactly `e i` (`subCompatible_of_pairwise`).  On a
  directed family the two are equivalent (`pairwise_iff_subCompatible`).
* `ExactlyRealized U e`: every `z ∈ e i` is the restriction of a whole `g`
  (`∀ j, res (U j) g ∈ e j`).
* `exact_iff_cofinal`: for a nonempty directed cover, exact realization of every nonempty
  compatible family for every choice of value types ⇔ `CountablyCofinal U`.
* `exact_of_closed`: closed local sets, on any directed cover, when at each constituent outside countably many windows
  the readings of some window lie in a compact set: every compatible family is exactly realized.  Windows may be
  infinite.  When every value space is compact, `J = ∅` serves.  Without compactness or the countable cover it
  fails: `not_exact_of_uncountable_infinite`, with discrete values.
* `exact_of_finite`: finite local sets on any directed cover: every compatible family is exactly realized.
  Finiteness cannot be dropped (`not_exact_of_uncountable_infinite`), nor can directedness
  (`FiniteLocalSets.triangle_boundary`).
* `exact_of_countable_infinite`: finite windows, fixed value types, at most countably many
  constituents with infinite value type: every compatible family is exactly realized.
  `not_exact_of_uncountable_infinite`: uncountably many infinite-valued constituents give a
  nonempty compatible family with no whole.  `exact_iff_countable_infinite` combines them, for
  nonempty value types.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.ExactRealization

open Filter Topology Cascade.Answer JoinDependency Agreement.Rejoining.Factorization Cofinality
open FiniteLocalSets (exists_agree)

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

/-- Exact realization: every admitted local reading is the restriction of a whole, i.e. of a
full assignment all of whose window readings are admitted. -/
def ExactlyRealized (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p)) : Prop :=
  ∀ i, ∀ z ∈ e i, ∃ g : ∀ p, V p, (∀ j, res (U j) g ∈ e j) ∧ res (U i) g = z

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

theorem pairwise_iff_subCompatible (hd : Directed (· ⊆ ·) U)
    (e : ∀ i, Set (∀ p : U i, V p)) :
    PairwiseCompatible U e ↔ ∀ i j (h : U i ⊆ U j), Field (e j) (resSub h) = e i := by
  refine ⟨subCompatible_of_pairwise, fun hs i j => ?_⟩
  obtain ⟨k, hik, hjk⟩ := hd i j
  rw [← hs i k hik, ← hs j k hjk]
  simp only [Cascade.Answer.Field, Set.image_image]
  rfl

/-! ## 1. Universal exact realization is countable cofinality -/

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

/-! ## 2. Closed local sets -/

theorem exact_of_closed [∀ p, TopologicalSpace (V p)] {e : ∀ i, Set (∀ p : U i, V p)}
    (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i) {J : Set ι} (hJ : CountablyCovered U J)
    (hV : ∀ p, (∃ i, ∃ h : p ∈ U i, ∃ C : Set (V p), IsCompact C ∧ ∀ z ∈ e i, z ⟨p, h⟩ ∈ C) ∨ ∃ j ∈ J, p ∈ U j)
    (hcl : ∀ i, IsClosed (e i)) (hc : PairwiseCompatible U e) : ExactlyRealized U e := by
  classical
  intro K z hz
  obtain ⟨F, rfl, hm, hF⟩ := exists_chain hd hJ K
  obtain ⟨g₀, hg₀, rfl⟩ := extend_over hd hv (J := Set.range F)
    ⟨F, by rintro _ ⟨n, rfl⟩; exact ⟨n, subset_rfl⟩⟩ hc _ hz
  -- readings above finitely many windows and a stage of the chain, on which they agree with `g₀`
  have h : ∀ a : Finset ι × ℕ, ∃ k, (∀ j ∈ a.1, U j ⊆ U k) ∧ ∃ y ∈ e k,
      ∀ p ∈ U (F a.2), ∀ h : p ∈ U k, y ⟨p, h⟩ = g₀ p :=
    fun a => by
      have : Nonempty ι := ⟨F 0⟩
      obtain ⟨k, hk⟩ := hd.finset_le a.1
      obtain ⟨y, hy, hyg⟩ := exists_agree hc k (F a.2) (hg₀ _ ⟨_, rfl⟩)
      exact ⟨k, hk, y, hy, fun p hp h => hyg p h hp⟩
  choose k hk y hy hyg using h
  let A : Set P := {p | ∃ n, p ∈ U (F n)}
  -- on the chain the values are fixed by `g₀`; elsewhere all readings lie in one compact set
  have hC : ∀ p, ∃ C : Set (V p), IsCompact C ∧ ∃ d ∈ C, (p ∈ A → C = {g₀ p}) ∧
      (p ∉ A → ∀ k (h : p ∈ U k), ∀ z ∈ e k, z ⟨p, h⟩ ∈ C) := fun p => by
    by_cases hp : p ∈ A
    · exact ⟨{g₀ p}, isCompact_singleton, _, rfl, fun _ => rfl, fun h => (h hp).elim⟩
    · obtain ⟨i, hi, C, hC, hCz⟩ := (hV p).resolve_right fun ⟨j, hj, hpj⟩ => hp ((hF j hj).imp fun _ h => h hpj)
      have key : ∀ k (h : p ∈ U k), ∀ z ∈ e k, z ⟨p, h⟩ ∈ C := fun k h z hk => by
        obtain ⟨w, hw, hwz⟩ := exists_agree hc i k hk
        exact hwz p hi h ▸ hCz w hw
      obtain ⟨w, hw, -⟩ := exists_agree hc i _ hz
      exact ⟨C, hC, w ⟨p, hi⟩, hCz w hw, fun h => (hp h).elim, fun _ => key⟩
  choose C hC d hd' hCA hCn using hC
  let g : Finset ι × ℕ → ∀ p, V p := fun a p => if h : p ∉ A ∧ p ∈ U (k a) then y a ⟨p, h.2⟩ else d p
  let l : Ultrafilter (Finset ι × ℕ) := .of atTop
  have hl : (l : Filter (Finset ι × ℕ)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨w, hw, hlim⟩ := (isCompact_univ_pi hC).ultrafilter_le_nhds (l.map g)
    (tendsto_principal.2 (Eventually.of_forall fun a p _ => by
      by_cases hp : p ∉ A ∧ p ∈ U (k a)
      · simpa [g, hp] using hCn p hp.1 _ hp.2 _ (hy a)
      · simpa only [g, dif_neg hp] using hd' p))
  have hdA : ∀ p ∈ A, d p = g₀ p := fun p hp => by simpa [hCA p hp] using hd' p
  refine ⟨w, fun j => (hcl j).mem_of_tendsto (b := (l : Filter (Finset ι × ℕ)))
    (f := fun a => if h : U j ⊆ U (k a) then resSub h (y a) else res (U j) g₀) ?_ ?_, funext fun p => ?_⟩
  · refine tendsto_pi_nhds.2 fun p => ((tendsto_pi_nhds.1 hlim p.1).congr' ?_)
    obtain ⟨n, hn⟩ : ∃ n, p.1 ∈ A → p.1 ∈ U (F n) := by
      by_cases hp : p.1 ∈ A
      exacts [hp.imp fun _ h _ => h, ⟨0, fun h => (hp h).elim⟩]
    filter_upwards [hl (eventually_ge_atTop ({j}, n))] with a ha
    have hj : U j ⊆ U (k a) := hk a j (ha.1 (by simp))
    by_cases hp : p.1 ∈ A
    · simp [g, hp, hj, resSub, hdA, hyg a p.1 (hm ha.2 (hn hp)) (hj p.2)]
    · simp [g, hp, hj, resSub, hj p.2]
  · filter_upwards [hl (eventually_ge_atTop ({j}, 0))] with a ha
    have hj : U j ⊆ U (k a) := hk a j (ha.1 (by simp))
    simpa [hj] using (subCompatible_of_pairwise hc j _ hj).subset ⟨_, hy a, rfl⟩
  · have hp : p.1 ∈ A := ⟨0, p.2⟩
    simpa [hCA p.1 hp, res] using hw p.1 trivial

theorem exact_of_finite {e : ∀ i, Set (∀ p : U i, V p)} (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (hfin : ∀ i, (e i).Finite) (hc : PairwiseCompatible U e) : ExactlyRealized U e := fun K => by
  let : ∀ p, TopologicalSpace (V p) := fun _ => ⊥
  have : ∀ p, DiscreteTopology (V p) := fun _ => ⟨rfl⟩
  exact exact_of_closed hd hv (J := ∅) ⟨fun _ => K, by simp⟩ (fun p => let ⟨i, hi⟩ := hv p
    .inl ⟨i, hi, _, ((hfin i).image (· ⟨p, hi⟩)).isCompact, fun _ => Set.mem_image_of_mem _⟩)
    (fun i => (hfin i).isClosed) hc K

/-! ## 3. Finite windows: countably many infinite-valued constituents -/

theorem exact_of_countable_infinite (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (hfin : ∀ i, (U i).Finite) (hinf : {p | Infinite (V p)}.Countable)
    {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e) : ExactlyRealized U e := fun i => by
  classical
  let : ∀ p, TopologicalSpace (V p) := fun _ => ⊥
  have : ∀ p, DiscreteTopology (V p) := fun _ => ⟨rfl⟩
  have : Nonempty ι := ⟨i⟩
  choose w hw using hv
  obtain ⟨c, hcr⟩ : ∃ c : ℕ → ι, w '' {p | Infinite (V p)} ⊆ Set.range c :=
    Set.countable_iff_exists_subset_range.mp (hinf.image w)
  refine exact_of_closed hd (fun p => ⟨w p, hw p⟩) (J := w '' {p | Infinite (V p)})
    ⟨c, fun j hj => let ⟨n, hn⟩ := hcr hj; ⟨n, hn ▸ subset_rfl⟩⟩ (fun p => ?_) (fun j => ?_) hc i
  · by_cases h : Infinite (V p)
    · exact .inr ⟨_, ⟨p, h, rfl⟩, hw p⟩
    · have := not_infinite_iff_finite.1 h
      exact .inl ⟨w p, hw p, Set.univ, isCompact_univ, fun _ _ => trivial⟩
  · have := (hfin j).to_subtype
    exact isClosed_discrete _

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

end Cascade.Form.Glue.Windows.ExactRealization
