import CascadeMemory.Form.Glue.Windows.FiniteLocalSets

/-!
# Countable cofinality for coordinate windows

On a nonempty directed cover, free realization in the full product holds for all value types iff countably many
windows are cofinal (`universal_free_iff`).  One family decides this: the labels, pairs of a natural number and a
window index, are nonempty and compatible on every cover (`labels_nonempty`, `labels_compatible`), and they have a
whole iff the windows are countably cofinal (`cofinal_iff_one_test`).  A reading extends over any family of windows
that countably many windows cover (`extend_over`), and over all windows when these are countably cofinal (`extend`).
Then every pairwise compatible family, locally attainable or not, is realized in the full product by its canonical
candidate (`realized_canon_of_cofinal`), and gluing is the join dependency (`glue_iff_jd_of_cofinal`).  The finite
windows of a countable type are countably cofinal (`cofinal_finite_windows`).

**Inverse systems.**  Take a directed index and maps that are all onto.  If the index has a countable cofinal set,
every element of every stage lies on a section (`exists_section_of_cofinal`).  Sections exist for all such systems of
nonempty stages iff the index has a countable cofinal set (`sections_nonempty_iff_cofinal`): the windows are the sets
of indices below a given one, and the labels are the system without a section when there is no such set.
`Cascade.Form.Glue.Windows.Cofinality.sections_nonempty_iff_cofinal` is the main theorem of L. Henkin, *A problem on
inverse mapping systems* (Proc. Amer. Math. Soc. 1, 1950, pp. 224-225), not read, as reported by E. Rijcken, *Local
Moufang sets* (SRC-0343, arXiv 1706.04858v1, p. 15, Theorem 1.1.26).  It is also the equivalence of (1) and (2) in
Theorem 1 of R. M. Dimitric, *A note on surjective inverse systems* (SRC-0335, arXiv 0708.2570v1, p. 351).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.Cofinality

open Cascade.Answer JoinDependency Agreement.Rejoining.Factorization
open FiniteLocalSets (exists_agree)

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

/-- Some countable subfamily is cofinal for inclusion.  The enumeration need not be increasing and may repeat. -/
def CountablyCofinal (U : ι → Set P) : Prop :=
  ∃ c : ℕ → ι, ∀ i, ∃ n, U i ⊆ U (c n)

/-- Each window of `J` lies, as a whole, in one of countably many windows.  For the family of all windows this is
`CountablyCofinal`. -/
def CountablyCovered (U : ι → Set P) (J : Set ι) : Prop :=
  ∃ c : ℕ → ι, ∀ j ∈ J, ∃ n, U j ⊆ U (c n)

/-- Each point of `A` carries a number and the name of a window containing it.  The numbers used are bounded, and equal
numbers name the same window. -/
def labels (U : ι → Set P) (A : Set P) : Set (A → ℕ × ι) :=
  {x | (∃ n : ℕ, ∀ p, (x p).1 < n) ∧ (∀ p, p.1 ∈ U (x p).2) ∧
    ∀ p q, (x p).1 = (x q).1 → (x p).2 = (x q).2}

theorem labels_nonempty (U : ι → Set P) (i : ι) : (labels U (U i)).Nonempty :=
  ⟨fun _ => (0, i), ⟨1, fun _ => Nat.zero_lt_one⟩, fun p => p.2, fun _ _ _ => rfl⟩

theorem labels_image (U : ι → Set P) (i : ι) {A : Set P} (h : A ⊆ U i) :
    Field (labels U (U i)) (resSub (V := fun _ => ℕ × ι) h) = labels U A := by
  classical
  ext z
  constructor
  · rintro ⟨x, ⟨⟨n, hn⟩, hm, he⟩, rfl⟩
    exact ⟨⟨n, fun p => hn ⟨p.1, h p.2⟩⟩, fun p => hm ⟨p.1, h p.2⟩,
      fun p q => he ⟨p.1, h p.2⟩ ⟨q.1, h q.2⟩⟩
  · rintro ⟨⟨n, hn⟩, hm, he⟩
    let y : U i → ℕ × ι := fun p => if hp : p.1 ∈ A then z ⟨p.1, hp⟩ else (n, i)
    refine ⟨y, ⟨⟨n+1, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro p
      by_cases hp : p.1 ∈ A
      · simpa only [y, dif_pos hp] using Nat.lt_succ_of_lt (hn ⟨p.1, hp⟩)
      · simp [y, hp]
    · intro p
      by_cases hp : p.1 ∈ A
      · simpa only [y, dif_pos hp] using hm ⟨p.1, hp⟩
      · simpa only [y, dif_neg hp] using p.2
    · intro p q
      by_cases hp : p.1 ∈ A
      · by_cases hq : q.1 ∈ A
        · simpa only [y, dif_pos hp, dif_pos hq] using he ⟨p.1, hp⟩ ⟨q.1, hq⟩
        · simp only [y, dif_pos hp, dif_neg hq]
          exact fun h' => False.elim ((hn ⟨p.1, hp⟩).ne h')
      · by_cases hq : q.1 ∈ A
        · simp only [y, dif_neg hp, dif_pos hq]
          exact fun h' => False.elim ((hn ⟨q.1, hq⟩).ne h'.symm)
        · simp [y, hp, hq]
    · funext p
      simp [resSub, y, p.2]

theorem labels_compatible (U : ι → Set P) :
    PairwiseCompatible (V := fun _ => ℕ × ι) U (fun i => labels U (U i)) :=
  fun i j => (labels_image U i Set.inter_subset_left).trans
    (labels_image U j Set.inter_subset_right).symm

theorem labels_attainable (U : ι → Set P) :
    LocallyAttainable (V := fun _ => ℕ × ι) Set.univ U (fun i => labels U (U i)) := by
  classical
  intro i x _
  exact ⟨fun p => if hp : p ∈ U i then x ⟨p, hp⟩ else (0, i), trivial,
    funext fun p => by simp [res, p.2]⟩

theorem cofinal_of_labels [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) {g : P → ℕ × ι}
    (hg : ∀ i, res (V := fun _ => ℕ × ι) (U i) g ∈ labels U (U i)) :
    CountablyCofinal U := by
  classical
  have share : ∀ p q, (g p).1 = (g q).1 → q ∈ U (g p).2 := by
    intro p q hpq
    obtain ⟨i, hi⟩ := hv p
    obtain ⟨j, hj⟩ := hv q
    obtain ⟨k, hk, hk'⟩ := hd i j
    have he : (g p).2 = (g q).2 := (hg k).2.2 ⟨p, hk hi⟩ ⟨q, hk' hj⟩ hpq
    rw [he]
    exact (hg k).2.1 ⟨q, hk' hj⟩
  have bound : ∀ n : ℕ, ∃ i, ∀ p, (g p).1 < n → p ∈ U i := by
    intro n
    induction n with
    | zero => exact ⟨Classical.arbitrary ι, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      by_cases h : ∃ p, (g p).1 = n
      · obtain ⟨p, hp⟩ := h
        obtain ⟨k, hk, hk'⟩ := hd i (g p).2
        refine ⟨k, fun q hq => ?_⟩
        rcases (Nat.le_of_lt_succ hq).eq_or_lt with he | hl
        · exact hk' (share p q (hp.trans he.symm))
        · exact hk (hi q hl)
      · refine ⟨i, fun q hq => hi q ?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hq) (fun he => h ⟨q, he⟩)
  choose c hc using bound
  refine ⟨c, fun i => ?_⟩
  obtain ⟨n, hn⟩ := (hg i).1
  exact ⟨n, fun p hp => hc n p (hn ⟨p, hp⟩)⟩

/-! ## Extension along an increasing sequence -/

theorem exists_chain (hd : Directed (· ⊆ ·) U) {J : Set ι} (hJ : CountablyCovered U J) (i : ι) :
    ∃ F : ℕ → ι, F 0 = i ∧ Monotone (U ∘ F) ∧ ∀ j ∈ J, ∃ n, U j ⊆ U (F n) := by
  obtain ⟨c, hc⟩ := hJ
  choose b hb hb' using hd
  let F : ℕ → ι := Nat.rec i fun n v => b v (c n)
  exact ⟨F, rfl, monotone_nat_of_le_succ fun n => hb (F n) (c n), fun j hj =>
    (hc j hj).elim fun n h => ⟨n + 1, h.trans (hb' (F n) (c n))⟩⟩

theorem extend_over (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    {J : Set ι} (hJ : CountablyCovered U J) {e : ∀ i, Set (∀ p : U i, V p)}
    (hc : PairwiseCompatible U e) (K : ι) {z : ∀ p : U K, V p} (hz : z ∈ e K) :
    ∃ g : ∀ p, V p, (∀ j ∈ J, res (U j) g ∈ e j) ∧ res (U K) g = z := by
  classical
  obtain ⟨F, rfl, hm, hF⟩ := exists_chain hd hJ K
  have ext : ∀ {n} (y : ∀ p : U (F n), V p) (g₀ : ∀ p, V p), ∃ g : ∀ p, V p, res (U (F n)) g = y := fun y g₀ =>
    ⟨fun p => if h : p ∈ U (F _) then y ⟨p, h⟩ else g₀ p, funext fun p => by simp [res]⟩
  -- every value type is inhabited, by a reading that agrees with `z`
  choose w hw using hv
  choose x hx _ using fun p => exists_agree hc (w p) (F 0) hz
  obtain ⟨g₀, h₀⟩ := ext z fun p => x p ⟨p, hw p⟩
  have step : ∀ n (g : ∀ p, V p), res (U (F n)) g ∈ e (F n) →
      ∃ g', res (U (F (n + 1))) g' ∈ e (F (n + 1)) ∧ ∀ p ∈ U (F n), g' p = g p := fun n g hg => by
    obtain ⟨y, hy, hyg⟩ := exists_agree hc (F (n + 1)) (F n) hg
    obtain ⟨g', rfl⟩ := ext y g
    exact ⟨g', hy, fun p hp => hyg p (hm n.le_succ hp) hp⟩
  choose s hs hsa using step
  let G : ∀ n, {g : ∀ p, V p // res (U (F n)) g ∈ e (F n)} :=
    Nat.rec ⟨g₀, h₀ ▸ hz⟩ fun n g => ⟨s n g.1 g.2, hs n g.1 g.2⟩
  have hG : ∀ {n m}, n ≤ m → ∀ p ∈ U (F n), (G m).1 p = (G n).1 p := fun {n m} h p hp => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hsa m _ (G m).2 p (hm h hp)).trans ih
  let g : ∀ p, V p := fun p => if h : ∃ n, p ∈ U (F n) then (G (Nat.find h)).1 p else g₀ p
  have hg : ∀ n, ∀ p ∈ U (F n), g p = (G n).1 p := fun n p hp => by
    have h : ∃ n, p ∈ U (F n) := ⟨n, hp⟩
    simpa [g, h] using (hG (Nat.find_min' h hp) p (Nat.find_spec h)).symm
  refine ⟨g, fun j hj => ?_, h₀ ▸ funext fun p => hg 0 p p.2⟩
  obtain ⟨n, hn⟩ := hF j hj
  obtain ⟨y, hy, he⟩ := exists_agree hc j (F n) (G n).2
  exact (funext fun p => (hg n p (hn p.2)).trans (he p p.2 (hn p.2)).symm : res (U j) g = y) ▸ hy

theorem extend (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (h : CountablyCofinal U) {e : ∀ i, Set (∀ p : U i, V p)}
    (hc : PairwiseCompatible U e) (K : ι) {z : ∀ p : U K, V p} (hz : z ∈ e K) :
    ∃ g : ∀ p, V p, (∀ i, res (U i) g ∈ e i) ∧ res (U K) g = z := by
  simpa using extend_over hd hv (J := Set.univ) (h.imp fun _ h i _ => h i) hc K hz

theorem realized_canon_of_cofinal (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (h : CountablyCofinal U) {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e) :
    Realized Set.univ U e (canon Set.univ U e) := by
  refine ⟨Set.subset_univ _, fun i => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact hg.2 i
  · intro z hz
    obtain ⟨g, hg, hgz⟩ := extend hd hv h hc i hz
    exact ⟨g, ⟨trivial, hg⟩, hgz⟩

theorem free_of_cofinal (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (h : CountablyCofinal U) (S : Set (∀ p, V p)) : FreeRealization S U :=
  fun _ _ hc => ⟨_, realized_canon_of_cofinal hd hv h hc⟩

theorem glue_iff_jd_of_cofinal [Nonempty ι] (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (h : CountablyCofinal U) (S : Set (∀ p, V p)) : Glue S U ↔ JD S U := by
  rw [glue_iff_jd_and_free hv]
  exact and_iff_left (free_of_cofinal hd hv h S)

theorem cofinal_finite_windows {Q : Type} [Countable Q] : CountablyCofinal (W (Q := Q)) :=
  let ⟨c, hc⟩ := exists_surjective_nat (Finset Q)
  ⟨c, fun F => let ⟨n, hn⟩ := hc F; ⟨n, (congrArg W hn).ge⟩⟩

theorem cofinal_iff_one_test [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) :
    CountablyCofinal U ↔
      ∃ g : P → ℕ × ι, ∀ i, res (V := fun _ => ℕ × ι) (U i) g ∈ labels U (U i) := by
  constructor
  · intro h
    let i := Classical.arbitrary ι
    obtain ⟨z, hz⟩ := labels_nonempty U i
    obtain ⟨g, hg, _⟩ := extend hd hv h (labels_compatible U) i hz
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact cofinal_of_labels hd hv hg

theorem universal_free_iff [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) :
    (∀ V : P → Type, FreeRealization (V := V) Set.univ U) ↔ CountablyCofinal U := by
  constructor
  · intro h
    obtain ⟨G, _, hG⟩ := h (fun _ => ℕ × ι) _ (labels_attainable U) (labels_compatible U)
    -- in beta-reduced form, so that `rw` finds it
    have hG : ∀ j, Field G (res (V := fun _ => ℕ × ι) (U j)) = labels U (U j) := hG
    let i := Classical.arbitrary ι
    obtain ⟨x, hx⟩ := labels_nonempty U i
    rw [← hG i] at hx
    obtain ⟨g, hg, _⟩ := hx
    apply (cofinal_iff_one_test hd hv).mpr
    refine ⟨g, fun j => ?_⟩
    rw [← hG j]
    exact ⟨g, hg, rfl⟩
  · exact fun h _ => free_of_cofinal hd hv h _

/-! ## Inverse systems -/

section Systems

open CategoryTheory Opposite

variable {I : Type} [Preorder I] [IsDirectedOrder I]

theorem exists_section_of_cofinal {s : Set I} (hs : s.Countable) (hc : IsCofinal s) (F : Iᵒᵖ ⥤ Type)
    (hF : ∀ ⦃i j⦄ (f : i ⟶ j), Function.Surjective (F.map f)) {i : Iᵒᵖ} (x : F.obj i) :
    ∃ g ∈ F.sections, g i = x := by
  -- the window of a stage is everything below it, and its readings are the images of the members of the stage
  let read (i : I) (x : F.obj (op i)) : ∀ j : Set.Iic i, F.obj (op j.1) := fun j => F.map (homOfLE j.2).op x
  have hread {i j k : I} (hij : i ≤ j) (hk : k ≤ i) (x : F.obj (op j)) :
      read i (F.map (homOfLE hij).op x) ⟨k, hk⟩ = read j x ⟨k, hk.trans hij⟩ :=
    (ConcreteCategory.congr_hom (F.map_comp (homOfLE hij).op (homOfLE hk).op) x).symm
  have hcof : CountablyCofinal (Set.Iic : I → Set I) := by
    obtain ⟨c, rfl⟩ := hs.exists_eq_range (let ⟨a, ha, _⟩ := hc i.unop; ⟨a, ha⟩)
    refine ⟨c, fun j => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := hc j
    exact ⟨n, Set.Iic_subset_Iic.2 h⟩
  have lift (i j : I) (x : F.obj (op i)) :
      ∃ y, ∀ p (hi : p ∈ Set.Iic i) (hj : p ∈ Set.Iic j), read j y ⟨p, hj⟩ = read i x ⟨p, hi⟩ := by
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    obtain ⟨z, rfl⟩ := hF (homOfLE hi).op x
    exact ⟨F.map (homOfLE hj).op z, fun p hp hp' => (hread hj hp' z).trans (hread hi hp z).symm⟩
  have hcomp : PairwiseCompatible (V := fun j => F.obj (op j)) Set.Iic fun i => Set.range (read i) := by
    refine fun i j => Set.Subset.antisymm ?_ ?_ <;> rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    · obtain ⟨y, hy⟩ := lift i j x
      exact ⟨_, ⟨y, rfl⟩, funext fun p => hy p p.2.1 p.2.2⟩
    · obtain ⟨y, hy⟩ := lift j i x
      exact ⟨_, ⟨y, rfl⟩, funext fun p => hy p p.2.2 p.2.1⟩
  obtain ⟨g, hg, hgx⟩ := extend monotone_Iic.directed_le (fun p => ⟨p, le_rfl⟩) hcof hcomp i.unop
    (z := read i.unop x) ⟨x, rfl⟩
  refine ⟨fun j => g j.unop, fun {j k} f => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hg j.unop
    have h {l} (hl : l ≤ j.unop) : g l = F.map (homOfLE hl).op y := (congrFun hy ⟨l, hl⟩).symm
    show F.map f (g j.unop) = g k.unop
    rw [h le_rfl, h f.unop.le]
    exact (ConcreteCategory.congr_hom (F.map_comp (homOfLE le_rfl).op f) y).symm
  · exact (congrFun hgx ⟨i.unop, le_rfl⟩).trans (ConcreteCategory.congr_hom (F.map_id i) x)

theorem sections_nonempty_iff_cofinal :
    (∀ F : Iᵒᵖ ⥤ Type, (∀ i, Nonempty (F.obj i)) → (∀ ⦃i j⦄ (f : i ⟶ j), Function.Surjective (F.map f)) →
      F.sections.Nonempty) ↔ ∃ s : Set I, s.Countable ∧ IsCofinal s := by
  rcases isEmpty_or_nonempty I with _ | ⟨⟨i₀⟩⟩
  · exact iff_of_true (fun F _ _ => ⟨fun i => isEmptyElim i.unop, fun {i} => isEmptyElim i.unop⟩)
      ⟨∅, Set.countable_empty, fun i => isEmptyElim i⟩
  have : Nonempty I := ⟨i₀⟩
  refine ⟨fun h => ?_, fun ⟨s, hs, hc⟩ F hne hF => ?_⟩
  · -- the labels of the windows below the stages
    let U : I → Set I := Set.Iic
    have image {i j : I} (h : j ≤ i) := labels_image U i (Set.Iic_subset_Iic.2 h)
    let F : Iᵒᵖ ⥤ Type :=
      { obj := fun i => labels U (U i.unop)
        map := fun f => ↾fun x => ⟨_, (image f.unop.le).subset ⟨x.1, x.2, rfl⟩⟩ }
    obtain ⟨g, hg⟩ := h F (fun i => (labels_nonempty U i.unop).to_subtype) fun i j f y => by
      obtain ⟨x, hx, e⟩ := (image f.unop.le).superset y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    obtain ⟨c, hc⟩ := cofinal_of_labels (U := U) monotone_Iic.directed_le (fun p => ⟨p, le_rfl⟩)
      (g := fun p => (g (op p)).1 ⟨p, le_rfl⟩) fun i => by
        convert (g (op i)).2 using 1
        exact funext fun p => (congrFun (congrArg Subtype.val (hg (homOfLE p.2).op)) ⟨p.1, le_rfl⟩).symm
    exact ⟨Set.range c, Set.countable_range c, fun i => let ⟨n, hn⟩ := hc i; ⟨_, ⟨n, rfl⟩, hn le_rfl⟩⟩
  · obtain ⟨x⟩ := hne (op i₀)
    obtain ⟨g, hg, -⟩ := exists_section_of_cofinal hs hc F hF x
    exact ⟨g, hg⟩

end Systems

end Cascade.Form.Glue.Windows.Cofinality
