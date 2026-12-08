import Research.B004.OverlapResolution

/-!
# B004 — partition issues decomposed; observation cells as inquisitive implication; Gilmore

Research Lean (not adopted), commission B004, participant formalizer-3, against Cascade 1.0.1.

* **T1 (BRG-0026).** For an issue `I` (`IsIssue I`), with pair relation `PairRel I x y :⟺ {x,y} ∈ I`:
  `I` is a partition issue iff it is `PairwiseWitnessed` and `PairRel I` is transitive.
  **No finiteness.**  Both conjuncts are needed (`mentionSome Pms`, `mentionSome Tri`).
  Relation to the adopted `partition_iff_overlapClosed` (which needs `Finite W`):
  `OverlapUnionClosed` gives transitivity of `PairRel` without finiteness but not pairwise
  witnessing (finite subsets of `ℕ`); so without finiteness the adopted equivalence fails, and
  `PairwiseWitnessed ∧ OverlapUnionClosed` is the finiteness-free form.
* **T2 (BRG-0025).** `inqImp P Q` is the support clause of inquisitive implication.  The cell
  condition `∀ c, Γ ∩ o ⁻¹' {c} ∈ I` is `Γ ∈ inqImp (partIssue o) I` for downward-closed `I`, and
  `Cascade.Observation.Resolves Γ o q` is `Γ ∈ inqImp (partIssue o) (partIssue q)`.
* **T3 (BRG-0024).** Gilmore's criterion for `mentionSome R`, with `Finite M`, `Nonempty A`
  (no `Finite A`).  `Finite M` is needed for `←` (counterexample `ltRel` on `ℕ`).

New notions introduced here: `PairRel`, `PairTransitive` (Mathlib's `Transitive` body; the name is
not available in the pinned Mathlib), `inqImp`, `Gilmore`, and the examples `finIssue`, `ltRel`.
-/

namespace B004.PartitionDecomposition

open Inquiry.Resolution Organization.Incidence B004.OverlapResolution

/-! ## T1. Partition = pairwise witnessed + transitive pair relation -/

section T1

variable {W : Type}

/-- The pair relation of an issue: `x` and `y` resolve together. -/
def PairRel (I : Issue W) (x y : W) : Prop := ({x, y} : Set W) ∈ I

/-- Transitivity of the pair relation.  (Mathlib's `Transitive` is not available in the pinned
Mathlib; this is its body, `∀ ⦃x y z⦄, r x y → r y z → r x z`, for `r = PairRel I`.) -/
def PairTransitive (I : Issue W) : Prop :=
  ∀ ⦃x y z : W⦄, PairRel I x y → PairRel I y z → PairRel I x z

theorem pairRel_refl {I : Issue W} (hI : IsIssue I) (x : W) : PairRel I x x := by
  unfold PairRel; rw [Set.pair_eq_singleton]; exact hI.cover x

theorem pairRel_symm (I : Issue W) {x y : W} (h : PairRel I x y) : PairRel I y x := by
  unfold PairRel; rw [Set.pair_comm]; exact h

/-- Two members of a resolving state are pair-related. -/
theorem pairRel_of_mem {I : Issue W} (hI : IsIssue I) {s : Set W} (hs : s ∈ I) {x y : W}
    (hx : x ∈ s) (hy : y ∈ s) : PairRel I x y :=
  hI.down s _ (Set.insert_subset hx (Set.singleton_subset_iff.2 hy)) hs

/-- The pair relation of a partition issue is sameness of answer. -/
theorem pairRel_partIssue {A : Type} (f : W → A) (x y : W) :
    PairRel (partIssue f) x y ↔ f x = f y := by
  show ({x, y} : Set W) ∈ mentionSome (fun m a => f m = a) ↔ _
  rw [pair_mem_mentionSome_iff]
  exact ⟨fun ⟨_, hx, hy⟩ => hx.trans hy.symm, fun h => ⟨f x, rfl, h.symm⟩⟩

/-- **T1 (BRG-0026), no finiteness.**  An issue is a partition issue iff it is pairwise witnessed
and its pair relation is transitive. -/
theorem partition_iff_pairwise_transitive (I : Issue W) (hI : IsIssue I) :
    (∃ f : W → Set W, I = partIssue f) ↔ PairwiseWitnessed I ∧ PairTransitive I := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨partIssue_pairwiseWitnessed f, fun x y z hxy hyz => ?_⟩
    exact (pairRel_partIssue f x z).2
      (((pairRel_partIssue f x y).1 hxy).trans ((pairRel_partIssue f y z).1 hyz))
  · rintro ⟨hpw, htr⟩
    refine ⟨fun w => {v | PairRel I w v}, ?_⟩
    have hcls : ∀ x y, PairRel I x y → {v | PairRel I x v} = {v | PairRel I y v} := by
      intro x y hxy; ext v
      exact ⟨fun h => htr (pairRel_symm I hxy) h, fun h => htr hxy h⟩
    ext s
    constructor
    · intro hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
      · exact ⟨∅, fun _ h => h.elim⟩
      · exact ⟨{v | PairRel I w0 v}, fun w hw => hcls w w0 (pairRel_of_mem hI hs hw hw0)⟩
    · rintro ⟨a, ha⟩
      refine hpw s fun x hx y hy => ?_
      have e : {v | PairRel I y v} = {v | PairRel I x v} := (ha y hy).trans (ha x hx).symm
      have hy' : y ∈ {v | PairRel I x v} := e ▸ pairRel_refl hI y
      exact hy'

/-- The same decomposition for an arbitrary answer type (any nonempty codomain): a partition issue
of some `f : W → A` is pairwise witnessed with transitive pair relation. -/
theorem pairwise_transitive_of_partIssue {A : Type} [Nonempty A] (f : W → A) :
    PairwiseWitnessed (partIssue f) ∧ PairTransitive (partIssue f) :=
  ⟨partIssue_pairwiseWitnessed f, fun x y z hxy hyz => (pairRel_partIssue f x z).2
      (((pairRel_partIssue f x y).1 hxy).trans ((pairRel_partIssue f y z).1 hyz))⟩

/-! ### Both conjuncts are needed -/

/-- `mentionSome Pms`: `{0,1}` and `{1,2}` resolve, `{0,2}` does not. -/
theorem Pms_pairRel_not_transitive : ¬ PairTransitive (mentionSome Pms) := by
  intro h
  have h01 : PairRel (mentionSome Pms) 0 1 :=
    (pair_mem_mentionSome_iff Pms 0 1).2 ⟨0, by decide⟩
  have h12 : PairRel (mentionSome Pms) 1 2 :=
    (pair_mem_mentionSome_iff Pms 1 2).2 ⟨1, by decide⟩
  obtain ⟨b, hb0, hb2⟩ := (pair_mem_mentionSome_iff Pms 0 2).1 (h h01 h12)
  revert b; decide

/-- `mentionSome Tri`: every pair resolves, so the pair relation is total, hence transitive. -/
theorem Tri_pairRel_total (x y : Fin 3) : PairRel (mentionSome Tri) x y := Tri_pairs x y

theorem Tri_pairRel_transitive : PairTransitive (mentionSome Tri) :=
  fun x _ z _ _ => Tri_pairs x z

/-- **T1, independence.**  Pairwise witnessing without transitivity (`Pms`), and transitivity
without pairwise witnessing (`Tri`); neither is a partition issue. -/
theorem conjuncts_independent :
    (IsIssue (mentionSome Pms) ∧ PairwiseWitnessed (mentionSome Pms) ∧
        ¬ PairTransitive (mentionSome Pms)) ∧
    (IsIssue (mentionSome Tri) ∧ ¬ PairwiseWitnessed (mentionSome Tri) ∧
        PairTransitive (mentionSome Tri)) :=
  ⟨⟨isIssue_Pms, Pms_pairwiseWitnessed, Pms_pairRel_not_transitive⟩,
   ⟨isIssue_Tri, Tri_not_pairwiseWitnessed, Tri_pairRel_transitive⟩⟩

theorem Pms_not_partition' : ¬ ∃ f : Fin 3 → Set (Fin 3), mentionSome Pms = partIssue f :=
  fun h => Pms_pairRel_not_transitive ((partition_iff_pairwise_transitive _ isIssue_Pms).1 h).2

theorem Tri_not_partition : ¬ ∃ f : Fin 3 → Set (Fin 3), mentionSome Tri = partIssue f :=
  fun h => Tri_not_pairwiseWitnessed ((partition_iff_pairwise_transitive _ isIssue_Tri).1 h).1

/-! ### Relation to `OverlapUnionClosed` -/

/-- Overlap-union closure gives a transitive pair relation, without finiteness. -/
theorem overlapUnionClosed_transitive {I : Issue W} (hI : IsIssue I) (hc : OverlapUnionClosed I) :
    PairTransitive I := by
  intro x y z hxy hyz
  have hu := hc _ _ hxy hyz ⟨y, by simp, by simp⟩
  exact hI.down _ _ (Set.insert_subset (by simp) (Set.singleton_subset_iff.2 (by simp))) hu

/-- **Finiteness-free form of the adopted theorem.**  For an issue, partition iff pairwise
witnessed and overlap-union closed. -/
theorem partition_iff_pairwise_overlapClosed (I : Issue W) (hI : IsIssue I) :
    (∃ f : W → Set W, I = partIssue f) ↔ PairwiseWitnessed I ∧ OverlapUnionClosed I := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := h
    exact ⟨partIssue_pairwiseWitnessed f, partIssue_overlapUnionClosed f⟩
  · rintro ⟨hpw, hc⟩
    exact (partition_iff_pairwise_transitive I hI).2 ⟨hpw, overlapUnionClosed_transitive hI hc⟩

/-- With `Finite W`, overlap-union closure gives both conjuncts (via the adopted theorem). -/
theorem overlapUnionClosed_pairwise_transitive [Finite W] {I : Issue W} (hI : IsIssue I)
    (hc : OverlapUnionClosed I) : PairwiseWitnessed I ∧ PairTransitive I :=
  (partition_iff_pairwise_transitive I hI).1 ((partition_iff_overlapClosed I hI).2 hc)

/-- Pairwise witnessing plus transitivity gives overlap-union closure, without finiteness. -/
theorem pairwise_transitive_overlapUnionClosed {I : Issue W} (hI : IsIssue I)
    (h : PairwiseWitnessed I ∧ PairTransitive I) : OverlapUnionClosed I := by
  obtain ⟨f, rfl⟩ := (partition_iff_pairwise_transitive I hI).2 h
  exact partIssue_overlapUnionClosed f

/-- The finite subsets of `ℕ`. -/
def finIssue : Issue ℕ := {s | s.Finite}

theorem isIssue_finIssue : IsIssue finIssue :=
  ⟨Set.finite_empty, fun _ _ h hs => Set.Finite.subset hs h, fun w => Set.finite_singleton w⟩

theorem finIssue_overlapUnionClosed : OverlapUnionClosed finIssue :=
  fun _ _ hs ht _ => Set.Finite.union hs ht

theorem finIssue_not_pairwiseWitnessed : ¬ PairwiseWitnessed finIssue :=
  fun h => Set.infinite_univ (h Set.univ fun x _ y _ => Set.toFinite {x, y})

/-- **Finiteness is needed in the adopted `partition_iff_overlapClosed`**, and overlap-union
closure does not give pairwise witnessing without it: the finite subsets of `ℕ` form an
overlap-union-closed issue (with transitive, indeed total, pair relation) that is neither pairwise
witnessed nor a partition issue. -/
theorem overlapUnionClosed_not_partition :
    IsIssue finIssue ∧ OverlapUnionClosed finIssue ∧ PairTransitive finIssue ∧
      ¬ PairwiseWitnessed finIssue ∧ ¬ ∃ f : ℕ → Set ℕ, finIssue = partIssue f :=
  ⟨isIssue_finIssue, finIssue_overlapUnionClosed,
   overlapUnionClosed_transitive isIssue_finIssue finIssue_overlapUnionClosed,
   finIssue_not_pairwiseWitnessed,
   fun h => finIssue_not_pairwiseWitnessed
     ((partition_iff_pairwise_transitive _ isIssue_finIssue).1 h).1⟩

end T1

/-! ## T2. Observation cells as inquisitive implication -/

section T2

variable {W : Type}

/-- Support clause of inquisitive implication: every substate resolving `P` resolves `Q`. -/
def inqImp (P Q : Issue W) : Issue W := {s | ∀ t, t ⊆ s → t ∈ P → t ∈ Q}

/-- **T2a (BRG-0025 `cells_iff_inqImp`).**  For downward-closed `I`, every `o`-cell of `Γ` resolves
`I` iff `Γ` supports `?o → I`.  No finiteness, no covering. -/
theorem cells_iff_inqImp {O : Type} {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (o : W → O) (Γ : Set W) :
    (∀ c, Γ ∩ o ⁻¹' {c} ∈ I) ↔ Γ ∈ inqImp (partIssue o) I := by
  constructor
  · rintro h t ht ⟨c, hc⟩
    exact hdown (Γ ∩ o ⁻¹' {c}) t (fun w hw => ⟨ht hw, hc w hw⟩) (h c)
  · intro h c
    exact h (Γ ∩ o ⁻¹' {c}) Set.inter_subset_left ⟨c, fun _ hw => hw.2⟩

/-- The direction `inqImp → cells` needs no hypothesis on `I`. -/
theorem cells_of_inqImp {O : Type} {I : Issue W} (o : W → O) (Γ : Set W)
    (h : Γ ∈ inqImp (partIssue o) I) (c : O) : Γ ∩ o ⁻¹' {c} ∈ I :=
  h (Γ ∩ o ⁻¹' {c}) Set.inter_subset_left ⟨c, fun _ hw => hw.2⟩

/-- Downward closure is needed for `cells → inqImp`: on one situation with `I = {univ}`, the only
cell resolves but `∅` (which resolves `?o`) does not resolve `I`. -/
theorem cells_not_imp_inqImp :
    (∀ c : Unit, (Set.univ : Set Unit) ∩ (fun _ : Unit => ()) ⁻¹' {c} ∈ ({Set.univ} : Issue Unit)) ∧
      (Set.univ : Set Unit) ∉ inqImp (partIssue (fun _ : Unit => ())) ({Set.univ} : Issue Unit) := by
  refine ⟨fun c => by simp, fun h => ?_⟩
  have := h ∅ (Set.empty_subset _) ⟨(), fun _ hw => hw.elim⟩
  have h1 : (∅ : Set Unit) = Set.univ := this
  exact Set.empty_ne_univ h1

/-- **T2b (BRG-0025 `resolves_iff_inqImp`).**  An observation resolves `q` on `Γ` iff `Γ` supports
`?o → ?q` (the dependence atom `=(o; q)` on the team `Γ`). -/
theorem resolves_iff_inqImp {A O : Type} [Nonempty A] (q : W → A) (o : W → O) (Γ : Set W) :
    Cascade.Observation.Resolves Γ o q ↔ Γ ∈ inqImp (partIssue o) (partIssue q) :=
  (resolves_iff_cells_partIssue q o Γ).trans
    (cells_iff_inqImp (mentionSome_down (fun m a => q m = a)) o Γ)

end T2

/-! ## T3. Gilmore's criterion for mention-some issues -/

section T3

variable {M A : Type}

/-- The Gilmore condition on the fibres of `R`. -/
def Gilmore (R : M → A → Prop) : Prop :=
  ∀ a b c, (fib R a ∩ fib R b) ∪ (fib R b ∩ fib R c) ∪ (fib R a ∩ fib R c) ∈ mentionSome R

/-- **T3, `→` (no finiteness).** -/
theorem gilmore_of_pairwiseWitnessed (R : M → A → Prop)
    (h : PairwiseWitnessed (mentionSome R)) : Gilmore R := by
  intro a b c
  refine h _ fun x hx y hy => (pair_mem_mentionSome_iff R x y).2 ?_
  rcases hx with (⟨hxa, hxb⟩ | ⟨hxb, hxc⟩) | ⟨hxa, hxc⟩ <;>
  rcases hy with (⟨hya, hyb⟩ | ⟨hyb, hyc⟩) | ⟨hya, hyc⟩ <;>
  first
    | exact ⟨a, by assumption, by assumption⟩
    | exact ⟨b, by assumption, by assumption⟩
    | exact ⟨c, by assumption, by assumption⟩

/-- **T3, `←`.**  Over finitely many situations, with some response, the Gilmore condition makes
`mentionSome R` pairwise witnessed (induction on the size of the state). -/
theorem pairwiseWitnessed_of_gilmore [Finite M] [Nonempty A] (R : M → A → Prop)
    (hg : Gilmore R) : PairwiseWitnessed (mentionSome R) := by
  suffices key : ∀ n, ∀ Γ : Set M, Γ.ncard = n →
      (∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set M) ∈ mentionSome R) → Γ ∈ mentionSome R from
    fun Γ => key _ Γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Γ hn hp
  by_cases h3 : 2 < Γ.ncard
  · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).1 h3
    have sub : ∀ u ∈ Γ, Γ \ {u} ∈ mentionSome R := fun u hu =>
      ih _ (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem hu) _ rfl
        (fun x hx y hy => hp x hx.1 y hy.1)
    obtain ⟨a, ha⟩ := sub x hx
    obtain ⟨b, hb⟩ := sub y hy
    obtain ⟨c, hc⟩ := sub z hz
    obtain ⟨d, hd⟩ := hg a b c
    refine ⟨d, fun w hw => hd w ?_⟩
    by_cases wx : w = x
    · subst wx
      exact Or.inl (Or.inr ⟨hb w ⟨hw, hxy⟩, hc w ⟨hw, hxz⟩⟩)
    · by_cases wy : w = y
      · subst wy
        exact Or.inr ⟨ha w ⟨hw, wx⟩, hc w ⟨hw, hyz⟩⟩
      · exact Or.inl (Or.inl ⟨ha w ⟨hw, wx⟩, hb w ⟨hw, wy⟩⟩)
  · rcases Γ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨a, fun _ h => h.elim⟩
    · by_cases hsub : Γ ⊆ {x}
      · exact mentionSome_down R _ _ (hsub.trans (by simp)) (hp x hx x hx)
      · obtain ⟨y, hy, hyx⟩ := Set.not_subset.1 hsub
        have hyx' : y ≠ x := hyx
        have hcov : Γ ⊆ {x, y} := by
          intro z hz
          by_contra hz'
          have hzx : z ≠ x := fun e => hz' (Or.inl e)
          have hzy : z ≠ y := fun e => hz' (Or.inr e)
          exact h3 ((Set.two_lt_ncard_iff (Set.toFinite _)).2
            ⟨x, y, z, hx, hy, hz, hyx'.symm, hzx.symm, hzy.symm⟩)
        exact mentionSome_down R _ _ hcov (hp x hx y hy)

/-- **T3 (BRG-0024 `pairwiseWitnessed_mentionSome_iff_gilmore`)**, without `Finite A`. -/
theorem pairwiseWitnessed_mentionSome_iff_gilmore [Finite M] [Nonempty A] (R : M → A → Prop) :
    PairwiseWitnessed (mentionSome R) ↔ Gilmore R :=
  ⟨gilmore_of_pairwiseWitnessed R, pairwiseWitnessed_of_gilmore R⟩

/-- Sanity: `Pms` passes Gilmore; `Tri` fails it. -/
theorem Pms_gilmore : Gilmore Pms := gilmore_of_pairwiseWitnessed Pms Pms_pairwiseWitnessed

theorem Tri_not_gilmore : ¬ Gilmore Tri :=
  fun h => Tri_not_pairwiseWitnessed (pairwiseWitnessed_of_gilmore Tri h)

/-- `m` accepts every response larger than `m`. -/
def ltRel (m a : ℕ) : Prop := m < a

/-- **`Finite M` is needed in T3 `←`.**  On `ℕ`, `ltRel` satisfies Gilmore (indeed every finite
state resolves) but `mentionSome ltRel` is not pairwise witnessed. -/
theorem ltRel_gilmore_not_pairwiseWitnessed :
    Gilmore ltRel ∧ ¬ PairwiseWitnessed (mentionSome ltRel) := by
  refine ⟨fun a b c => ⟨a + b + c, fun w hw => ?_⟩, fun h => ?_⟩
  · simp only [fib, ltRel, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hw
    show w < a + b + c
    omega
  · obtain ⟨b, hb⟩ := h Set.univ fun x _ y _ =>
      (pair_mem_mentionSome_iff ltRel x y).2 ⟨x + y + 1, by simp only [ltRel]; omega⟩
    exact absurd (hb b trivial) (lt_irrefl b)

end T3

end B004.PartitionDecomposition
