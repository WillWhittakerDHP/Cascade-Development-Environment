import CascadeMemory.Inquiry.Issues.FiniteResponseSets

/-!
# Partition issues decomposed, observation cells as inquisitive implication, and Gilmore's criterion

* **Decomposition.** An issue `I` (`IsIssue I`), with pair relation `PairRel I x y :⟺ {x,y} ∈ I`, is a partition issue
  iff it is `PairwiseWitnessed` and `PairRel I` is transitive (`partition_iff_pairwise_transitive`), with no finiteness;
  downward closure and covering suffice in place of `IsIssue`
  (`Limits.PartitionDecomposition.partition_iff_pairwise_transitive_of_down_cover`).  Neither conjunct implies the other
  (`conjuncts_independent`, with `mentionSome Pms` and `mentionSome Tri`).
* **Overlap unions.** `OverlapUnionClosed` gives transitivity of `PairRel` without finiteness but not pairwise
  witnessing (`overlapUnionClosed_not_partition`, the finite subsets of `ℕ`), so
  `Inquiry.Resolution.partition_iff_overlapClosed` needs `Finite W`.  Without finiteness, partition issues are those
  with `PairwiseWitnessed ∧ OverlapUnionClosed` (`partition_iff_pairwise_overlapClosed`).
* **Greatest resolving states.** A set of states is a partition issue iff it contains `∅`, is downward closed, and every
  situation lies in a greatest state among those that resolve and contain it (`partition_iff_exists_isGreatest`),
  with no finiteness and no covering assumed.  A maximal state does not suffice in place of the greatest: over finitely
  many situations a covering issue always has one, and `Inquiry.Resolution.mentionSome_not_partition` is such an issue.
* **Cells.** The cell condition `∀ c, Γ ∩ o ⁻¹' {c} ∈ I` is `Γ ∈ inqImp (partIssue o) I` for downward-closed `I`
  (`cells_iff_inqImp`); downward closure is needed from left to right (`cells_not_imp_inqImp`).
  `Cascade.Observation.Resolves Γ o q` is `Γ ∈ inqImp (partIssue o) (partIssue q)`, the dependence atom `=(o; q)` on the
  team `Γ`, for `Nonempty A` (`resolves_iff_inqImp`), which is needed when there are no situations but some outcome
  (`Limits.PartitionDecomposition.resolves_iff_inqImp_needs_hyp`).
* **Conditional questions.** "If `p`, then `q`?" is `inqImp {s | s ⊆ p} (partIssue q)`.  It is an issue
  whenever `partIssue q` is one (`isIssue_inqImp`), which is so iff there is some answer (`isIssue_mentionSome_iff`);
  with no answers, and so no situations, no state belongs to it.  It is a partition issue iff `p` holds everywhere or
  already settles `q` (`conditional_partition_iff`).
* **Gilmore.** Gilmore's criterion for `mentionSome R`, with `Nonempty A` and at most finitely many situations that
  accept infinitely many responses (`pairwiseWitnessed_mentionSome_iff_gilmore`); so for finitely many situations, and
  for any number if each accepts finitely many responses.  This finiteness is needed from right to left
  (`ltRel_gilmore_not_pairwiseWitnessed`); over any `M` the condition gives the finite states
  (`finPairwiseWitnessed_of_gilmore`).

`Cascade.Inquiry.Issues.PartitionDecomposition.pairwiseWitnessed_mentionSome_iff_gilmore` contains Gilmore's criterion
for conformal hypergraphs with every vertex in finitely many edges, in Berge, *Hypergraphs* (SRC-0103, p. 31), as
reported by Chalopin, Chepoi, Genevois, Hirai and Osajda, *Helly groups* (SRC-0341, arXiv 2002.06895v3, Proposition 2.7,
p. 14). The situations are the vertices and the fibres of the responses the edges; if every vertex is in an edge,
conformality is `PairwiseWitnessed (mentionSome R)`.  Read on the responses, with the sets `wholesOf R m` as edges, the
same condition is the Helly property of the dual hypergraph, so that a hypergraph is conformal iff its dual has the
Helly property (Berge, p. 30, as reported there, Proposition 2.6, p. 14).
-/

namespace Cascade.Inquiry.Issues.PartitionDecomposition

open _root_.Inquiry.Resolution _root_.Organization.Incidence MentionSome

/-! ## Partition = pairwise witnessed + transitive pair relation -/

section

variable {W : Type}

/-- The pair relation of an issue: `x` and `y` resolve together. -/
def PairRel (I : Issue W) (x y : W) : Prop := ({x, y} : Set W) ∈ I

def PairTransitive (I : Issue W) : Prop :=
  ∀ ⦃x y z : W⦄, PairRel I x y → PairRel I y z → PairRel I x z

theorem pairRel_refl {I : Issue W} (hI : IsIssue I) (x : W) : PairRel I x x := by
  unfold PairRel; rw [Set.pair_eq_singleton]; exact hI.cover x

theorem pairRel_symm (I : Issue W) {x y : W} (h : PairRel I x y) : PairRel I y x := by
  unfold PairRel; rw [Set.pair_comm]; exact h

theorem pairRel_of_mem {I : Issue W} (hI : IsIssue I) {s : Set W} (hs : s ∈ I) {x y : W}
    (hx : x ∈ s) (hy : y ∈ s) : PairRel I x y :=
  hI.down s _ (Set.insert_subset hx (Set.singleton_subset_iff.2 hy)) hs

theorem pairRel_partIssue {A : Type} (f : W → A) (x y : W) :
    PairRel (partIssue f) x y ↔ f x = f y := by
  show ({x, y} : Set W) ∈ mentionSome (fun m a => f m = a) ↔ _
  rw [pair_mem_mentionSome_iff]
  exact ⟨fun ⟨_, hx, hy⟩ => hx.trans hy.symm, fun h => ⟨f x, rfl, h.symm⟩⟩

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

theorem pairwise_transitive_of_partIssue {A : Type} [Nonempty A] (f : W → A) :
    PairwiseWitnessed (partIssue f) ∧ PairTransitive (partIssue f) :=
  ⟨partIssue_pairwiseWitnessed f, fun x y z hxy hyz => (pairRel_partIssue f x z).2
      (((pairRel_partIssue f x y).1 hxy).trans ((pairRel_partIssue f y z).1 hyz))⟩

/-! ### Partition = a greatest resolving state at every situation -/

theorem partition_iff_exists_isGreatest (I : Issue W) :
    (∃ f : W → Set W, I = partIssue f) ↔ ∅ ∈ I ∧ (∀ s t, t ⊆ s → s ∈ I → t ∈ I) ∧
      ∀ w, ∃ s, IsGreatest {s | s ∈ I ∧ w ∈ s} s := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨⟨∅, fun _ h => h.elim⟩, fun s t hts ⟨a, ha⟩ => ⟨a, fun w hw => ha w (hts hw)⟩, fun w =>
      ⟨{v | f v = f w}, ⟨⟨f w, fun _ h => h⟩, rfl⟩, ?_⟩⟩
    rintro t ⟨⟨a, ha⟩, hw⟩ v hv
    exact (ha v hv).trans (ha w hw).symm
  · rintro ⟨he, hdown, h⟩
    choose A hA using h
    have sub {s : Set W} {v w : W} (hs : s ∈ I) (hv : v ∈ s) (hw : w ∈ s) : A v ⊆ A w :=
      (hA w).2 ⟨(hA v).1.1, (hA v).2 ⟨hs, hv⟩ hw⟩
    refine ⟨A, Set.ext fun s => ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨fun _ => ⟨∅, fun _ h => h.elim⟩, fun _ => he⟩
    · refine ⟨fun hs => ⟨A w, fun v hv => (sub hs hv hw).antisymm (sub hs hw hv)⟩, fun ⟨a, ha⟩ => ?_⟩
      exact hdown (A w) s (fun v hv => ha w hw ▸ ha v hv ▸ (hA v).1.2) (hA w).1.1

/-! ### Both conjuncts are needed -/

theorem Pms_pairRel_not_transitive : ¬ PairTransitive (mentionSome Pms) := by
  intro h
  have h01 : PairRel (mentionSome Pms) 0 1 :=
    (pair_mem_mentionSome_iff Pms 0 1).2 ⟨0, by decide⟩
  have h12 : PairRel (mentionSome Pms) 1 2 :=
    (pair_mem_mentionSome_iff Pms 1 2).2 ⟨1, by decide⟩
  obtain ⟨b, hb0, hb2⟩ := (pair_mem_mentionSome_iff Pms 0 2).1 (h h01 h12)
  revert b; decide

theorem Tri_pairRel_transitive : PairTransitive (mentionSome Tri) :=
  fun x _ z _ _ => Tri_pairs x z

theorem conjuncts_independent :
    (IsIssue (mentionSome Pms) ∧ PairwiseWitnessed (mentionSome Pms) ∧
        ¬ PairTransitive (mentionSome Pms)) ∧
    (IsIssue (mentionSome Tri) ∧ ¬ PairwiseWitnessed (mentionSome Tri) ∧
        PairTransitive (mentionSome Tri)) :=
  ⟨⟨isIssue_Pms, Pms_pairwiseWitnessed, Pms_pairRel_not_transitive⟩,
   ⟨isIssue_Tri, Tri_not_pairwiseWitnessed, Tri_pairRel_transitive⟩⟩

/-! ### Relation to `OverlapUnionClosed` -/

theorem overlapUnionClosed_transitive {I : Issue W} (hI : IsIssue I) (hc : OverlapUnionClosed I) :
    PairTransitive I := by
  intro x y z hxy hyz
  have hu := hc _ _ hxy hyz ⟨y, by simp, by simp⟩
  exact hI.down _ _ (Set.insert_subset (by simp) (Set.singleton_subset_iff.2 (by simp))) hu

theorem partition_iff_pairwise_overlapClosed (I : Issue W) (hI : IsIssue I) :
    (∃ f : W → Set W, I = partIssue f) ↔ PairwiseWitnessed I ∧ OverlapUnionClosed I := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := h
    exact ⟨partIssue_pairwiseWitnessed f, partIssue_overlapUnionClosed f⟩
  · rintro ⟨hpw, hc⟩
    exact (partition_iff_pairwise_transitive I hI).2 ⟨hpw, overlapUnionClosed_transitive hI hc⟩

theorem finIssue_overlapUnionClosed : OverlapUnionClosed finIssue :=
  fun _ _ hs ht _ => Set.Finite.union hs ht

theorem finIssue_not_pairwiseWitnessed : ¬ PairwiseWitnessed finIssue :=
  fun h => Set.infinite_univ (h Set.univ fun x _ y _ => Set.toFinite {x, y})

theorem overlapUnionClosed_not_partition :
    IsIssue finIssue ∧ OverlapUnionClosed finIssue ∧ PairTransitive finIssue ∧
      ¬ PairwiseWitnessed finIssue ∧ ¬ ∃ f : ℕ → Set ℕ, finIssue = partIssue f :=
  ⟨isIssue_finIssue, finIssue_overlapUnionClosed,
   overlapUnionClosed_transitive isIssue_finIssue finIssue_overlapUnionClosed,
   finIssue_not_pairwiseWitnessed,
   fun h => finIssue_not_pairwiseWitnessed
     ((partition_iff_pairwise_transitive _ isIssue_finIssue).1 h).1⟩

end

/-! ## Observation cells as inquisitive implication -/

section

variable {W : Type}

/-- Support clause of inquisitive implication: every substate resolving `P` resolves `Q`. -/
def inqImp (P Q : Issue W) : Issue W := {s | ∀ t, t ⊆ s → t ∈ P → t ∈ Q}

theorem cells_iff_inqImp {O : Type} {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (o : W → O) (Γ : Set W) :
    (∀ c, Γ ∩ o ⁻¹' {c} ∈ I) ↔ Γ ∈ inqImp (partIssue o) I := by
  constructor
  · rintro h t ht ⟨c, hc⟩
    exact hdown (Γ ∩ o ⁻¹' {c}) t (fun w hw => ⟨ht hw, hc w hw⟩) (h c)
  · intro h c
    exact h (Γ ∩ o ⁻¹' {c}) Set.inter_subset_left ⟨c, fun _ hw => hw.2⟩

theorem cells_of_inqImp {O : Type} {I : Issue W} (o : W → O) (Γ : Set W)
    (h : Γ ∈ inqImp (partIssue o) I) (c : O) : Γ ∩ o ⁻¹' {c} ∈ I :=
  h (Γ ∩ o ⁻¹' {c}) Set.inter_subset_left ⟨c, fun _ hw => hw.2⟩

theorem cells_not_imp_inqImp :
    (∀ c : Unit, (Set.univ : Set Unit) ∩ (fun _ : Unit => ()) ⁻¹' {c} ∈ ({Set.univ} : Issue Unit)) ∧
      (Set.univ : Set Unit) ∉ inqImp (partIssue (fun _ : Unit => ())) ({Set.univ} : Issue Unit) := by
  refine ⟨fun c => by simp, fun h => ?_⟩
  have := h ∅ (Set.empty_subset _) ⟨(), fun _ hw => hw.elim⟩
  have h1 : (∅ : Set Unit) = Set.univ := this
  exact Set.empty_ne_univ h1

theorem resolves_iff_inqImp {A O : Type} [Nonempty A] (q : W → A) (o : W → O) (Γ : Set W) :
    Cascade.Observation.Resolves Γ o q ↔ Γ ∈ inqImp (partIssue o) (partIssue q) :=
  (resolves_iff_cells_partIssue q o Γ).trans
    (cells_iff_inqImp (mentionSome_down (fun m a => q m = a)) o Γ)

theorem isIssue_inqImp (P : Issue W) {Q : Issue W} (hQ : IsIssue Q) : IsIssue (inqImp P Q) where
  empty_mem t ht _ := hQ.down ∅ t ht hQ.empty_mem
  down _ _ hts hs u hu := hs u (hu.trans hts)
  cover w t ht _ := hQ.down {w} t ht (hQ.cover w)

theorem conditional_partition_iff {A : Type} (p : Set W) (q : W → A) :
    (∃ (B : Type) (f : W → B), inqImp {s | s ⊆ p} (partIssue q) = partIssue f) ↔ p = Set.univ ∨ p ∈ partIssue q := by
  have mem (s : Set W) : s ∈ inqImp {s | s ⊆ p} (partIssue q) ↔ s ∩ p ∈ partIssue q :=
    ⟨fun h => h _ Set.inter_subset_left Set.inter_subset_right,
      fun ⟨a, ha⟩ t hts htp => ⟨a, fun w hw => ha w ⟨hts hw, htp hw⟩⟩⟩
  constructor
  · rintro ⟨B, f, h⟩
    refine or_iff_not_imp_left.2 fun hp => ?_
    obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem p).1 hp
    have hf (v : W) (hv : v ∈ p) : f v = f w := by
      obtain ⟨b, hb⟩ : ({v, w} : Set W) ∈ partIssue f := by
        refine h ▸ (mem _).2 ⟨q v, ?_⟩
        rintro x ⟨rfl | rfl, hx⟩
        exacts [rfl, absurd hx hw]
      exact (hb v (.inl rfl)).trans (hb w (.inr rfl)).symm
    have : p ∈ inqImp {s | s ⊆ p} (partIssue q) := h ▸ ⟨f w, hf⟩
    rwa [mem, Set.inter_self] at this
  · rintro (rfl | ⟨a, ha⟩)
    · exact ⟨A, q, Set.ext fun s => by rw [mem, Set.inter_univ]⟩
    · exact ⟨Unit, fun _ => (), Set.ext fun s => (mem s).trans
        ⟨fun _ => ⟨(), fun _ _ => rfl⟩, fun _ => ⟨a, fun w hw => ha w hw.2⟩⟩⟩

end

/-! ## Gilmore's criterion for mention-some issues -/

section

variable {M A : Type}

/-- The Gilmore condition on the fibres of `R`. -/
def Gilmore (R : M → A → Prop) : Prop :=
  ∀ a b c, (fib R a ∩ fib R b) ∪ (fib R b ∩ fib R c) ∪ (fib R a ∩ fib R c) ∈ mentionSome R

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

/-- Pairwise witnessing restricted to finite states. -/
def FinPairwiseWitnessed {W : Type} (I : Issue W) : Prop :=
  ∀ Γ : Set W, Γ.Finite → (∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set W) ∈ I) → Γ ∈ I

theorem finPairwiseWitnessed_of_gilmore {M A : Type} [Nonempty A] (R : M → A → Prop)
    (hg : Gilmore R) : FinPairwiseWitnessed (mentionSome R) := by
  suffices key : ∀ n, ∀ Γ : Set M, Γ.Finite → Γ.ncard = n →
      (∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set M) ∈ mentionSome R) → Γ ∈ mentionSome R from
    fun Γ hf => key _ Γ hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Γ hf hn hp
  by_cases h3 : 2 < Γ.ncard
  · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hf).1 h3
    have sub : ∀ u ∈ Γ, Γ \ {u} ∈ mentionSome R := fun u hu =>
      ih _ (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem hu hf) _ (hf.subset Set.sdiff_subset) rfl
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
          exact h3 ((Set.two_lt_ncard_iff hf).2
            ⟨x, y, z, hx, hy, hz, hyx'.symm, hzx.symm, hzy.symm⟩)
        exact mentionSome_down R _ _ hcov (hp x hx y hy)

theorem pairwiseWitnessed_mentionSome_iff_gilmore [Nonempty A] {R : M → A → Prop}
    (hR : {m | (wholesOf R m).Infinite}.Finite) : PairwiseWitnessed (mentionSome R) ↔ Gilmore R := by
  refine ⟨gilmore_of_pairwiseWitnessed R, fun hg Γ hp => ?_⟩
  have hfin := finPairwiseWitnessed_of_gilmore R hg
  by_cases h : ∃ m ∈ Γ, (wholesOf R m).Finite
  · obtain ⟨m, hm, hf⟩ := h
    by_contra hn
    obtain ⟨S, hS, hSf, ho⟩ := FiniteResponseSets.exists_finite_obstruction hn hm hf
    exact ho.1 (hfin S hSf fun x hx y hy => hp x (hS hx) y (hS hy))
  · exact hfin Γ (hR.subset fun m hm hf => h ⟨m, hm, hf⟩) hp

/-- `m` accepts every response larger than `m`. -/
def ltRel (m a : ℕ) : Prop := m < a

theorem ltRel_gilmore_not_pairwiseWitnessed :
    Gilmore ltRel ∧ ¬ PairwiseWitnessed (mentionSome ltRel) := by
  refine ⟨fun a b c => ⟨a + b + c, fun w hw => ?_⟩, fun h => ?_⟩
  · simp only [fib, ltRel, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hw
    show w < a + b + c
    omega
  · obtain ⟨b, hb⟩ := h Set.univ fun x _ y _ =>
      (pair_mem_mentionSome_iff ltRel x y).2 ⟨x + y + 1, by simp only [ltRel]; omega⟩
    exact absurd (hb b trivial) (lt_irrefl b)

end

end Cascade.Inquiry.Issues.PartitionDecomposition
