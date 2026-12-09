import Research.B004.OverlapResolution

/-!
# B005 — futures of a resolution report under evidence restriction

Research Lean (not adopted), commission B005, participant formalizer-1, against Cascade 1.0.1
(build 1.0.1+lean4.36.0).  Builds on `Research/B004/OverlapResolution.lean` (B004, unchanged).

New notions introduced here (the release lacks them):
* `RFut I Γ Γ'` : `Γ` and `Γ'` have the same resolution report under every evidence restriction;
* `restrictWord l Γ` : apply the restrictions of the word `l` in order;
* `Delta q Γ` : the ordered residual pairs of `q` in `Γ` (Δ_q);
* `Obs I Γ` : the obstructions of `I` lying inside `Γ`;
* `ObsComplete I Γ`, `Finitary I`, `KWitnessed I k` : hypotheses under which obstructions suffice;
* `RFutRep Rep I` : futures under words from a restricted repertoire `Rep`;
* `cells o`, `cellField q o Γ c` : outcome cells of `o`, and the answers left in a cell.
-/

namespace B005.RestrictionFutures

open Inquiry.Resolution B004.OverlapResolution

/-! ## T1. Future equivalence for restriction -/

section Futures

variable {W : Type}

/-- `Γ` and `Γ'` have the same future: every evidence restriction leaves both resolved or both
unresolved. -/
def RFut (I : Issue W) (Γ Γ' : Set W) : Prop := ∀ E : Set W, (Γ ∩ E ∈ I ↔ Γ' ∩ E ∈ I)

theorem rfut_equivalence (I : Issue W) : Equivalence (RFut I) :=
  ⟨fun _ _ => Iff.rfl, fun h E => (h E).symm, fun h h' E => (h E).trans (h' E)⟩

/-- **T1(a).** Future-equivalent families have the same report. -/
theorem RFut.report {I : Issue W} {Γ Γ' : Set W} (h : RFut I Γ Γ') : Γ ∈ I ↔ Γ' ∈ I := by
  simpa using h Set.univ

/-- **T1(b).** Future equivalence is stable under every restriction. -/
theorem RFut.restrict {I : Issue W} {Γ Γ' : Set W} (h : RFut I Γ Γ') (E : Set W) :
    RFut I (Γ ∩ E) (Γ' ∩ E) := by
  intro F
  simpa only [Set.inter_assoc] using h (E ∩ F)

/-- **T1, coarsest.** Any relation that preserves the report and is stable under restriction is
contained in `RFut I`. -/
theorem le_rfut {I : Issue W} {R : Set W → Set W → Prop}
    (ha : ∀ Γ Γ', R Γ Γ' → (Γ ∈ I ↔ Γ' ∈ I))
    (hb : ∀ Γ Γ' E, R Γ Γ' → R (Γ ∩ E) (Γ' ∩ E)) :
    ∀ Γ Γ', R Γ Γ' → RFut I Γ Γ' :=
  fun _ _ h E => ha _ _ (hb _ _ E h)

/-- Apply the restrictions of a word in order. -/
def restrictWord (l : List (Set W)) (Γ : Set W) : Set W := l.foldl (· ∩ ·) Γ

theorem biInter_cons (E : Set W) (l : List (Set W)) :
    (⋂ F ∈ E :: l, F) = E ∩ ⋂ F ∈ l, F := by
  ext w; simp

/-- **T1, words.** A restriction word acts as one restriction, by the intersection of its letters. -/
theorem restrictWord_eq (l : List (Set W)) (Γ : Set W) :
    restrictWord l Γ = Γ ∩ ⋂ E ∈ l, E := by
  induction l generalizing Γ with
  | nil => simp [restrictWord]
  | cons E l ih =>
    simp only [restrictWord, List.foldl_cons] at ih ⊢
    rw [ih, biInter_cons, Set.inter_assoc]

/-- **T1, words.** Futures under single restrictions are futures under all restriction words. -/
theorem rfut_iff_words (I : Issue W) (Γ Γ' : Set W) :
    RFut I Γ Γ' ↔ ∀ l : List (Set W), (restrictWord l Γ ∈ I ↔ restrictWord l Γ' ∈ I) := by
  constructor
  · intro h l
    rw [restrictWord_eq, restrictWord_eq]
    exact h _
  · intro h E
    simpa [restrictWord] using h [E]

end Futures

/-! ## T2. The pair catalogue Δ_q -/

section Pairs

variable {W B : Type}

/-- The residual-pair catalogue: ordered pairs in `Γ` with different answers. -/
def Delta (q : W → B) (Γ : Set W) : Set (W × W) := {p | p.1 ∈ Γ ∧ p.2 ∈ Γ ∧ q p.1 ≠ q p.2}

/-- **T2.** Restriction acts exactly on the pair carrier. -/
theorem Delta_inter (q : W → B) (Γ E : Set W) : Delta q (Γ ∩ E) = Delta q Γ ∩ (E ×ˢ E) := by
  ext ⟨x, y⟩
  simp only [Delta, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod]
  tauto

/-- Resolution of a partition issue depends only on the answer image (no hypothesis). -/
theorem mem_partIssue_iff_image (q : W → B) (Γ : Set W) :
    Γ ∈ partIssue q ↔ ∃ b, q '' Γ ⊆ {b} :=
  ⟨fun ⟨b, hb⟩ => ⟨b, by rintro _ ⟨w, hw, rfl⟩; exact hb w hw⟩,
   fun ⟨b, hb⟩ => ⟨b, fun w hw => hb ⟨w, hw, rfl⟩⟩⟩

/-- **T2, report, exact convention.** `Γ` resolves `q` iff it has no residual pair and, in addition,
`Γ` is nonempty or there is some answer (the empty state resolves iff `B` is inhabited). -/
theorem mem_partIssue_iff_Delta_general (q : W → B) (Γ : Set W) :
    Γ ∈ partIssue q ↔ (Γ.Nonempty ∨ Nonempty B) ∧ Delta q Γ = ∅ := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨Or.inr ⟨b⟩, Set.eq_empty_iff_forall_notMem.2 ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy, hne⟩
    exact hne ((hb x hx).trans (hb y hy).symm)
  · rintro ⟨hne, hD⟩
    rcases Γ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rcases hne with ⟨_, h⟩ | hb
      · exact h.elim
      · obtain ⟨b⟩ := hb
        exact ⟨b, fun _ h => h.elim⟩
    · refine ⟨q x, fun y hy => ?_⟩
      by_contra hxy
      exact Set.eq_empty_iff_forall_notMem.1 hD (y, x) ⟨hy, hx, hxy⟩

/-- **T2, report.** With some answer available, `Γ` resolves `q` iff `Δ_q Γ` is empty. -/
theorem mem_partIssue_iff_Delta [Nonempty B] (q : W → B) (Γ : Set W) :
    Γ ∈ partIssue q ↔ Delta q Γ = ∅ := by
  rw [mem_partIssue_iff_Delta_general]
  exact ⟨fun h => h.2, fun h => ⟨Or.inr inferInstance, h⟩⟩

/-- Boundary case: with no situations and no answers, `Δ` of the empty state is empty, yet the empty
state does not resolve. -/
theorem Delta_empty_boundary :
    Delta (fun e : Empty => e) ∅ = ∅ ∧ (∅ : Set Empty) ∉ partIssue (fun e : Empty => e) :=
  ⟨Set.eq_empty_iff_forall_notMem.2 fun p _ => p.1.elim, partIssue_empty_obstruction.1⟩

/-- One inclusion of T2, from one direction of future equivalence. -/
theorem Delta_subset_of_rfut (q : W → B) {Γ Γ' : Set W} (h : RFut (partIssue q) Γ Γ') :
    Delta q Γ ⊆ Delta q Γ' := by
  rintro ⟨x, y⟩ ⟨hx, hy, hne⟩
  have h1 : Γ ∩ {x, y} ∉ partIssue q := by
    rw [Set.inter_eq_right.2 (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))]
    exact (partIssue_pair_obstruction q hne).1
  have h2 : Γ' ∩ {x, y} ∉ partIssue q := fun h' => h1 ((h {x, y}).2 h')
  refine ⟨?_, ?_, hne⟩
  · by_contra hx'
    apply h2
    refine ⟨q y, fun w hw => ?_⟩
    rcases hw.2 with rfl | rfl
    · exact absurd hw.1 hx'
    · rfl
  · by_contra hy'
    apply h2
    refine ⟨q x, fun w hw => ?_⟩
    rcases hw.2 with rfl | rfl
    · rfl
    · exact absurd hw.1 hy'

/-- **T2, main.** Two families have the same future for `q`-resolution under arbitrary evidence
restriction iff they have the same residual-pair catalogue.  No finiteness, no hypothesis on `B`. -/
theorem rfut_partIssue_iff (q : W → B) (Γ Γ' : Set W) :
    RFut (partIssue q) Γ Γ' ↔ Delta q Γ = Delta q Γ' := by
  by_cases hB : Nonempty B
  swap
  · have hW : ∀ s : Set W, s = ∅ := fun s =>
      Set.eq_empty_iff_forall_notMem.2 fun w _ => hB ⟨q w⟩
    rw [hW Γ, hW Γ']
    exact ⟨fun _ => rfl, fun _ => (rfut_equivalence _).refl _⟩
  constructor
  · intro h
    exact Set.Subset.antisymm (Delta_subset_of_rfut q h)
      (Delta_subset_of_rfut q ((rfut_equivalence _).symm h))
  · intro hD E
    rw [mem_partIssue_iff_Delta, mem_partIssue_iff_Delta, Delta_inter, Delta_inter, hD]

end Pairs

/-! ## T3. The obstruction catalogue -/

section Obstructions

variable {W : Type}

/-- The obstructions of `I` lying inside `Γ`. -/
def Obs (I : Issue W) (Γ : Set W) : Set (Set W) := {S | S ⊆ Γ ∧ IsObstruction I S}

/-- **T3.** Restriction acts on the obstruction catalogue by keeping those inside the evidence. -/
theorem Obs_inter (I : Issue W) (Γ E : Set W) : Obs I (Γ ∩ E) = Obs I Γ ∩ {S | S ⊆ E} := by
  ext S
  simp only [Obs, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_inter_iff]
  tauto

/-- **T3, one direction, no hypothesis at all** (not even downward closure): future-equivalent
families have the same obstructions. -/
theorem Obs_subset_of_rfut {I : Issue W} {Γ Γ' : Set W} (h : RFut I Γ Γ') :
    Obs I Γ ⊆ Obs I Γ' := by
  rintro S ⟨hSΓ, hS⟩
  refine ⟨?_, hS⟩
  have h1 : Γ' ∩ S ∉ I := by
    intro h'
    apply hS.1
    rw [← Set.inter_eq_right.2 hSΓ]
    exact (h S).2 h'
  by_contra hsub
  exact h1 (hS.2 _ ⟨Set.inter_subset_right, fun h => hsub (h.trans Set.inter_subset_left)⟩)

theorem Obs_eq_of_rfut {I : Issue W} {Γ Γ' : Set W} (h : RFut I Γ Γ') : Obs I Γ = Obs I Γ' :=
  Set.Subset.antisymm (Obs_subset_of_rfut h) (Obs_subset_of_rfut ((rfut_equivalence I).symm h))

/-- Every non-resolving part of `Γ` contains an obstruction. -/
def ObsComplete (I : Issue W) (Γ : Set W) : Prop :=
  ∀ T ⊆ Γ, T ∉ I → ∃ S ⊆ T, IsObstruction I S

theorem rfut_of_Obs_subset {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    {Γ Γ' : Set W} (hc : ObsComplete I Γ) (h : Obs I Γ ⊆ Obs I Γ') (E : Set W) :
    Γ ∩ E ∉ I → Γ' ∩ E ∉ I := by
  intro hE h'
  obtain ⟨S, hS, hob⟩ := hc _ Set.inter_subset_left hE
  have hS' : S ∈ Obs I Γ' := h ⟨hS.trans Set.inter_subset_left, hob⟩
  exact hob.1 (hdown _ S (Set.subset_inter hS'.1 (hS.trans Set.inter_subset_right)) h')

/-- **T3, main (general form).** For a downward-closed issue, and families in which every
non-resolving part contains an obstruction, future equivalence is equality of obstruction
catalogues. -/
theorem rfut_iff_Obs_eq {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) {Γ Γ' : Set W}
    (hc : ObsComplete I Γ) (hc' : ObsComplete I Γ') :
    RFut I Γ Γ' ↔ Obs I Γ = Obs I Γ' := by
  refine ⟨Obs_eq_of_rfut, fun h E => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · by_contra h2
    exact rfut_of_Obs_subset hdown hc' h.symm.subset E h2 h1
  · by_contra h2
    exact rfut_of_Obs_subset hdown hc h.subset E h2 h1

/-- A finite family is obstruction-complete, for any issue. -/
theorem obsComplete_of_finite (I : Issue W) {Γ : Set W} (hΓ : Γ.Finite) : ObsComplete I Γ := by
  intro T hT hTI
  have hTf : T.Finite := hΓ.subset hT
  obtain ⟨S, ⟨hST, hSI⟩, hmin⟩ :=
    (measure (Set.ncard (α := W))).wf.has_min {S | S ⊆ T ∧ S ∉ I} ⟨T, subset_rfl, hTI⟩
  refine ⟨S, hST, hSI, fun U hU => ?_⟩
  by_contra hUI
  exact hmin U ⟨hU.subset.trans hST, hUI⟩ (Set.ncard_lt_ncard hU (hTf.subset hST))

/-- **T3, finite families.** -/
theorem rfut_iff_Obs_eq_of_finite {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    {Γ Γ' : Set W} (hΓ : Γ.Finite) (hΓ' : Γ'.Finite) :
    RFut I Γ Γ' ↔ Obs I Γ = Obs I Γ' :=
  rfut_iff_Obs_eq hdown (obsComplete_of_finite I hΓ) (obsComplete_of_finite I hΓ')

/-- **T3, finitely many situations.** -/
theorem rfut_iff_Obs_eq_finiteType [Finite W] {I : Issue W}
    (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (Γ Γ' : Set W) :
    RFut I Γ Γ' ↔ Obs I Γ = Obs I Γ' :=
  rfut_iff_Obs_eq_of_finite hdown (Set.toFinite Γ) (Set.toFinite Γ')

/-- Failure is finitely witnessed (compactness of the issue). -/
def Finitary (I : Issue W) : Prop := ∀ Γ : Set W, Γ ∉ I → ∃ T ⊆ Γ, T.Finite ∧ T ∉ I

theorem obsComplete_of_finitary {I : Issue W} (hI : Finitary I) (Γ : Set W) : ObsComplete I Γ := by
  intro T _ hTI
  obtain ⟨T₀, hT₀, hf, hT₀I⟩ := hI T hTI
  obtain ⟨S, hS, hob⟩ := obsComplete_of_finite I hf T₀ subset_rfl hT₀I
  exact ⟨S, hS.trans hT₀, hob⟩

/-- **T3, finitary issues, arbitrary families (no finiteness of `W` or of the families).** -/
theorem rfut_iff_Obs_eq_of_finitary {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (hI : Finitary I) (Γ Γ' : Set W) :
    RFut I Γ Γ' ↔ Obs I Γ = Obs I Γ' :=
  rfut_iff_Obs_eq hdown (obsComplete_of_finitary hI Γ) (obsComplete_of_finitary hI Γ')

/-! ### Finiteness is needed -/

/-- The finite subsets of `ℕ`. -/
def finSets : Issue ℕ := {s | s.Finite}

theorem isIssue_finSets : IsIssue finSets :=
  ⟨Set.finite_empty, fun _ _ h hs => Set.Finite.subset hs h, fun w => Set.finite_singleton w⟩

theorem Obs_finSets (Γ : Set ℕ) : Obs finSets Γ = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun S hS => finiteSets_no_obstruction.2.2 ⟨S, hS.2⟩

/-- **T3, counterexample.** For the issue of finite subsets of `ℕ` (a genuine `IsIssue`), `univ`
and `∅` have the same (empty) obstruction catalogue but different futures (indeed different
reports).  One finite family (`∅`) does not suffice. -/
theorem finSets_Obs_eq_not_rfut :
    IsIssue finSets ∧ Obs finSets Set.univ = Obs finSets ∅ ∧ (∅ : Set ℕ).Finite ∧
      ¬ RFut finSets Set.univ ∅ := by
  refine ⟨isIssue_finSets, by rw [Obs_finSets, Obs_finSets], Set.finite_empty, fun h => ?_⟩
  have := (h.report).2 Set.finite_empty
  exact Set.infinite_univ this

/-! ### k-witnessed issues: small obstructions suffice -/

/-- Every family all of whose parts of size `≤ k` resolve, resolves. -/
def KWitnessed (I : Issue W) (k : ℕ) : Prop :=
  ∀ Γ : Set W, (∀ T ⊆ Γ, T.encard ≤ k → T ∈ I) → Γ ∈ I

/-- In a `k`-witnessed issue every obstruction has at most `k` elements (no finiteness). -/
theorem KWitnessed.obstruction_encard_le {I : Issue W} {k : ℕ} (hK : KWitnessed I k)
    {S : Set W} (hS : IsObstruction I S) : S.encard ≤ k := by
  by_contra hlt
  apply hS.1
  refine hK S fun T hT hTk => hS.2 T ⟨hT, fun hST => hlt ?_⟩
  exact (Set.encard_le_encard hST).trans hTk

theorem KWitnessed.finitary {I : Issue W} {k : ℕ} (hK : KWitnessed I k) : Finitary I := by
  intro Γ hΓ
  by_contra h
  push Not at h
  exact hΓ (hK Γ fun T hT hTk => h T hT (Set.finite_of_encard_le_coe hTk))

/-- **T3, k-witnessed.** For a downward-closed `k`-witnessed issue, futures (over arbitrary
families, no finiteness) are determined by the obstructions of size `≤ k`, and these are all the
obstructions. -/
theorem rfut_iff_smallObs_eq {I : Issue W} {k : ℕ} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (hK : KWitnessed I k) (Γ Γ' : Set W) :
    (Obs I Γ ⊆ {S | S.encard ≤ k}) ∧
      (RFut I Γ Γ' ↔ Obs I Γ ∩ {S | S.encard ≤ k} = Obs I Γ' ∩ {S | S.encard ≤ k}) := by
  have hsmall : ∀ Γ, Obs I Γ ⊆ {S | S.encard ≤ k} := fun _ S hS => hK.obstruction_encard_le hS.2
  refine ⟨hsmall Γ, ?_⟩
  rw [Set.inter_eq_left.2 (hsmall Γ), Set.inter_eq_left.2 (hsmall Γ')]
  exact rfut_iff_Obs_eq_of_finitary hdown hK.finitary Γ Γ'

/-! ### Partition issues: obstructions are the disagreeing pairs, recovering T2 -/

theorem partIssue_down {B : Type} (q : W → B) : ∀ s t, t ⊆ s → s ∈ partIssue q → t ∈ partIssue q :=
  mentionSome_down (fun m a => q m = a)

theorem partIssue_finitary {B : Type} [Nonempty B] (q : W → B) : Finitary (partIssue q) := by
  intro Γ hΓ
  rw [mem_partIssue_iff_Delta] at hΓ
  obtain ⟨⟨x, y⟩, hx, hy, hne⟩ := Set.nonempty_iff_ne_empty.2 hΓ
  exact ⟨{x, y}, Set.insert_subset hx (Set.singleton_subset_iff.2 hy),
    (Set.finite_singleton y).insert x, (partIssue_pair_obstruction q hne).1⟩

/-- **T3 → T2.** The obstruction catalogue of a partition issue is the image of the pair catalogue
under `(x, y) ↦ {x, y}` (uses B004's `partIssue_obstruction_iff`). -/
theorem Obs_partIssue_eq_image {B : Type} [Nonempty B] (q : W → B) (Γ : Set W) :
    Obs (partIssue q) Γ = (fun p : W × W => ({p.1, p.2} : Set W)) '' Delta q Γ := by
  ext S
  constructor
  · rintro ⟨hSΓ, hS⟩
    obtain ⟨x, y, hne, rfl⟩ := (partIssue_obstruction_iff q _).1 hS
    exact ⟨(x, y), ⟨hSΓ (by simp), hSΓ (by simp), hne⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hne⟩, rfl⟩
    exact ⟨Set.insert_subset hx (Set.singleton_subset_iff.2 hy), partIssue_pair_obstruction q hne⟩

/-- Equal pair catalogues iff equal obstruction catalogues, for partition issues. -/
theorem Delta_eq_iff_Obs_eq {B : Type} [Nonempty B] (q : W → B) (Γ Γ' : Set W) :
    Delta q Γ = Delta q Γ' ↔ Obs (partIssue q) Γ = Obs (partIssue q) Γ' := by
  constructor
  · intro h; rw [Obs_partIssue_eq_image, Obs_partIssue_eq_image, h]
  · intro h
    have key : ∀ Γ Γ' : Set W, Obs (partIssue q) Γ ⊆ Obs (partIssue q) Γ' →
        Delta q Γ ⊆ Delta q Γ' := by
      rintro Γ Γ' hsub ⟨x, y⟩ ⟨hx, hy, hne⟩
      have hm := hsub ⟨Set.insert_subset hx (Set.singleton_subset_iff.2 hy),
        partIssue_pair_obstruction q hne⟩
      exact ⟨hm.1 (by simp), hm.1 (by simp), hne⟩
    exact Set.Subset.antisymm (key _ _ h.subset) (key _ _ h.symm.subset)

/-- **T2 recovered as a corollary of T3** (here with `Nonempty B`; the direct proof
`rfut_partIssue_iff` needs no hypothesis). -/
theorem rfut_partIssue_iff_via_Obs {B : Type} [Nonempty B] (q : W → B) (Γ Γ' : Set W) :
    RFut (partIssue q) Γ Γ' ↔ Delta q Γ = Delta q Γ' :=
  (rfut_iff_Obs_eq_of_finitary (partIssue_down q) (partIssue_finitary q) Γ Γ').trans
    (Delta_eq_iff_Obs_eq q Γ Γ').symm

end Obstructions

/-! ## T4. Restricted repertoire: outcome cells -/

section Repertoire

variable {W B O : Type}

/-- Futures under restriction words whose letters come from the repertoire `Rep`. -/
def RFutRep (Rep : Set (Set W)) (I : Issue W) (Γ Γ' : Set W) : Prop :=
  ∀ l : List (Set W), (∀ E ∈ l, E ∈ Rep) → (restrictWord l Γ ∈ I ↔ restrictWord l Γ' ∈ I)

/-- With the full repertoire, `RFutRep` is `RFut`. -/
theorem rfutRep_univ (I : Issue W) (Γ Γ' : Set W) : RFutRep Set.univ I Γ Γ' ↔ RFut I Γ Γ' := by
  rw [rfut_iff_words]
  exact ⟨fun h l => h l fun _ _ => trivial, fun h l _ => h l⟩

/-- The outcome cells of `o`. -/
def cells (o : W → O) : Set (Set W) := Set.range fun c => o ⁻¹' {c}

/-- A word of cells intersects to everything, one cell, or nothing. -/
theorem biInter_cells (o : W → O) (l : List (Set W)) (hl : ∀ E ∈ l, E ∈ cells o) :
    (⋂ E ∈ l, E) = Set.univ ∨ (∃ c, (⋂ E ∈ l, E) = o ⁻¹' {c}) ∨ (⋂ E ∈ l, E) = ∅ := by
  induction l with
  | nil => left; simp
  | cons E l ih =>
    obtain ⟨c, rfl⟩ := hl E List.mem_cons_self
    rw [biInter_cons]
    rcases ih (fun F hF => hl F (List.mem_cons_of_mem _ hF)) with h | ⟨d, h⟩ | h <;> rw [h]
    · exact Or.inr (Or.inl ⟨c, Set.inter_univ _⟩)
    · by_cases hcd : c = d
      · subst hcd; exact Or.inr (Or.inl ⟨c, Set.inter_self _⟩)
      · refine Or.inr (Or.inr (Set.eq_empty_iff_forall_notMem.2 fun w hw => hcd ?_))
        exact (show o w = c from hw.1).symm.trans hw.2
    · exact Or.inr (Or.inr (Set.inter_empty _))

/-- **T4, reduction.** Under the cell repertoire, futures are exactly: the same whole report and
the same report in every cell. -/
theorem rfutRep_cells_iff (I : Issue W) (o : W → O) (Γ Γ' : Set W) :
    RFutRep (cells o) I Γ Γ' ↔
      (Γ ∈ I ↔ Γ' ∈ I) ∧ ∀ c, (Γ ∩ o ⁻¹' {c} ∈ I ↔ Γ' ∩ o ⁻¹' {c} ∈ I) := by
  constructor
  · intro h
    refine ⟨h [] (by simp), fun c => ?_⟩
    simpa [restrictWord] using h [o ⁻¹' {c}] (by simp [cells])
  · rintro ⟨h0, hc⟩ l hl
    rw [restrictWord_eq, restrictWord_eq]
    rcases biInter_cells o l hl with h | ⟨c, h⟩ | h <;> rw [h]
    · simpa using h0
    · exact hc c
    · simp

/-- The answers left in cell `c`. -/
def cellField (q : W → B) (o : W → O) (Γ : Set W) (c : O) : Set B := q '' (Γ ∩ o ⁻¹' {c})

theorem mem_joint_iff (q : W → B) (o : W → O) (Γ : Set W) (b : B) (c : O) :
    (b, c) ∈ (fun w => (q w, o w)) '' Γ ↔ b ∈ cellField q o Γ c := by
  constructor
  · rintro ⟨w, hw, hwe⟩
    simp only [Prod.mk.injEq] at hwe
    obtain ⟨rfl, rfl⟩ := hwe
    exact ⟨w, ⟨hw, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hc⟩, rfl⟩
    exact ⟨w, hw, show (q w, o w) = (q w, c) by rw [show o w = c from hc]⟩

/-- The joint image is the same datum as the family of cell answer-fields. -/
theorem cellField_eq_iff_joint (q : W → B) (o : W → O) (Γ Γ' : Set W) :
    cellField q o Γ = cellField q o Γ' ↔
      (fun w => (q w, o w)) '' Γ = (fun w => (q w, o w)) '' Γ' := by
  constructor
  · intro h; ext ⟨b, c⟩; rw [mem_joint_iff, mem_joint_iff, h]
  · intro h; funext c; ext b; rw [← mem_joint_iff, ← mem_joint_iff, h]

theorem image_eq_fst_joint (q : W → B) (o : W → O) (Γ : Set W) :
    q '' Γ = Prod.fst '' ((fun w => (q w, o w)) '' Γ) := by
  rw [Set.image_image]

/-- **T4, exact.** Cell-futures of `q`-resolution: the whole answer field is at most a singleton
for both or neither, and likewise in every cell. -/
theorem rfutRep_cells_partIssue_iff (q : W → B) (o : W → O) (Γ Γ' : Set W) :
    RFutRep (cells o) (partIssue q) Γ Γ' ↔
      ((∃ b, q '' Γ ⊆ {b}) ↔ (∃ b, q '' Γ' ⊆ {b})) ∧
        ∀ c, ((∃ b, cellField q o Γ c ⊆ {b}) ↔ (∃ b, cellField q o Γ' c ⊆ {b})) := by
  simp only [rfutRep_cells_iff, mem_partIssue_iff_image, cellField]

/-- **T4, sufficiency.** The joint image `(q, o) '' Γ` determines the cell-futures of
`q`-resolution. -/
theorem rfutRep_cells_of_joint (q : W → B) (o : W → O) {Γ Γ' : Set W}
    (h : (fun w => (q w, o w)) '' Γ = (fun w => (q w, o w)) '' Γ') :
    RFutRep (cells o) (partIssue q) Γ Γ' := by
  have hc := (cellField_eq_iff_joint q o Γ Γ').2 h
  rw [rfutRep_cells_partIssue_iff, image_eq_fst_joint q o Γ, image_eq_fst_joint q o Γ', h, hc]
  exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

/-! ### The brief's example -/

/-- `W = Bool × Bool`: first coordinate the answer, second the observation. -/
def Γ₁ : Set (Bool × Bool) := {(false, false), (true, true)}

/-- **T4, example.** `Γ₁` and `univ` have the same answer image and the same observation image;
every cell of `Γ₁` resolves the answer and no cell of `univ` does; the joint images differ; so the
cell-futures differ. -/
theorem brief_example :
    Prod.fst '' Γ₁ = Prod.fst '' (Set.univ : Set (Bool × Bool)) ∧
    Prod.snd '' Γ₁ = Prod.snd '' (Set.univ : Set (Bool × Bool)) ∧
    (∀ c, Γ₁ ∩ Prod.snd ⁻¹' {c} ∈ partIssue (Prod.fst : Bool × Bool → Bool)) ∧
    (∀ c, (Set.univ : Set (Bool × Bool)) ∩ Prod.snd ⁻¹' {c} ∉
      partIssue (Prod.fst : Bool × Bool → Bool)) ∧
    (fun w : Bool × Bool => (w.1, w.2)) '' Γ₁ ≠ (fun w : Bool × Bool => (w.1, w.2)) '' Set.univ ∧
    ¬ RFutRep (cells Prod.snd) (partIssue (Prod.fst : Bool × Bool → Bool)) Γ₁ Set.univ := by
  have hcell : ∀ c, Γ₁ ∩ Prod.snd ⁻¹' {c} ∈ partIssue (Prod.fst : Bool × Bool → Bool) := by
    intro c
    refine ⟨c, fun w hw => ?_⟩
    rcases hw with ⟨hw, hc⟩
    rcases hw with rfl | rfl
    · exact hc
    · exact hc
  have hucell : ∀ c, (Set.univ : Set (Bool × Bool)) ∩ Prod.snd ⁻¹' {c} ∉
      partIssue (Prod.fst : Bool × Bool → Bool) := by
    rintro c ⟨a, ha⟩
    have h1 : false = a := ha (false, c) ⟨trivial, rfl⟩
    have h2 : true = a := ha (true, c) ⟨trivial, rfl⟩
    exact absurd (h1.trans h2.symm) (by decide)
  refine ⟨?_, ?_, hcell, hucell, ?_, ?_⟩
  · ext b
    simp only [Set.mem_image, Set.mem_univ, true_and, Γ₁, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases b
    · exact ⟨fun _ => ⟨(false, false), rfl⟩, fun _ => ⟨(false, false), Or.inl rfl, rfl⟩⟩
    · exact ⟨fun _ => ⟨(true, true), rfl⟩, fun _ => ⟨(true, true), Or.inr rfl, rfl⟩⟩
  · ext b
    simp only [Set.mem_image, Set.mem_univ, true_and, Γ₁, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases b
    · exact ⟨fun _ => ⟨(false, false), rfl⟩, fun _ => ⟨(false, false), Or.inl rfl, rfl⟩⟩
    · exact ⟨fun _ => ⟨(true, true), rfl⟩, fun _ => ⟨(true, true), Or.inr rfl, rfl⟩⟩
  · intro h
    have hm : (true, false) ∈ (fun w : Bool × Bool => (w.1, w.2)) '' Γ₁ :=
      h ▸ ⟨(true, false), trivial, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hm
    rcases hw with rfl | rfl <;> simp at hwe
  · intro h
    exact hucell false (((rfutRep_cells_iff _ _ _ _).1 h).2 false |>.1 (hcell false))

/-- The whole-family report is not redundant: `Γ₁` and `Γ₃` agree in every cell but `Γ₁` does not
resolve while `Γ₃` does (the empty word separates them). -/
def Γ₃ : Set (Bool × Bool) := {(false, false), (false, true)}

theorem whole_report_needed :
    (∀ c, (Γ₁ ∩ Prod.snd ⁻¹' {c} ∈ partIssue (Prod.fst : Bool × Bool → Bool) ↔
      Γ₃ ∩ Prod.snd ⁻¹' {c} ∈ partIssue (Prod.fst : Bool × Bool → Bool))) ∧
    ¬ RFutRep (cells Prod.snd) (partIssue (Prod.fst : Bool × Bool → Bool)) Γ₁ Γ₃ := by
  have h3 : Γ₃ ∈ partIssue (Prod.fst : Bool × Bool → Bool) := by
    refine ⟨false, fun w hw => ?_⟩
    rcases hw with rfl | rfl <;> rfl
  have h3c : ∀ c, Γ₃ ∩ Prod.snd ⁻¹' {c} ∈ partIssue (Prod.fst : Bool × Bool → Bool) :=
    fun c => partIssue_down _ _ _ Set.inter_subset_left h3
  refine ⟨fun c => ⟨fun _ => h3c c, fun _ => brief_example.2.2.1 c⟩, fun h => ?_⟩
  have h1 : Γ₁ ∈ partIssue (Prod.fst : Bool × Bool → Bool) :=
    (((rfutRep_cells_iff _ _ _ _).1 h).1).2 h3
  obtain ⟨a, ha⟩ := h1
  have e1 : false = a := ha (false, false) (Or.inl rfl)
  have e2 : true = a := ha (true, true) (Or.inr rfl)
  exact absurd (e1.trans e2.symm) (by decide)

/-- **T4, not coarsest.** `{(false,false)}` and `{(true,false)}` have different joint images but the
same cell-futures (every word leaves at most one answer in both). -/
theorem joint_not_coarsest :
    (fun w : Bool × Bool => (w.1, w.2)) '' {(false, false)} ≠
      (fun w : Bool × Bool => (w.1, w.2)) '' {(true, false)} ∧
    RFutRep (cells Prod.snd) (partIssue (Prod.fst : Bool × Bool → Bool))
      {(false, false)} {(true, false)} := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [Set.image_singleton, Set.image_singleton] at h
    simp at h
  · have hs : ∀ (x : Bool × Bool) (E : Set (Bool × Bool)),
        ({x} : Set (Bool × Bool)) ∩ E ∈ partIssue (Prod.fst : Bool × Bool → Bool) :=
      fun x E => ⟨x.1, fun w hw => by rw [Set.mem_singleton_iff.1 hw.1]⟩
    intro l _
    rw [restrictWord_eq, restrictWord_eq]
    exact ⟨fun _ => hs _ _, fun _ => hs _ _⟩

end Repertoire

end B005.RestrictionFutures
