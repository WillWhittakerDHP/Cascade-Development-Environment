import CascadeMemory.Inquiry.Issues.ObstructionBreaking
import CascadeMemory.Withdrawal.Core

/-!
# Futures of a resolution report under evidence restriction

The restriction future of an issue `I` is the general relation `Cascade.Withdrawal.SameFuture I`: `Γ` and `Γ'`
have the same resolution report under every evidence restriction.  Theorem names use `rfut` for it.

* `restrictWord l Γ` : apply the restrictions of the word `l` in order;
* `Delta q Γ` : the ordered residual pairs of `q` in `Γ` (`Δ_q`), which determine the future of a partition issue
  (`rfut_partIssue_iff`);
* `Obs I Γ` : the obstructions of `I` lying inside `Γ`, which the future determines (`Obs_eq_of_rfut`);
* `ObsComplete I Γ`, `Finitary I`, `Issues.ObstructionBreaking.KWitnessed k I` : hypotheses under which, for a
  downward-closed issue, the obstructions determine the future (`rfut_iff_Obs_eq`, `obsComplete_of_finitary`,
  `KWitnessed.finitary`); `ObsComplete` cannot be dropped, even when one family is finite (`finIssue_Obs_eq_not_rfut`);
* `RFutRep Rep I` : futures under words from a restricted repertoire `Rep`.  For the sets `E k` they are compared on
  the finite intersections of the `E k` (`rfutRep_range_iff`).  If the report and the restrictions depend on a
  situation only through its image under `a`, families with the same image have the same futures
  (`rfutRep_of_image_eq`);
* `cells o` : the outcome cells of `o`.  Futures are compared on the whole family and on each cell
  (`rfutRep_cells_iff`).  The joint image of `(q, o)` is sufficient for the future of `partIssue q` and not necessary
  (`rfutRep_cells_of_joint`, `joint_not_coarsest`), the two marginal images are not sufficient (`brief_example`), and
  neither are the reports in the cells without that of the whole family (`whole_report_needed`).
-/

namespace Cascade.Inquiry.RestrictionFutures

open _root_.Inquiry.Resolution Issues.MentionSome
open Issues.ObstructionBreaking (KWitnessed)
open Cascade.Withdrawal (SameFuture IsGround Grounds MinComplete Compact)

/-! ## Future equivalence for restriction

That `SameFuture I` preserves the report, is stable under restriction and is the coarsest such relation holds
for every family of sets (`SameFuture.mem_iff`, `SameFuture.inter`, `Cascade.Withdrawal.le_sameFuture`). -/

section Futures

variable {W : Type*}

/-- Apply the restrictions of a word in order. -/
def restrictWord (l : List (Set W)) (Γ : Set W) : Set W := l.foldl (· ∩ ·) Γ

theorem biInter_cons (E : Set W) (l : List (Set W)) :
    (⋂ F ∈ E :: l, F) = E ∩ ⋂ F ∈ l, F := by
  ext w; simp

theorem restrictWord_eq (l : List (Set W)) (Γ : Set W) :
    restrictWord l Γ = Γ ∩ ⋂ E ∈ l, E := by
  induction l generalizing Γ with
  | nil => simp [restrictWord]
  | cons E l ih =>
    simp only [restrictWord, List.foldl_cons] at ih ⊢
    rw [ih, biInter_cons, Set.inter_assoc]

theorem rfut_iff_words {W : Type} (I : Issue W) (Γ Γ' : Set W) :
    SameFuture I Γ Γ' ↔ ∀ l : List (Set W), (restrictWord l Γ ∈ I ↔ restrictWord l Γ' ∈ I) := by
  constructor
  · intro h l
    rw [restrictWord_eq, restrictWord_eq]
    exact h _
  · intro h E
    simpa [restrictWord] using h [E]

end Futures

/-! ## The pair catalogue `Δ_q` -/

section Pairs

variable {W B : Type}

/-- The residual-pair catalogue: ordered pairs in `Γ` with different answers. -/
def Delta (q : W → B) (Γ : Set W) : Set (W × W) := {p | p.1 ∈ Γ ∧ p.2 ∈ Γ ∧ q p.1 ≠ q p.2}

theorem Delta_inter (q : W → B) (Γ E : Set W) : Delta q (Γ ∩ E) = Delta q Γ ∩ (E ×ˢ E) := by
  ext ⟨x, y⟩
  simp only [Delta, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod]
  tauto

theorem mem_partIssue_iff_image (q : W → B) (Γ : Set W) :
    Γ ∈ partIssue q ↔ ∃ b, q '' Γ ⊆ {b} :=
  ⟨fun ⟨b, hb⟩ => ⟨b, by rintro _ ⟨w, hw, rfl⟩; exact hb w hw⟩,
   fun ⟨b, hb⟩ => ⟨b, fun w hw => hb ⟨w, hw, rfl⟩⟩⟩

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

theorem mem_partIssue_iff_Delta [Nonempty B] (q : W → B) (Γ : Set W) :
    Γ ∈ partIssue q ↔ Delta q Γ = ∅ := by
  rw [mem_partIssue_iff_Delta_general]
  exact ⟨fun h => h.2, fun h => ⟨Or.inr inferInstance, h⟩⟩

theorem Delta_empty_boundary :
    Delta (fun e : Empty => e) ∅ = ∅ ∧ (∅ : Set Empty) ∉ partIssue (fun e : Empty => e) :=
  ⟨Set.eq_empty_iff_forall_notMem.2 fun p _ => p.1.elim, partIssue_empty_obstruction.1⟩

theorem Delta_subset_of_rfut (q : W → B) {Γ Γ' : Set W} (h : SameFuture (partIssue q) Γ Γ') :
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

theorem rfut_partIssue_iff (q : W → B) (Γ Γ' : Set W) :
    SameFuture (partIssue q) Γ Γ' ↔ Delta q Γ = Delta q Γ' := by
  by_cases hB : Nonempty B
  swap
  · have hW : ∀ s : Set W, s = ∅ := fun s =>
      Set.eq_empty_iff_forall_notMem.2 fun w _ => hB ⟨q w⟩
    rw [hW Γ, hW Γ']
    exact ⟨fun _ => rfl, fun _ => (Cascade.Withdrawal.sameFuture_equivalence _).refl _⟩
  constructor
  · intro h
    exact Set.Subset.antisymm (Delta_subset_of_rfut q h)
      (Delta_subset_of_rfut q ((Cascade.Withdrawal.sameFuture_equivalence _).symm h))
  · intro hD E
    rw [mem_partIssue_iff_Delta, mem_partIssue_iff_Delta, Delta_inter, Delta_inter, hD]

end Pairs

/-! ## The obstruction catalogue -/

section Obstructions

variable {W : Type}

/-- The obstructions of `I` lying inside `Γ`. -/
def Obs (I : Issue W) (Γ : Set W) : Set (Set W) := {S | S ⊆ Γ ∧ IsObstruction I S}

/-- Every non-resolving part of `Γ` contains an obstruction. -/
def ObsComplete (I : Issue W) (Γ : Set W) : Prop :=
  ∀ T ⊆ Γ, T ∉ I → ∃ S ⊆ T, IsObstruction I S

theorem isUpperSet_compl {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) :
    IsUpperSet (Iᶜ : Set (Set W)) :=
  fun _ _ hab ha hb => ha (hdown _ _ hab hb)

theorem Obs_eq_grounds (I : Issue W) (Γ : Set W) : Obs I Γ = Grounds Iᶜ Γ := by
  ext S; simp only [Obs, Grounds, Set.mem_ofPred_eq, isObstruction_iff_isGround]

theorem Obs_inter (I : Issue W) (Γ E : Set W) : Obs I (Γ ∩ E) = Obs I Γ ∩ {S | S ⊆ E} := by
  rw [Obs_eq_grounds, Obs_eq_grounds, Cascade.Withdrawal.grounds_inter]

theorem obsComplete_iff (I : Issue W) (Γ : Set W) : ObsComplete I Γ ↔ MinComplete Iᶜ Γ := by
  simp only [ObsComplete, MinComplete, isObstruction_iff_isGround, Set.mem_compl_iff]

theorem Obs_eq_of_rfut {I : Issue W} {Γ Γ' : Set W} (h : SameFuture I Γ Γ') : Obs I Γ = Obs I Γ' := by
  rw [Obs_eq_grounds, Obs_eq_grounds]
  exact (Cascade.Withdrawal.sameFuture_compl.2 h).grounds_eq

theorem rfut_iff_Obs_eq {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) {Γ Γ' : Set W}
    (hc : ObsComplete I Γ) (hc' : ObsComplete I Γ') :
    SameFuture I Γ Γ' ↔ Obs I Γ = Obs I Γ' := by
  rw [← Cascade.Withdrawal.sameFuture_compl, Obs_eq_grounds, Obs_eq_grounds]
  exact Cascade.Withdrawal.sameFuture_iff_grounds_eq (isUpperSet_compl hdown) ((obsComplete_iff I Γ).1 hc)
    ((obsComplete_iff I Γ').1 hc')

theorem obsComplete_of_finite (I : Issue W) {Γ : Set W} (hΓ : Γ.Finite) : ObsComplete I Γ :=
  (obsComplete_iff I Γ).2 (Cascade.Withdrawal.minComplete_of_finite _ hΓ)

/-! `rfut_iff_Obs_eq` applies to finite families through `obsComplete_of_finite` (with `Set.toFinite` when `W` is
finite). -/

/-- Failure is finitely witnessed (compactness of the issue). -/
def Finitary (I : Issue W) : Prop := ∀ Γ : Set W, Γ ∉ I → ∃ T ⊆ Γ, T.Finite ∧ T ∉ I

theorem finitary_iff (I : Issue W) : Finitary I ↔ Compact Iᶜ := by
  simp only [Finitary, Compact, Set.mem_compl_iff]

theorem obsComplete_of_finitary {I : Issue W} (hI : Finitary I) (Γ : Set W) : ObsComplete I Γ :=
  (obsComplete_iff I Γ).2 (Cascade.Withdrawal.minComplete_of_compact ((finitary_iff I).1 hI) Γ)

/-! `rfut_iff_Obs_eq` applies to every pair of families of a finitary issue through `obsComplete_of_finitary`, with no
finiteness of `W` or of the families. -/

/-! ### Obstruction completeness is needed

The finite subsets of `ℕ` are `Cascade.Inquiry.Issues.MentionSome.finIssue`. -/

theorem Obs_finIssue (Γ : Set ℕ) : Obs finIssue Γ = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun S hS => finiteSets_no_obstruction.2.2 ⟨S, hS.2⟩

theorem finIssue_Obs_eq_not_rfut :
    IsIssue finIssue ∧ Obs finIssue Set.univ = Obs finIssue ∅ ∧ (∅ : Set ℕ).Finite ∧
      ¬ SameFuture finIssue Set.univ ∅ := by
  refine ⟨isIssue_finIssue, by rw [Obs_finIssue, Obs_finIssue], Set.finite_empty, fun h => ?_⟩
  have := h.mem_iff.2 Set.finite_empty
  exact Set.infinite_univ this

/-! ### k-witnessed issues are finitary, with small obstructions -/

theorem KWitnessed.obstruction_encard_le {I : Issue W} {k : ℕ} (hK : KWitnessed k I)
    {S : Set W} (hS : IsObstruction I S) : S.encard ≤ k := by
  by_contra hlt
  apply hS.1
  refine hK S fun T hT hTk => hS.2 T ⟨hT, fun hST => hlt ?_⟩
  exact (Set.encard_le_encard hST).trans hTk

theorem KWitnessed.finitary {I : Issue W} {k : ℕ} (hK : KWitnessed k I) : Finitary I := by
  intro Γ hΓ
  by_contra h
  push Not at h
  exact hΓ (hK Γ fun T hT hTk => h T hT (Set.finite_of_encard_le_coe hTk))

/-! ### Partition issues: obstructions are the disagreeing pairs -/

theorem partIssue_down {B : Type} (q : W → B) : ∀ s t, t ⊆ s → s ∈ partIssue q → t ∈ partIssue q :=
  mentionSome_down (fun m a => q m = a)

theorem partIssue_finitary {B : Type} [Nonempty B] (q : W → B) : Finitary (partIssue q) := by
  intro Γ hΓ
  rw [mem_partIssue_iff_Delta] at hΓ
  obtain ⟨⟨x, y⟩, hx, hy, hne⟩ := Set.nonempty_iff_ne_empty.2 hΓ
  exact ⟨{x, y}, Set.insert_subset hx (Set.singleton_subset_iff.2 hy),
    (Set.finite_singleton y).insert x, (partIssue_pair_obstruction q hne).1⟩

theorem Obs_partIssue_eq_image {B : Type} [Nonempty B] (q : W → B) (Γ : Set W) :
    Obs (partIssue q) Γ = (fun p : W × W => ({p.1, p.2} : Set W)) '' Delta q Γ := by
  ext S
  constructor
  · rintro ⟨hSΓ, hS⟩
    obtain ⟨x, y, hne, rfl⟩ := (partIssue_obstruction_iff q _).1 hS
    exact ⟨(x, y), ⟨hSΓ (by simp), hSΓ (by simp), hne⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hne⟩, rfl⟩
    exact ⟨Set.insert_subset hx (Set.singleton_subset_iff.2 hy), partIssue_pair_obstruction q hne⟩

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

end Obstructions

/-! ## Restricted repertoire: outcome cells -/

section Repertoire

variable {W B O : Type}

/-- Futures under restriction words whose letters come from the repertoire `Rep`. -/
def RFutRep (Rep : Set (Set W)) (I : Issue W) (Γ Γ' : Set W) : Prop :=
  ∀ l : List (Set W), (∀ E ∈ l, E ∈ Rep) → (restrictWord l Γ ∈ I ↔ restrictWord l Γ' ∈ I)

theorem rfutRep_univ (I : Issue W) (Γ Γ' : Set W) : RFutRep Set.univ I Γ Γ' ↔ SameFuture I Γ Γ' := by
  rw [rfut_iff_words]
  exact ⟨fun h l => h l fun _ _ => trivial, fun h l _ => h l⟩

theorem rfutRep_range_iff {κ : Type} (E : κ → Set W) (I : Issue W) (Γ Γ' : Set W) :
    RFutRep (Set.range E) I Γ Γ' ↔
      ∀ F : Set κ, F.Finite → (Γ ∩ ⋂ k ∈ F, E k ∈ I ↔ Γ' ∩ ⋂ k ∈ F, E k ∈ I) := by
  constructor
  · intro h F hF
    have := h (hF.toFinset.toList.map E) (by simp)
    simpa [restrictWord_eq] using this
  · intro h l hl
    obtain ⟨m, rfl⟩ : l ∈ Set.range (List.map E) := by rw [Set.range_list_map]; exact hl
    simpa [restrictWord_eq] using h {k | k ∈ m} m.finite_toSet

theorem rfutRep_of_image_eq {A : Type} (a : W → A) (J : Issue A) {Rep : Set (Set W)}
    (hRep : Rep ⊆ Set.range (Set.preimage a)) {Γ Γ' : Set W} (h : a '' Γ = a '' Γ') :
    RFutRep Rep {Δ | a '' Δ ∈ J} Γ Γ' := by
  intro l hl
  obtain ⟨m, rfl⟩ : l ∈ Set.range (List.map (Set.preimage a)) := by
    rw [Set.range_list_map]; exact fun E hE => hRep (hl E hE)
  have e : ⋂ E ∈ m.map (Set.preimage a), E = a ⁻¹' ⋂ E ∈ m, E := by ext; simp
  simp only [restrictWord_eq, e, Set.mem_setOf_eq, Set.image_inter_preimage, h]

/-- The outcome cells of `o`. -/
def cells (o : W → O) : Set (Set W) := Set.range fun c => o ⁻¹' {c}

theorem rfutRep_cells_iff (I : Issue W) (o : W → O) (Γ Γ' : Set W) :
    RFutRep (cells o) I Γ Γ' ↔
      (Γ ∈ I ↔ Γ' ∈ I) ∧ ∀ c, (Γ ∩ o ⁻¹' {c} ∈ I ↔ Γ' ∩ o ⁻¹' {c} ∈ I) := by
  refine (rfutRep_range_iff _ I Γ Γ').trans ⟨fun h => ⟨by simpa using h ∅ Set.finite_empty,
    fun c => by simpa using h {c} (Set.finite_singleton c)⟩, fun ⟨h0, hc⟩ F _ => ?_⟩
  obtain rfl | ⟨c, hF⟩ := F.eq_empty_or_nonempty
  · simpa using h0
  obtain h | ⟨w, hw⟩ := (⋂ c ∈ F, o ⁻¹' {c}).eq_empty_or_nonempty
  · simp [h]
  · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hw
    have e : ⋂ c ∈ F, o ⁻¹' {c} = o ⁻¹' {o w} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => (h c hF).trans (hw c hF).symm, fun h d hd => h.trans (hw d hd)⟩
    exact e ▸ hc _

theorem rfutRep_cells_of_joint (q : W → B) (o : W → O) {Γ Γ' : Set W}
    (h : (fun w => (q w, o w)) '' Γ = (fun w => (q w, o w)) '' Γ') :
    RFutRep (cells o) (partIssue q) Γ Γ' := by
  have e : partIssue q = {Δ | (fun w => (q w, o w)) '' Δ ∈ partIssue (Prod.fst : B × O → B)} :=
    Set.ext fun _ => exists_congr fun _ =>
      ⟨by rintro h _ ⟨w, hw, rfl⟩; exact h w hw, fun h w hw => h _ ⟨w, hw, rfl⟩⟩
  rw [e]
  exact rfutRep_of_image_eq _ _ (by rintro _ ⟨c, rfl⟩; exact ⟨Prod.snd ⁻¹' {c}, rfl⟩) h

/-! ### The two marginal images do not suffice -/

/-- `W = Bool × Bool`: first coordinate the answer, second the observation. -/
def Γ₁ : Set (Bool × Bool) := {(false, false), (true, true)}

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

end Cascade.Inquiry.RestrictionFutures
