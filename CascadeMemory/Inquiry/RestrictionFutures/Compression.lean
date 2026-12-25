import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import Mathlib.Order.UpperLower.Closure

/-!
# Compression of restriction futures

Which situations of a family matter for its restriction future, and which evidence records do.

* Partition issues: an unresolved family is alone in its class, and the resolved families form one class
  (`rfut_partIssue_iff_eq_or_resolved`).
* Adding a new situation `m` keeps the future iff it changes the report of no part of the family (`rfut_insert_iff`);
  for a situation already present this fails (`Limits.AddedSituation.insert_criterion_needs_new`).
* Downward-closed issues: an obstruction-complete family has the future of the union of its obstructions, its *core*
  (`rfut_core`), which lies inside every family with that future (`core_subset_of_rfut`).  In a mention-some issue a
  situation that has an acceptable response and accepts every response acceptable somewhere in the family is redundant
  (`rfut_mentionSome_insert_of_absorbs`).
* For a finitary downward-closed issue a family is alone in its class iff it is its own core and every added situation
  lies in a new obstruction (`rfut_class_singleton_iff`).  The first condition alone does not suffice
  (`triStar_core_not_singleton`), and from left to right `Finitary` cannot be dropped
  (`Limits.Finitary.finitary_needed`).
* Evidence sets `E k` and a downward-closed issue: the finite sets of indices that some non-resolving part satisfies
  together are a complete invariant of the futures under words of the `E k` (`rfutRep_range_iff_agreementSets`).
  Observations with outcomes in different types `O i` are the case `E ⟨i, v⟩ = os i ⁻¹' {v}` over `Σ i, O i`.
* A family of observations with one outcome type is the case over `ι × O` (`famCells_eq_range`).  For a question with
  some possible answer the invariant is the finite parts of the valued agreement records of the pairs with different
  answers (`agreementSets_partIssue_eq_DC`, `rfutRep_famCells_partIssue_iff_DC`).  The records
  without the values are not sufficient (`librarian_counterexample`); the full valued records are sufficient and not
  necessary (`VDC_not_necessary`).
-/

namespace Cascade.Inquiry.RestrictionFutures.Compression

open _root_.Inquiry.Resolution Issues.MentionSome RestrictionFutures
open Cascade.Withdrawal (SameFuture)

/-! ## Partition issues: no compression -/

section

variable {W B : Type}

theorem subset_of_Delta_subset (q : W → B) {Γ Γ' : Set W} (hΓ : Γ ∉ partIssue q)
    (hD : Delta q Γ ⊆ Delta q Γ') : Γ ⊆ Γ' := by
  intro z hz
  have : ∃ x ∈ Γ, q z ≠ q x := by
    by_contra h
    push Not at h
    exact hΓ ⟨q z, fun w hw => (h w hw).symm⟩
  obtain ⟨x, hx, hzx⟩ := this
  exact (hD (show (z, x) ∈ Delta q Γ from ⟨hz, hx, hzx⟩)).1

theorem eq_of_Delta_eq (q : W → B) {Γ Γ' : Set W} (hΓ : Γ ∉ partIssue q)
    (hD : Delta q Γ = Delta q Γ') : Γ = Γ' := by
  have hΓ' : Γ' ∉ partIssue q := fun h =>
    hΓ (((rfut_partIssue_iff q Γ Γ').2 hD).mem_iff.2 h)
  exact Set.Subset.antisymm (subset_of_Delta_subset q hΓ hD.subset)
    (subset_of_Delta_subset q hΓ' hD.symm.subset)

theorem rfut_partIssue_iff_eq_or_resolved (q : W → B) (Γ Γ' : Set W) :
    SameFuture (partIssue q) Γ Γ' ↔ Γ = Γ' ∨ (Γ ∈ partIssue q ∧ Γ' ∈ partIssue q) := by
  constructor
  · intro h
    by_cases hΓ : Γ ∈ partIssue q
    · exact Or.inr ⟨hΓ, h.mem_iff.1 hΓ⟩
    · exact Or.inl (eq_of_Delta_eq q hΓ ((rfut_partIssue_iff q Γ Γ').1 h))
  · rintro (rfl | ⟨h1, h2⟩)
    · exact (Cascade.Withdrawal.sameFuture_equivalence _).refl _
    · rw [rfut_partIssue_iff, ((mem_partIssue_iff_Delta_general q Γ).1 h1).2,
        ((mem_partIssue_iff_Delta_general q Γ').1 h2).2]

theorem partIssue_empty_answers [IsEmpty B] (q : W → B) (Γ : Set W) : Γ ∉ partIssue q :=
  fun ⟨b, _⟩ => isEmptyElim b

end

/-! ## Redundant situations and the obstruction core -/

section

variable {W : Type}

theorem rfut_insert_iff {I : Issue W} {Γ : Set W} {m : W} (hm : m ∉ Γ) :
    SameFuture I Γ (insert m Γ) ↔ ∀ T ⊆ Γ, (T ∈ I ↔ insert m T ∈ I) := by
  constructor
  · intro h T hT
    have h1 : Γ ∩ insert m T = T := by
      ext w
      constructor
      · rintro ⟨hw, rfl | hw'⟩
        · exact absurd hw hm
        · exact hw'
      · intro hw; exact ⟨hT hw, Or.inr hw⟩
    have h2 : insert m Γ ∩ insert m T = insert m T :=
      Set.inter_eq_right.2 (Set.insert_subset_insert hT)
    have := h (insert m T)
    rwa [h1, h2] at this
  · intro h E
    by_cases hmE : m ∈ E
    · rw [Set.insert_inter_of_mem hmE]
      exact h _ Set.inter_subset_left
    · rw [Set.insert_inter_of_notMem hmE]

theorem rfut_mentionSome_insert_of_absorbs {A : Type} (R : W → A → Prop) {Γ : Set W} {m : W}
    (hm0 : ∃ a, R m a) (hm : ∀ a, (∃ w ∈ Γ, R w a) → R m a) :
    SameFuture (mentionSome R) Γ (insert m Γ) := by
  by_cases hmΓ : m ∈ Γ
  · rw [Set.insert_eq_of_mem hmΓ]; exact (Cascade.Withdrawal.sameFuture_equivalence _).refl _
  rw [rfut_insert_iff hmΓ]
  intro T hT
  constructor
  · rintro ⟨a, ha⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · obtain ⟨b, hb⟩ := hm0
      exact ⟨b, fun v hv => by rcases hv with rfl | hv; exacts [hb, hv.elim]⟩
    · exact ⟨a, fun v hv => by
        rcases hv with rfl | hv
        exacts [hm a ⟨w, hT hw, ha w hw⟩, ha v hv]⟩
  · exact mentionSome_down R _ _ (Set.subset_insert m T)

theorem Obs_mono {I : Issue W} {Γ Γ' : Set W} (h : Γ ⊆ Γ') : Obs I Γ ⊆ Obs I Γ' :=
  fun _ hS => ⟨hS.1.trans h, hS.2⟩

theorem obsComplete_mono {I : Issue W} {Γ Γ' : Set W} (hc : ObsComplete I Γ') (h : Γ ⊆ Γ') :
    ObsComplete I Γ :=
  fun T hT hTI => hc T (hT.trans h) hTI

theorem rfut_of_subset_of_Obs {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    {Γ₀ Γ : Set W} (hsub : Γ₀ ⊆ Γ) (hc : ObsComplete I Γ) (hobs : ∀ S ∈ Obs I Γ, S ⊆ Γ₀) :
    SameFuture I Γ₀ Γ := by
  rw [rfut_iff_Obs_eq hdown (obsComplete_mono hc hsub) hc]
  exact Set.Subset.antisymm (Obs_mono hsub) fun S hS => ⟨hobs S hS, hS.2⟩

/-- The obstruction core of `Γ`: the union of the obstructions inside `Γ`. -/
def core (I : Issue W) (Γ : Set W) : Set W := ⋃₀ Obs I Γ

theorem core_subset (I : Issue W) (Γ : Set W) : core I Γ ⊆ Γ :=
  Set.sUnion_subset fun _ hS => hS.1

theorem rfut_core {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) {Γ : Set W}
    (hc : ObsComplete I Γ) : SameFuture I (core I Γ) Γ :=
  rfut_of_subset_of_Obs hdown (core_subset I Γ) hc fun _ hS => Set.subset_sUnion_of_mem hS

theorem core_eq_of_rfut {I : Issue W} {Γ Γ' : Set W} (h : SameFuture I Γ Γ') : core I Γ = core I Γ' := by
  unfold core; rw [Obs_eq_of_rfut h]

theorem core_subset_of_rfut {I : Issue W} {Γ Γ' : Set W} (h : SameFuture I Γ Γ') : core I Γ ⊆ Γ' := by
  rw [core_eq_of_rfut h]; exact core_subset I Γ'

theorem rfut_class_singleton_of {I : Issue W} {Γ : Set W} (hcore : core I Γ = Γ)
    (hext : ∀ w ∉ Γ, ∃ S ∈ Obs I (insert w Γ), w ∈ S) : ∀ Γ', SameFuture I Γ Γ' → Γ' = Γ := by
  intro Γ' h
  have hsub : Γ ⊆ Γ' := by have := core_subset_of_rfut h; rwa [hcore] at this
  refine Set.Subset.antisymm (fun w hw' => ?_) hsub
  by_contra hw
  obtain ⟨S, hS, hwS⟩ := hext w hw
  have hS' : S ∈ Obs I Γ' := ⟨hS.1.trans (Set.insert_subset hw' hsub), hS.2⟩
  rw [← Obs_eq_of_rfut h] at hS'
  exact hw (hS'.1 hwS)

theorem rfut_class_singleton_iff {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (hI : Finitary I) (Γ : Set W) :
    (∀ Γ', SameFuture I Γ Γ' → Γ' = Γ) ↔
      core I Γ = Γ ∧ ∀ w ∉ Γ, ∃ S ∈ Obs I (insert w Γ), w ∈ S := by
  refine ⟨fun h => ⟨h _ ((Cascade.Withdrawal.sameFuture_equivalence I).symm
    (rfut_core hdown (obsComplete_of_finitary hI Γ))), fun w hw => ?_⟩, fun h => rfut_class_singleton_of h.1 h.2⟩
  by_contra hno
  push Not at hno
  have hr : SameFuture I Γ (insert w Γ) :=
    rfut_of_subset_of_Obs hdown (Set.subset_insert w Γ) (obsComplete_of_finitary hI _)
      fun S hS x hx => (hS.1 hx).resolve_left fun e => hno S hS (e ▸ hx)
  exact hw ((h _ hr) ▸ Set.mem_insert w Γ)

end

/-! ### The triangle plus a universally acceptable situation -/

section

/-- Situations `0,1,2` form the triangle (`{0,1}`, `{1,2}`, `{2,0}`); situation `3` accepts every
response. -/
def TriStar (m : Fin 4) (a : Fin 3) : Prop := m = 3 ∨ a.val = m.val ∨ a.val = (m.val + 1) % 3

instance : DecidableRel TriStar := fun m a => by unfold TriStar; infer_instance

def triΓ : Set (Fin 4) := {w | w ≠ 3}

theorem isIssue_TriStar : IsIssue (mentionSome TriStar) :=
  (isIssue_mentionSome_iff TriStar).2 ⟨⟨0⟩, by decide⟩

theorem triΓ_obstruction : IsObstruction (mentionSome TriStar) triΓ := by
  refine ⟨?_, fun T hT => ?_⟩
  · rintro ⟨a, ha⟩
    have key : ∀ a : Fin 3, ∃ w : Fin 4, w ≠ 3 ∧ ¬ TriStar w a := by decide
    obtain ⟨w, hw3, hw⟩ := key a
    exact hw (ha w hw3)
  · obtain ⟨z, hzΓ, hzT⟩ := Set.exists_of_ssubset hT
    have key : ∀ z : Fin 4, z ≠ 3 → ∃ a, ∀ w : Fin 4, w ≠ 3 → w ≠ z → TriStar w a := by decide
    obtain ⟨a, ha⟩ := key z hzΓ
    exact ⟨a, fun w hw => ha w (hT.1 hw) (fun e => hzT (e ▸ hw))⟩

theorem insert_triΓ : insert 3 triΓ = Set.univ := by
  ext w; by_cases h : w = 3 <;> simp [triΓ, h]

theorem triStar_compresses :
    triΓ ∉ mentionSome TriStar ∧ (Set.univ : Set (Fin 4)) ∉ mentionSome TriStar ∧
      triΓ ≠ Set.univ ∧ SameFuture (mentionSome TriStar) triΓ Set.univ := by
  have hr : SameFuture (mentionSome TriStar) triΓ Set.univ := by
    rw [← insert_triΓ]
    exact rfut_mentionSome_insert_of_absorbs TriStar ⟨0, Or.inl rfl⟩ fun _ _ => Or.inl rfl
  refine ⟨triΓ_obstruction.1, fun h => triΓ_obstruction.1 (hr.mem_iff.2 h), fun h => ?_, hr⟩
  have : (3 : Fin 4) ∈ triΓ := h ▸ Set.mem_univ _
  exact this rfl

theorem triStar_core_not_singleton :
    core (mentionSome TriStar) triΓ = triΓ ∧
      ¬ ∀ Γ', SameFuture (mentionSome TriStar) triΓ Γ' → Γ' = triΓ := by
  refine ⟨Set.Subset.antisymm (core_subset _ _) fun w hw =>
    Set.mem_sUnion_of_mem hw ⟨subset_rfl, triΓ_obstruction⟩, fun h => ?_⟩
  exact triStar_compresses.2.2.1 (h _ triStar_compresses.2.2.2).symm

end

/-! ## A family of observations -/

section

variable {W ι O B : Type}

/-- The repertoire of all outcome cells of all observations `os i`. -/
def famCells (os : ι → W → O) : Set (Set W) := {E | ∃ i c, E = os i ⁻¹' {c}}

/-- A joint cell: the situations where each observation `i ∈ J` shows `c i`. -/
def jointCell (os : ι → W → O) (J : Finset ι) (c : ι → O) : Set W := {w | ∀ i ∈ J, os i w = c i}

theorem famCells_unit (o : W → O) : famCells (fun _ : Unit => o) = cells o := by
  ext E
  constructor
  · rintro ⟨_, c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨(), c, rfl⟩

theorem famCells_eq_range (os : ι → W → O) :
    famCells os = Set.range fun p : ι × O => os p.1 ⁻¹' {p.2} := by
  ext E; simp [famCells, eq_comm]

theorem rfutRep_famCells_iff (I : Issue W) (os : ι → W → O) (Γ Γ' : Set W) :
    RFutRep (famCells os) I Γ Γ' ↔ (Γ ∈ I ↔ Γ' ∈ I) ∧
      ∀ (J : Finset ι) (c : ι → O), (Γ ∩ jointCell os J c ∈ I ↔ Γ' ∩ jointCell os J c ∈ I) := by
  classical
  rw [famCells_eq_range, rfutRep_range_iff]
  constructor
  · refine fun h => ⟨by simpa using h ∅ Set.finite_empty, fun J c => ?_⟩
    have e : ⋂ p ∈ (fun i => (i, c i)) '' (J : Set ι), os p.1 ⁻¹' {p.2} = jointCell os J c := by
      ext w; simp [jointCell]
    exact e ▸ h _ (J.finite_toSet.image _)
  · rintro ⟨-, hc⟩ F hF
    obtain h | ⟨w, hw⟩ := (⋂ p ∈ F, os p.1 ⁻¹' {p.2}).eq_empty_or_nonempty
    · simp [h]
    · -- a nonempty intersection of outcome cells is the joint cell of any of its points
      have e : ⋂ p ∈ F, os p.1 ⁻¹' {p.2} = jointCell os (hF.toFinset.image Prod.fst) (os · w) := by
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hw
        ext x
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, jointCell, Finset.mem_image,
          Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        exact ⟨fun h i ⟨p, hp, e⟩ => e ▸ (h p hp).trans (hw p hp).symm,
          fun h p hp => (h _ ⟨p, hp, rfl⟩).trans (hw p hp)⟩
      exact e ▸ hc _ _

theorem notMem_partIssue_iff_pair [Nonempty B] (q : W → B) (S : Set W) :
    S ∉ partIssue q ↔ ∃ x ∈ S, ∃ y ∈ S, q x ≠ q y := by
  constructor
  · intro hS
    by_contra h
    push Not at h
    apply hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨Classical.arbitrary B, fun _ h => h.elim⟩
    · exact ⟨q x, fun y hy => h y hy x hx⟩
  · rintro ⟨x, hx, y, hy, hne⟩ ⟨b, hb⟩
    exact hne ((hb x hx).trans (hb y hy).symm)

/-- The finite sets of evidence indices satisfied throughout some non-resolving part of `Γ`. -/
def agreementSets {κ : Type} (E : κ → Set W) (I : Issue W) (Γ : Set W) : Set (Set κ) :=
  {F | F.Finite ∧ ∃ T ⊆ Γ, T ∉ I ∧ ∀ k ∈ F, T ⊆ E k}

theorem mem_agreementSets_iff {κ : Type} (E : κ → Set W) {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (Γ : Set W) (F : Set κ) : F ∈ agreementSets E I Γ ↔ F.Finite ∧ Γ ∩ ⋂ k ∈ F, E k ∉ I :=
  and_congr_right fun _ => ⟨fun ⟨_, hT, hTI, h⟩ hI => hTI (hdown _ _ (Set.subset_inter hT (Set.subset_iInter₂ h)) hI),
    fun h => ⟨_, Set.inter_subset_left, h, fun _ hk => Set.inter_subset_right.trans (Set.biInter_subset_of_mem hk)⟩⟩

theorem rfutRep_range_iff_agreementSets {κ : Type} (E : κ → Set W) {I : Issue W}
    (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (Γ Γ' : Set W) :
    RFutRep (Set.range E) I Γ Γ' ↔ agreementSets E I Γ = agreementSets E I Γ' := by
  simp only [rfutRep_range_iff, Set.ext_iff (a := agreementSets E I Γ), mem_agreementSets_iff E hdown,
    and_congr_right_iff, not_iff_not]

theorem agreementSets_partIssue [Nonempty B] (q : W → B) {κ : Type} (E : κ → Set W) (Γ : Set W) :
    agreementSets E (partIssue q) Γ =
      {F | F.Finite ∧ ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ ∀ k ∈ F, x ∈ E k ∧ y ∈ E k} := by
  ext F
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨T, hT, hTI, h⟩
    obtain ⟨x, hx, y, hy, hne⟩ := (notMem_partIssue_iff_pair q T).1 hTI
    exact ⟨x, hT hx, y, hT hy, hne, fun k hk => ⟨h k hk hx, h k hk hy⟩⟩
  · rintro ⟨x, hx, y, hy, hne, h⟩
    exact ⟨{x, y}, Set.pair_subset hx hy,
      (notMem_partIssue_iff_pair q _).2 ⟨x, by simp, y, by simp, hne⟩,
      fun k hk => Set.pair_subset (h k hk).1 (h k hk).2⟩

/-- The valued agreement record of a pair: the observations on which `x` and `y` agree, with the
shared value. -/
def agreeGraph (os : ι → W → O) (x y : W) : Set (ι × O) := {p | os p.1 x = p.2 ∧ os p.1 y = p.2}

/-- The valued discernibility catalogue: the agreement records of the pairs of `Γ` with different
answers. -/
def VDC (q : W → B) (os : ι → W → O) (Γ : Set W) : Set (Set (ι × O)) :=
  {G | ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ G = agreeGraph os x y}

/-- The unvalued catalogue: only the set of observations on which the pair agrees. -/
def UVDC (q : W → B) (os : ι → W → O) (Γ : Set W) : Set (Set ι) :=
  {A | ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y ∧ A = {i | os i x = os i y}}

/-- The finite parts of catalogue entries: the downward closure of the valued catalogue in the
finite subsets. -/
def DC (q : W → B) (os : ι → W → O) (Γ : Set W) : Set (Set (ι × O)) :=
  {F | F.Finite ∧ ∃ G ∈ VDC q os Γ, F ⊆ G}

theorem agreementSets_partIssue_eq_DC [Nonempty B] (q : W → B) (os : ι → W → O) (Γ : Set W) :
    agreementSets (fun p : ι × O => os p.1 ⁻¹' {p.2}) (partIssue q) Γ = DC q os Γ := by
  rw [agreementSets_partIssue]
  ext F
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, hne, h⟩
    exact ⟨_, ⟨x, hx, y, hy, hne, rfl⟩, h⟩
  · rintro ⟨_, ⟨x, hx, y, hy, hne, rfl⟩, h⟩
    exact ⟨x, hx, y, hy, hne, h⟩

theorem DC_eq_lowerClosure [Finite ι] (q : W → B) (os : ι → W → O) (Γ : Set W) :
    DC q os Γ = lowerClosure (VDC q os Γ) := by
  ext F
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨_, ⟨x, -, y, -, -, rfl⟩, hF⟩ := h
  exact (Set.finite_range fun i => (i, os i x)).subset fun p hp => ⟨p.1, Prod.ext rfl (hF hp).1⟩

theorem rfutRep_famCells_partIssue_iff_DC [Nonempty B] (q : W → B) (os : ι → W → O)
    (Γ Γ' : Set W) :
    RFutRep (famCells os) (partIssue q) Γ Γ' ↔ DC q os Γ = DC q os Γ' := by
  rw [famCells_eq_range, rfutRep_range_iff_agreementSets _ (partIssue_down q), agreementSets_partIssue_eq_DC,
    agreementSets_partIssue_eq_DC]

end

/-! ### Neither catalogue of full records is a complete invariant -/

section

/-- The situations are `a,b,c,d = 0,1,2,3`; `o = 0` on `a,b`, `o = 1` on `c,d`. -/
def oL : Unit → Fin 4 → Bool := fun _ w => decide (2 ≤ w.val)
/-- `q a = q c = 0`, `q b = q d = 1`. -/
def qL : Fin 4 → Bool := fun w => decide (w.val % 2 = 1)
def ΓL : Set (Fin 4) := {w | w.val < 2}
def ΓL' : Set (Fin 4) := {w | 2 ≤ w.val}

theorem UVDC_eq_univ {W ι O B : Type} (q : W → B) (os : ι → W → O) (Γ : Set W)
    (hall : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ i, os i x = os i y) (hex : ∃ x ∈ Γ, ∃ y ∈ Γ, q x ≠ q y) :
    UVDC q os Γ = {Set.univ} := by
  ext A
  constructor
  · rintro ⟨x, hx, y, hy, -, rfl⟩
    exact Set.eq_univ_of_forall fun i => hall x hx y hy i
  · rintro rfl
    obtain ⟨x, hx, y, hy, hne⟩ := hex
    exact ⟨x, hx, y, hy, hne, (Set.eq_univ_of_forall fun i => hall x hx y hy i).symm⟩

theorem librarian_counterexample :
    UVDC qL oL ΓL = UVDC qL oL ΓL' ∧
      ¬ RFutRep (famCells oL) (partIssue qL) ΓL ΓL' ∧
      ΓL ∩ oL () ⁻¹' {false} ∉ partIssue qL ∧ ΓL' ∩ oL () ⁻¹' {false} ∈ partIssue qL ∧
      VDC qL oL ΓL ≠ VDC qL oL ΓL' := by
  have h1 : ΓL ∩ oL () ⁻¹' {false} ∉ partIssue qL := by
    rw [notMem_partIssue_iff_pair]
    refine ⟨0, ⟨?_, ?_⟩, 1, ⟨?_, ?_⟩, ?_⟩ <;> simp [ΓL, oL, qL]
  have h2 : ΓL' ∩ oL () ⁻¹' {false} ∈ partIssue qL := by
    refine ⟨false, fun w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := hw
    simp only [ΓL', oL, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      decide_eq_false_iff_not] at hw1 hw2
    omega
  have hnr : ¬ RFutRep (famCells oL) (partIssue qL) ΓL ΓL' := by
    intro h
    have := h [oL () ⁻¹' {false}] (by simpa using ⟨(), false, rfl⟩)
    simp only [restrictWord, List.foldl_cons, List.foldl_nil] at this
    exact h1 (this.2 h2)
  refine ⟨?_, hnr, h1, h2, fun h => hnr ?_⟩
  rotate_left
  · rw [rfutRep_famCells_partIssue_iff_DC, DC, h, DC]
  rw [UVDC_eq_univ, UVDC_eq_univ]
  · intro x hx y hy i; simp only [ΓL', oL, Set.mem_ofPred_eq] at hx hy ⊢; simp [hx, hy]
  · exact ⟨2, by simp [ΓL'], 3, by simp [ΓL'], by simp [qL]⟩
  · intro x hx y hy i; simp only [ΓL, oL, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [decide_eq_decide]; omega
  · exact ⟨0, by simp [ΓL], 1, by simp [ΓL], by simp [qL]⟩

/-- Three situations `0,1,2` with `q = [w = 1]`, `o = [w = 2]`. -/
def qV : Fin 3 → Bool := fun w => decide (w = 1)
def oV : Unit → Fin 3 → Bool := fun _ w => decide (w = 2)
def ΓV' : Set (Fin 3) := {w | w ≠ 2}

theorem VDC_not_necessary :
    RFutRep (famCells oV) (partIssue qV) Set.univ ΓV' ∧
      VDC qV oV Set.univ ≠ VDC qV oV ΓV' := by
  have hempty : agreeGraph oV 1 2 = ∅ := by
    ext ⟨i, v⟩; simp only [agreeGraph, oV, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; rw [← h1] at h2; simp at h2
  have hne : (∅ : Set (Unit × Bool)) ∈ VDC qV oV Set.univ :=
    ⟨1, trivial, 2, trivial, by simp [qV], hempty.symm⟩
  have hnot : (∅ : Set (Unit × Bool)) ∉ VDC qV oV ΓV' := by
    rintro ⟨x, hx, y, hy, hq, hG⟩
    have key : ∀ x y : Fin 3, x ≠ 2 → y ≠ 2 → qV x ≠ qV y →
        oV () x = false ∧ oV () y = «false» := by decide
    have hm : ((), false) ∈ agreeGraph oV x y := key x y hx hy hq
    rw [← hG] at hm; exact hm
  refine ⟨?_, fun h => hnot (h ▸ hne)⟩
  rw [rfutRep_famCells_partIssue_iff_DC]
  apply Set.Subset.antisymm
  · rintro F ⟨hF, _, ⟨x, -, y, -, hq, rfl⟩, hFG⟩
    refine ⟨hF, agreeGraph oV 0 1,
      ⟨0, show (0 : Fin 3) ≠ 2 by decide, 1, show (1 : Fin 3) ≠ 2 by decide, by decide, rfl⟩, ?_⟩
    have key : ∀ x y : Fin 3, qV x ≠ qV y → agreeGraph oV x y ⊆ agreeGraph oV 0 1 := by
      intro x y hq ⟨i, v⟩ ⟨h1, h2⟩
      simp only [agreeGraph, Set.mem_ofPred_eq] at h1 h2 ⊢
      revert hq h1 h2; revert i x y v; decide
    exact hFG.trans (key x y hq)
  · rintro F ⟨hF, G, ⟨x, hx, y, hy, hq, rfl⟩, hFG⟩
    exact ⟨hF, _, ⟨x, trivial, y, trivial, hq, rfl⟩, hFG⟩

end

/-! ## Repertoire monotonicity -/

section

variable {W : Type}

theorem rfutRep_mono {Rep₁ Rep₂ : Set (Set W)} (h : Rep₁ ⊆ Rep₂) (I : Issue W) :
    RFutRep Rep₂ I ≤ RFutRep Rep₁ I :=
  fun _ _ hr l hl => hr l fun E hE => h (hl E hE)

theorem rfut_le_rfutRep (Rep : Set (Set W)) (I : Issue W) : SameFuture I ≤ RFutRep Rep I :=
  fun Γ Γ' h => rfutRep_mono (Set.subset_univ Rep) I Γ Γ' ((rfutRep_univ I Γ Γ').2 h)

end

end Cascade.Inquiry.RestrictionFutures.Compression
