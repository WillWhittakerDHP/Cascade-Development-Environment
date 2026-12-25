import Inquiry.Resolution
import Organization.Incidence
import Mathlib.Data.Set.Card
import Cascade.Observation
import CascadeMemory.Withdrawal.Core

/-!
# Mention-some issues, the incidence polarity, obstructions and witness size

A response relation `R : M → A → Prop` says which responses are acceptable in which situations.  Its mention-some issue
`mentionSome R` is resolved by the states throughout which some one response is acceptable.

* `up R Γ ⊆ exImg R Γ` for nonempty `Γ` (`up_subset_exImg`), and not for `Γ = ∅` when there is a response
  (`up_empty_not_subset_exImg`).
* An issue is a mention-some issue iff it is downward closed (`exists_mentionSome_iff_down`).  It does not determine
  `up R` (`ObstructionBreaking.Rc_same_issue`, `ObstructionBreaking.upGrows_not_issue_level`).
* `IsObstruction I S`: `S ∉ I` and every proper subset of `S` is in `I`.  A downward-closed issue fails at a finite
  state iff the state contains an obstruction (`not_mem_iff_exists_obstruction`).  Finiteness is needed
  (`finiteSets_no_obstruction`), and so is downward closure, from right to left (`RestrictionFutures.Limits.Ibad`).
* The obstructions of a partition issue with some answer are the pairs with different answers
  (`partIssue_obstruction_iff`); with no situations and no answers, `∅` is one (`partIssue_empty_obstruction`).
* `PairwiseWitnessed I`: every state all of whose pairs resolve, resolves.  Over finitely many situations this holds iff
  `∅ ∈ I` and every obstruction has at most two elements (`ObstructionBreaking.pairwiseWitnessed_iff`).  A partition
  issue has the property iff there is some answer (`partIssue_pairwiseWitnessed_iff`), `mentionSome Pms` has it and is
  no partition issue (`pairwiseWitnessed_not_partition`), and the triangle `Tri` lacks it (`Tri_not_pairwiseWitnessed`).
-/

namespace Cascade.Inquiry.Issues.MentionSome

open _root_.Inquiry.Resolution _root_.Organization.Incidence

/-! ## Bridge and polarity -/

section Bridge

variable {M A : Type} (R : M → A → Prop)

theorem mem_mentionSome_iff_up_nonempty (Γ : Set M) :
    Γ ∈ mentionSome R ↔ (up R Γ).Nonempty :=
  ⟨fun ⟨b, hb⟩ => ⟨b, fun m hm => hb m hm⟩, fun ⟨b, hb⟩ => ⟨b, fun _ hm => hb hm⟩⟩

theorem up_eq_iInter (Γ : Set M) : up R Γ = ⋂ m ∈ Γ, wholesOf R m := by
  ext a
  simp only [up, fib, wholesOf, Set.mem_iInter, Set.mem_setOf_eq, Set.subset_def]

theorem up_antitone {Γ Δ : Set M} (h : Γ ⊆ Δ) : up R Δ ⊆ up R Γ :=
  fun _ ha => h.trans ha

theorem exImg_mono {Γ Δ : Set M} (h : Γ ⊆ Δ) : exImg R Γ ⊆ exImg R Δ :=
  fun _ ⟨m, hm, hr⟩ => ⟨m, h hm, hr⟩

theorem up_subset_exImg {Γ : Set M} (hΓ : Γ.Nonempty) : up R Γ ⊆ exImg R Γ :=
  fun _ ha => let ⟨m, hm⟩ := hΓ; ⟨m, hm, ha hm⟩

theorem up_empty_not_subset_exImg [Nonempty A] : ¬ up R (∅ : Set M) ⊆ exImg R ∅ := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨m, hm, -⟩ := h (show a ∈ up R ∅ from Set.empty_subset _)
  exact hm

theorem empty_mem_mentionSome_iff : (∅ : Set M) ∈ mentionSome R ↔ Nonempty A :=
  ⟨fun ⟨b, _⟩ => ⟨b⟩, fun ⟨b⟩ => ⟨b, fun _ h => h.elim⟩⟩

theorem singleton_mem_mentionSome_iff (w : M) :
    ({w} : Set M) ∈ mentionSome R ↔ ∃ a, R w a :=
  ⟨fun ⟨b, hb⟩ => ⟨b, hb w rfl⟩,
   fun ⟨b, hb⟩ => ⟨b, fun v hv => by rw [Set.mem_singleton_iff.1 hv]; exact hb⟩⟩

theorem pair_mem_mentionSome_iff (x y : M) :
    ({x, y} : Set M) ∈ mentionSome R ↔ ∃ b, R x b ∧ R y b :=
  ⟨fun ⟨b, hb⟩ => ⟨b, hb x (by simp), hb y (by simp)⟩,
   fun ⟨b, hx, hy⟩ => ⟨b, fun w hw => by rcases hw with rfl | rfl; exacts [hx, hy]⟩⟩

theorem mentionSome_down : ∀ s t : Set M, t ⊆ s → s ∈ mentionSome R → t ∈ mentionSome R :=
  fun _ _ h ⟨b, hb⟩ => ⟨b, fun w hw => hb w (h hw)⟩

theorem isIssue_mentionSome_iff :
    IsIssue (mentionSome R) ↔ Nonempty A ∧ ∀ w, ∃ a, R w a :=
  ⟨fun h => ⟨(empty_mem_mentionSome_iff R).1 h.empty_mem,
      fun w => (singleton_mem_mentionSome_iff R w).1 (h.cover w)⟩,
   fun ⟨hA, hw⟩ => ⟨(empty_mem_mentionSome_iff R).2 hA, mentionSome_down R,
      fun w => (singleton_mem_mentionSome_iff R w).2 (hw w)⟩⟩

theorem mentionSome_graph (q : M → A) : mentionSome (fun m a => q m = a) = partIssue q := rfl

theorem exImg_graph (q : M → A) (Γ : Set M) : exImg (fun m a => q m = a) Γ = q '' Γ := by
  ext a; simp [exImg]

theorem graph_up_nonempty_iff_subsingleton (q : M → A) {Γ : Set M} (hΓ : Γ.Nonempty) :
    (up (fun m a => q m = a) Γ).Nonempty ↔ (exImg (fun m a => q m = a) Γ).Subsingleton := by
  constructor
  · rintro ⟨a, ha⟩ _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩
    exact (ha hm).trans (ha hm').symm
  · intro h
    obtain ⟨m, hm⟩ := hΓ
    exact ⟨q m, fun m' hm' => h ⟨m', hm', rfl⟩ ⟨m, hm, rfl⟩⟩

theorem graph_up_nonempty_iff_singleton (q : M → A) {Γ : Set M} (hΓ : Γ.Nonempty) :
    (up (fun m a => q m = a) Γ).Nonempty ↔ ∃ a, exImg (fun m a => q m = a) Γ = {a} := by
  rw [graph_up_nonempty_iff_subsingleton q hΓ]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := hΓ
    exact ⟨q m, h.eq_singleton_of_mem ⟨m, hm, rfl⟩⟩
  · rintro ⟨a, ha⟩; rw [ha]; exact Set.subsingleton_singleton

theorem graph_up_eq_exImg (q : M → A) {Γ : Set M} (hΓ : Γ.Nonempty)
    (h : (up (fun m a => q m = a) Γ).Nonempty) :
    up (fun m a => q m = a) Γ = exImg (fun m a => q m = a) Γ := by
  apply Set.Subset.antisymm (up_subset_exImg _ hΓ)
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨a, ha⟩ := h
  intro m' hm'
  exact (ha hm').trans (ha hm).symm

end Bridge

/-! ## Mention-some issues are the downward-closed ones -/

section Universality

variable {W : Type}

theorem eq_mentionSome_mem (I : Issue W) (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) :
    I = mentionSome (fun (w : W) (s : I) => w ∈ s.1) := by
  ext s
  constructor
  · intro hs; exact ⟨⟨s, hs⟩, fun w hw => hw⟩
  · rintro ⟨⟨b, hb⟩, h⟩; exact hdown b s (fun w hw => h w hw) hb

theorem exists_mentionSome_iff_down (I : Issue W) :
    (∃ (B : Type) (R : W → B → Prop), I = mentionSome R) ↔
      ∀ s t, t ⊆ s → s ∈ I → t ∈ I := by
  constructor
  · rintro ⟨B, R, rfl⟩; exact mentionSome_down R
  · intro h; exact ⟨I, _, eq_mentionSome_mem I h⟩

theorem mentionSome_eq_downClosure_fib {A : Type} (R : W → A → Prop) :
    mentionSome R = {s | ∃ t ∈ Set.range (fib R), s ⊆ t} := by
  ext s
  exact ⟨fun ⟨b, hb⟩ => ⟨fib R b, ⟨b, rfl⟩, fun m hm => hb m hm⟩,
    fun ⟨_, ⟨b, hb⟩, h⟩ => ⟨b, fun m hm => by rw [← hb] at h; exact h hm⟩⟩

end Universality

/-! ## Obstructions -/

section Obstruction

variable {W : Type}

/-- `S` is an **obstruction** of `I`: it does not resolve, but every proper subset does. For `mentionSome R` the
obstructions are the minimal non-faces of the nerve (Dowker complex) of `R`, the empty state and infinite states
included. -/
def IsObstruction (I : Issue W) (S : Set W) : Prop := S ∉ I ∧ ∀ T, T ⊂ S → T ∈ I

theorem isObstruction_iff_isGround (I : Issue W) (S : Set W) :
    IsObstruction I S ↔ Cascade.Withdrawal.IsGround Iᶜ S := by
  simp only [IsObstruction, Cascade.Withdrawal.IsGround, Set.mem_compl_iff, not_not]

theorem isObstruction_iff_minimal (I : Issue W) (S : Set W) : IsObstruction I S ↔ Minimal (· ∉ I) S := by
  simp only [Set.minimal_iff_forall_ssubset, IsObstruction, not_not]

theorem exists_obstruction_of_not_mem {I : Issue W} {Γ : Set W} (hfin : Γ.Finite) (hΓ : Γ ∉ I) :
    ∃ S ⊆ Γ, IsObstruction I S := by
  simpa only [isObstruction_iff_isGround] using Cascade.Withdrawal.exists_ground_of_finite Iᶜ hfin hΓ

theorem not_mem_iff_exists_obstruction {I : Issue W}
    (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) {Γ : Set W} (hfin : Γ.Finite) :
    Γ ∉ I ↔ ∃ S ⊆ Γ, IsObstruction I S :=
  ⟨exists_obstruction_of_not_mem hfin, fun ⟨S, hSΓ, hSI, _⟩ hΓ => hSI (hdown Γ S hSΓ hΓ)⟩

theorem finiteSets_no_obstruction :
    (∀ s t : Set ℕ, t ⊆ s → s ∈ {s : Set ℕ | s.Finite} → t ∈ {s : Set ℕ | s.Finite}) ∧
    (Set.univ : Set ℕ) ∉ {s : Set ℕ | s.Finite} ∧
    ¬ ∃ S, IsObstruction {s : Set ℕ | s.Finite} S := by
  refine ⟨fun s t h hs => Set.Finite.subset hs h, Set.infinite_univ, ?_⟩
  rintro ⟨S, hS, hsub⟩
  have hSi : S.Infinite := hS
  obtain ⟨x, hx⟩ := hSi.nonempty
  have : (S \ {x}).Finite := hsub _ (Set.sdiff_singleton_ssubset.2 hx)
  exact hSi.sdiff (Set.finite_singleton x) this

theorem cells_resolve_iff [Finite W] {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    {ι : Type} (C : ι → Set W) (Γ : Set W) :
    (∀ i, Γ ∩ C i ∈ I) ↔ ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ∃ i, S ⊆ C i := by
  constructor
  · rintro h ⟨S, hSΓ, hS, i, hSi⟩
    exact hS.1 (hdown _ S (Set.subset_inter hSΓ hSi) (h i))
  · intro h i
    by_contra hi
    obtain ⟨S, hS, hob⟩ := exists_obstruction_of_not_mem (Set.toFinite _) hi
    exact h ⟨S, hS.trans Set.inter_subset_left, hob, i, hS.trans Set.inter_subset_right⟩

theorem outcome_cells_resolve_iff [Finite W] {O : Type} {I : Issue W}
    (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (o : W → O) (Γ : Set W) :
    (∀ c, Γ ∩ o ⁻¹' {c} ∈ I) ↔
      ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ∃ c, ∀ w ∈ S, o w = c :=
  cells_resolve_iff hdown (fun c => o ⁻¹' {c}) Γ

theorem partIssue_pair_obstruction {A : Type} (q : W → A) {x y : W} (hxy : q x ≠ q y) :
    IsObstruction (partIssue q) {x, y} := by
  refine ⟨fun ⟨a, ha⟩ => hxy ((ha x (by simp)).trans (ha y (by simp)).symm), fun T hT => ?_⟩
  by_cases hxT : x ∈ T
  · by_cases hyT : y ∈ T
    · exact absurd (Set.insert_subset hxT (Set.singleton_subset_iff.2 hyT)) hT.2
    · refine ⟨q x, fun w hw => ?_⟩
      rcases hT.1 hw with rfl | rfl
      · rfl
      · exact absurd hw hyT
  · refine ⟨q y, fun w hw => ?_⟩
    rcases hT.1 hw with rfl | rfl
    · exact absurd hw hxT
    · rfl

theorem partIssue_obstruction_iff {A : Type} [Nonempty A] (q : W → A) (S : Set W) :
    IsObstruction (partIssue q) S ↔ ∃ x y, q x ≠ q y ∧ S = {x, y} := by
  constructor
  · rintro ⟨hS, hsub⟩
    have : ∃ x ∈ S, ∃ y ∈ S, q x ≠ q y := by
      by_contra hc
      push_neg at hc
      apply hS
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨a, fun _ h => h.elim⟩
      · exact ⟨q x, fun y hy => (hc x hx y hy).symm⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := this
    refine ⟨x, y, hxy, ?_⟩
    have hpair : ({x, y} : Set W) ⊆ S := Set.insert_subset hx (Set.singleton_subset_iff.2 hy)
    by_contra hne
    obtain ⟨a, ha⟩ := hsub _ (hpair.ssubset_of_ne (Ne.symm hne))
    exact hxy ((ha x (by simp)).trans (ha y (by simp)).symm)
  · rintro ⟨x, y, hxy, rfl⟩
    exact partIssue_pair_obstruction q hxy

theorem partIssue_empty_obstruction :
    IsObstruction (partIssue (fun e : Empty => e)) ∅ :=
  ⟨fun ⟨a, _⟩ => a.elim, fun T hT => absurd (Set.empty_subset T) hT.2⟩

theorem resolves_iff_cells_partIssue {A O : Type} [Nonempty A] (q : W → A) (o : W → O)
    (Γ : Set W) :
    Cascade.Observation.Resolves Γ o q ↔ ∀ c, Γ ∩ o ⁻¹' {c} ∈ partIssue q := by
  constructor
  · intro h c
    rcases (Γ ∩ o ⁻¹' {c}).eq_empty_or_nonempty with he | ⟨m, hm, hmc⟩
    · rw [he]; obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨a, fun _ h => h.elim⟩
    · refine ⟨q m, fun m' hm' => h m' hm'.1 m hm ?_⟩
      exact (show o m' = c from hm'.2).trans (show o m = c from hmc).symm
  · intro h m hm m' hm' he
    obtain ⟨a, ha⟩ := h (o m)
    exact (ha m ⟨hm, rfl⟩).trans (ha m' ⟨hm', he.symm⟩).symm

theorem mentionSome_obstruction_iff {M A : Type} (R : M → A → Prop) (S : Set M) :
    IsObstruction (mentionSome R) S ↔
      (⋂ m ∈ S, wholesOf R m) = ∅ ∧ ∀ T, T ⊂ S → (⋂ m ∈ T, wholesOf R m).Nonempty := by
  simp only [IsObstruction, mem_mentionSome_iff_up_nonempty, up_eq_iInter,
    Set.not_nonempty_iff_eq_empty]

end Obstruction

/-! ## Witness size -/

section Witness

variable {W : Type}

/-- Every state all of whose pairs resolve, resolves. For `mentionSome R` with a nonempty response type and a response
for every situation this is the Helly property of the response sets `wholesOf R m`: every subfamily whose members meet
pairwise has a common member. The pairs include `{x, x}`. -/
def PairwiseWitnessed (I : Issue W) : Prop :=
  ∀ Γ : Set W, (∀ x ∈ Γ, ∀ y ∈ Γ, ({x, y} : Set W) ∈ I) → Γ ∈ I

theorem partIssue_pairwiseWitnessed {A : Type} [Nonempty A] (q : W → A) :
    PairwiseWitnessed (partIssue q) := by
  intro Γ h
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨a, fun _ h => h.elim⟩
  · refine ⟨q x, fun y hy => ?_⟩
    obtain ⟨a, ha⟩ := h x hx y hy
    exact (ha y (by simp)).trans (ha x (by simp)).symm

theorem partIssue_pairwiseWitnessed_iff {A : Type} (q : W → A) : PairwiseWitnessed (partIssue q) ↔ Nonempty A :=
  ⟨fun h => (h ∅ fun _ hx => hx.elim).nonempty, fun _ => partIssue_pairwiseWitnessed q⟩

instance : DecidableRel Pms := fun w b => by unfold Pms; infer_instance

theorem isIssue_Pms : IsIssue (mentionSome Pms) :=
  (isIssue_mentionSome_iff Pms).2 ⟨⟨0⟩, by decide⟩

theorem Pms_pairwiseWitnessed : PairwiseWitnessed (mentionSome Pms) := by
  intro Γ h
  by_cases h0 : (0 : Fin 3) ∈ Γ
  · by_cases h2 : (2 : Fin 3) ∈ Γ
    · exfalso
      obtain ⟨b, hb0, hb2⟩ := (pair_mem_mentionSome_iff Pms 0 2).1 (h 0 h0 2 h2)
      revert b; decide
    · refine ⟨0, fun w hw => ?_⟩
      have hw2 : w ≠ 2 := fun e => h2 (e ▸ hw)
      have key : ∀ w : Fin 3, w ≠ 2 → Pms w 0 := by decide
      exact key w hw2
  · refine ⟨1, fun w hw => ?_⟩
    have hw0 : w ≠ 0 := fun e => h0 (e ▸ hw)
    have key : ∀ w : Fin 3, w ≠ 0 → Pms w 1 := by decide
    exact key w hw0

theorem pairwiseWitnessed_not_partition :
    ∃ I : Issue (Fin 3), IsIssue I ∧ PairwiseWitnessed I ∧
      ¬ ∃ (A : Type) (f : Fin 3 → A), I = partIssue f :=
  ⟨_, isIssue_Pms, Pms_pairwiseWitnessed, mentionSome_not_partition⟩

/-- The triangle: `Tri m = {m, m+1}`, i.e. `R(0) = {0,1}`, `R(1) = {1,2}`, `R(2) = {2,0}`. -/
def Tri (m a : Fin 3) : Prop := a = m ∨ a = m + 1

instance : DecidableRel Tri := fun m a => by unfold Tri; infer_instance

theorem Tri_pairs (x y : Fin 3) : ({x, y} : Set (Fin 3)) ∈ mentionSome Tri := by
  rw [pair_mem_mentionSome_iff]; revert x y; decide

theorem Tri_univ_not_mem : (Set.univ : Set (Fin 3)) ∉ mentionSome Tri := by
  rintro ⟨b, hb⟩
  have key : ∀ b : Fin 3, ∃ w, ¬ Tri w b := by decide
  obtain ⟨w, hw⟩ := key b
  exact hw (hb w trivial)

theorem Tri_univ_obstruction :
    IsObstruction (mentionSome Tri) Set.univ ∧ (Set.univ : Set (Fin 3)).ncard = 3 := by
  refine ⟨⟨Tri_univ_not_mem, fun T hT => ?_⟩, by simp [Set.ncard_univ]⟩
  obtain ⟨z, -, hz⟩ := Set.exists_of_ssubset hT
  have key : ∀ z w : Fin 3, w ≠ z → Tri w (z + 2) := by decide
  exact ⟨z + 2, fun w hw => key z w (fun e => hz (e ▸ hw))⟩

theorem isIssue_Tri : IsIssue (mentionSome Tri) :=
  (isIssue_mentionSome_iff Tri).2 ⟨⟨0⟩, fun w => ⟨w, Or.inl rfl⟩⟩

theorem Tri_not_pairwiseWitnessed : ¬ PairwiseWitnessed (mentionSome Tri) :=
  fun h => Tri_univ_not_mem (h _ fun x _ y _ => Tri_pairs x y)

/-- The identity graph on three situations. -/
def Idg (m a : Fin 3) : Prop := m = a

instance : DecidableRel Idg := fun m a => by unfold Idg; infer_instance

end Witness

/-! ## The finite subsets of `ℕ` -/

def finIssue : Issue ℕ := {s | s.Finite}

theorem isIssue_finIssue : IsIssue finIssue :=
  ⟨Set.finite_empty, fun _ _ h hs => Set.Finite.subset hs h, fun w => Set.finite_singleton w⟩

end Cascade.Inquiry.Issues.MentionSome
