import Cascade.Observation
import CascadeMemory.Family.Expansion.ConsequentialRefinement
import Mathlib.Tactic
import Mathlib.Order.UpperLower.Closure
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Minimal

/-!
# What a menu of comparisons determines about a support family

A *rival account* is a family `U : Set X` of retained descriptions (comparisons) that warrant the answer; for
`X = Set C`, retained sets of premises ordered by `⊆`, `U` is upward closed.  Running the comparison `K` on `U` reports
whether `K ∈ U`.  A *menu* is `M : Set X`, a *rival class* `R : Set (Set X)`, a *decision* `d : Set X → D`.

Sections 1–3 are stated over an arbitrary type, preorder or partial order `X` of comparisons, so they apply at
`X = Set C` and at `X = Finset C`.  The results on `Set.range ret` in section 5 apply to the whole-source comparisons
`ret = wholeSource src`, where `lift ret U` is `{T | src ⁻¹' T ∈ U}`.

Settling is `Cascade.Observation.Resolves` for the observation `report M` (`settles_iff_resolves`), and the pairs a
menu leaves confused are those of `Cascade.Family.Expansion.Refinement.Confused` (`confusedPair_iff`).  A menu settles a
decision on two rivals iff they are decided alike whenever they agree on it (`settles_pair_iff`).

Two upper sets agree on a menu closed downward, with finitely many comparisons below each one on it, iff they have the
same minimal members there (`agree_iff_minimal_of_isLowerSet`).  So they agree on deletions of at most `h` premises iff
they have the same minimal destructive sets of size at most `h` (`agree_delMenu_iff_minimal`); without upper sets this
fails (`minimal_criterion_needs_upper`).
-/

namespace Cascade.Support.Comparisons

open Cascade.Observation
open Family.Expansion.Refinement (Confused resolves_pair_iff)

/-! ## 1. Which menus settle a decision -/

section

variable {X D : Type}

/-- `U` and `V` give the same report on every comparison of the menu `M`. -/
def Agree (M U V : Set X) : Prop := ∀ K ∈ M, (K ∈ U ↔ K ∈ V)

/-- The menu `M` settles the decision `d` on the rival class `R`: rivals of `R` that agree on
every comparison of `M` receive the same decision. -/
def Settles (R : Set (Set X)) (M : Set X) (d : Set X → D) : Prop :=
  ∀ U ∈ R, ∀ V ∈ R, Agree M U V → d U = d V

theorem agree_refl (M U : Set X) : Agree M U U := fun _ _ => Iff.rfl

theorem Agree.symm {M U V : Set X} (h : Agree M U V) : Agree M V U :=
  fun K hK => (h K hK).symm

theorem Agree.trans {M U V W : Set X} (h : Agree M U V) (h' : Agree M V W) : Agree M U W :=
  fun K hK => (h K hK).trans (h' K hK)

theorem Agree.mono {M M' U V : Set X} (hM : M' ⊆ M) (h : Agree M U V) : Agree M' U V :=
  fun K hK => h K (hM hK)

theorem agree_union {M M' U V : Set X} : Agree (M ∪ M') U V ↔ Agree M U V ∧ Agree M' U V := by
  constructor
  · intro h
    exact ⟨fun K hK => h K (Or.inl hK), fun K hK => h K (Or.inr hK)⟩
  · rintro ⟨h, h'⟩ K (hK | hK)
    exacts [h K hK, h' K hK]

theorem not_agree_iff {M U V : Set X} : ¬ Agree M U V ↔ ∃ K ∈ M, ¬ (K ∈ U ↔ K ∈ V) := by
  constructor
  · intro h
    by_contra h'
    apply h
    intro K hK
    by_contra hn
    exact h' ⟨K, hK, hn⟩
  · rintro ⟨K, hK, hn⟩ h
    exact hn (h K hK)

theorem settles_iff_separates {R : Set (Set X)} {M : Set X} {d : Set X → D} :
    Settles R M d ↔ ∀ U ∈ R, ∀ V ∈ R, d U ≠ d V → ∃ K ∈ M, ¬ (K ∈ U ↔ K ∈ V) := by
  constructor
  · intro h U hU V hV hd
    exact not_agree_iff.mp (fun ha => hd (h U hU V hV ha))
  · intro h U hU V hV ha
    by_contra hd
    obtain ⟨K, hK, hn⟩ := h U hU V hV hd
    exact hn (ha K hK)

theorem settles_pair_iff {M U V : Set X} {d : Set X → D} :
    Settles {U, V} M d ↔ (Agree M U V → d U = d V) := by
  constructor
  · exact fun h => h U (.inl rfl) V (.inr rfl)
  · rintro h _ (rfl | rfl) _ (rfl | rfl) ha
    exacts [rfl, h ha, (h ha.symm).symm, rfl]

/-- The report of `U` on `M`: for each comparison of the menu, whether it is in `U`. -/
def report (M U : Set X) : M → Prop := fun K => (K : X) ∈ U

theorem report_eq_iff {M U V : Set X} : report M U = report M V ↔ Agree M U V := by
  constructor
  · intro h K hK
    exact Iff.of_eq (congrFun h ⟨K, hK⟩)
  · intro h
    funext K
    exact propext (h K K.2)

theorem settles_iff_resolves {R : Set (Set X)} {M : Set X} {d : Set X → D} :
    Settles R M d ↔ Resolves R (report M) d := by
  constructor
  · intro h U hU V hV he
    exact h U hU V hV (report_eq_iff.mp he)
  · intro h U hU V hV ha
    exact h U hU V hV (report_eq_iff.mpr ha)

/-- A pair of rivals of `R` that the menu `M` leaves confused for `d`. -/
def ConfusedPair (R : Set (Set X)) (M : Set X) (d : Set X → D) (U V : Set X) : Prop :=
  U ∈ R ∧ V ∈ R ∧ Agree M U V ∧ d U ≠ d V

theorem confusedPair_iff {R : Set (Set X)} {M : Set X} {d : Set X → D} {U V : Set X} :
    ConfusedPair R M d U V ↔ Confused R (report M) d U V := by
  unfold ConfusedPair Confused
  rw [report_eq_iff]

theorem report_union_eq_iff {M M' U V : Set X} :
    report (M ∪ M') U = report (M ∪ M') V ↔
      (report M U, report M' U) = (report M V, report M' V) := by
  rw [report_eq_iff, agree_union, Prod.ext_iff, report_eq_iff, report_eq_iff]

theorem settles_union_iff {R : Set (Set X)} {M M' : Set X} {d : Set X → D} :
    Settles R (M ∪ M') d ↔ ∀ U V, ConfusedPair R M d U V → ¬ Agree M' U V := by
  have hjoint : Resolves R (report (M ∪ M')) d ↔
      Resolves R (fun U => (report M U, report M' U)) d := by
    unfold Resolves
    constructor
    · intro h U hU V hV he
      exact h U hU V hV (report_union_eq_iff.mpr he)
    · intro h U hU V hV he
      exact h U hU V hV (report_union_eq_iff.mp he)
  rw [settles_iff_resolves, hjoint, resolves_pair_iff]
  constructor
  · intro h U V hc ha
    exact h U V (confusedPair_iff.mp hc) (report_eq_iff.mpr ha)
  · intro h U V hc he
    exact h U V (confusedPair_iff.mpr hc) (report_eq_iff.mp he)

theorem settles_mem_of_mem {R : Set (Set X)} {M : Set X} {K₀ : X} (hK : K₀ ∈ M) :
    Settles R M (fun U => K₀ ∈ U) :=
  fun _ _ _ _ h => propext (h K₀ hK)

end

/-! ## 2. The upper sets that agree with given results -/

section

variable {X : Type} [Preorder X]

/-! The upward closure of the positive results is Mathlib's `upperClosure P`, the downward closure
of the negative results `lowerClosure N`. -/

/-- `U` agrees with the results: every positive result is in `U`, no negative one is. -/
def Fits (P N U : Set X) : Prop := P ⊆ U ∧ ∀ n ∈ N, n ∉ U

theorem fits_iff {P N U : Set X} (hU : IsUpperSet U) :
    Fits P N U ↔ (upperClosure P : Set X) ⊆ U ∧ U ⊆ (↑(lowerClosure N) : Set X)ᶜ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun T ⟨p, hp, hpT⟩ => hU hpT (h1 hp), fun T hT ⟨n, hn, hTn⟩ => h2 n hn (hU hTn hT)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp => h1 ⟨p, hp, le_rfl⟩, fun n hn hnU => h2 hnU ⟨n, hn, le_rfl⟩⟩

/-- Some upper set agrees with the results. -/
def Consistent (P N : Set X) : Prop := ∃ U, IsUpperSet U ∧ Fits P N U

theorem fits_up {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) : Fits P N ((upperClosure P : Set X)) :=
  ⟨fun p hp => ⟨p, hp, le_rfl⟩, fun n hn ⟨p, hp, hpn⟩ => h p hp n hn hpn⟩

theorem fits_compl_down {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) :
    Fits P N (↑(lowerClosure N) : Set X)ᶜ :=
  ⟨fun p hp ⟨n, hn, hpn⟩ => h p hp n hn hpn, fun n hn hc => hc ⟨n, hn, le_rfl⟩⟩

theorem consistent_iff {P N : Set X} : Consistent P N ↔ ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n := by
  constructor
  · rintro ⟨U, hU, hf⟩ p hp n hn hpn
    exact hf.2 n hn (hU hpn (hf.1 hp))
  · intro h
    exact ⟨(upperClosure P : Set X), (upperClosure P).upper, fits_up h⟩

end

/-! ## 3. Pointwise determination under monotonicity alone -/

section

variable {X : Type}

section Pre
variable [Preorder X]

theorem forall_mem_iff {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) (K₀ : X) :
    (∀ U, IsUpperSet U → Fits P N U → K₀ ∈ U) ↔ ∃ p ∈ P, p ≤ K₀ := by
  constructor
  · intro H
    exact H _ ((upperClosure P).upper) (fits_up h)
  · intro hK U hU hf
    exact ((fits_iff hU).1 hf).1 hK

theorem forall_not_mem_iff {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) (K₀ : X) :
    (∀ U, IsUpperSet U → Fits P N U → K₀ ∉ U) ↔ ∃ n ∈ N, K₀ ≤ n := by
  constructor
  · intro H
    by_contra hc
    exact H _ ((lowerClosure N).lower.compl) (fits_compl_down h) hc
  · intro hK U hU hf hKU
    exact ((fits_iff hU).1 hf).2 hKU hK

/-- `K₀`'s membership is the same in every upper set agreeing with the results. -/
def Determined (P N : Set X) (K₀ : X) : Prop :=
  ∀ U V, IsUpperSet U → IsUpperSet V → Fits P N U → Fits P N V → (K₀ ∈ U ↔ K₀ ∈ V)

theorem determined_iff {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) (K₀ : X) :
    Determined P N K₀ ↔ K₀ ∈ (upperClosure P : Set X) ∪ (lowerClosure N : Set X) := by
  constructor
  · intro H
    have hb := H ((upperClosure P : Set X)) (↑(lowerClosure N) : Set X)ᶜ
      ((upperClosure P).upper) ((lowerClosure N).lower.compl) (fits_up h) (fits_compl_down h)
    by_cases hK : K₀ ∈ (upperClosure P : Set X)
    · exact Or.inl hK
    · right
      by_contra hD
      exact hK (hb.2 hD)
  · rintro (hK | hK) U V hU hV hfU hfV
    · exact iff_of_true ((forall_mem_iff h K₀).2 hK U hU hfU) ((forall_mem_iff h K₀).2 hK V hV hfV)
    · exact iff_of_false ((forall_not_mem_iff h K₀).2 hK U hU hfU)
        ((forall_not_mem_iff h K₀).2 hK V hV hfV)

omit [Preorder X] in
theorem agree_iff_fits {M U V : Set X} : Agree M U V ↔ Fits (M ∩ U) (M \ U) V := by
  constructor
  · intro h
    exact ⟨fun K ⟨hM, hU⟩ => (h K hM).1 hU, fun K ⟨hM, hU⟩ hV => hU ((h K hM).2 hV)⟩
  · intro h K hK
    refine ⟨fun hU => h.1 ⟨hK, hU⟩, fun hV => ?_⟩
    by_contra hU
    exact h.2 K ⟨hK, hU⟩ hV

theorem results_consistent {M U : Set X} (hU : IsUpperSet U) :
    ∀ p ∈ M ∩ U, ∀ n ∈ M \ U, ¬ p ≤ n :=
  consistent_iff.1 ⟨U, hU, agree_iff_fits.1 (agree_refl M U)⟩

theorem settles_upper_mem_iff_determined (M : Set X) (K₀ : X) :
    Settles {U : Set X | IsUpperSet U} M (fun U => K₀ ∈ U) ↔
      ∀ U : Set X, IsUpperSet U → K₀ ∈ (upperClosure (M ∩ U) : Set X) ∪ (lowerClosure (M \ U) : Set X) := by
  constructor
  · intro H U hU
    rw [← determined_iff (results_consistent hU)]
    intro V W hV hW hfV hfW
    exact Iff.of_eq (H V hV W hW ((agree_iff_fits.2 hfV).symm.trans (agree_iff_fits.2 hfW)))
  · intro H U hU V hV hUV
    exact propext ((determined_iff (results_consistent hU) K₀).2 (H U hU) U V hU hV
      (agree_iff_fits.1 (agree_refl M U)) (agree_iff_fits.1 hUV))

end Pre

section Partial
variable [PartialOrder X]

theorem witness_agree (K₀ : X) : Agree {K | K ≠ K₀} {T | K₀ ≤ T} {T | K₀ < T} := by
  intro K hK
  exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hK), le_of_lt⟩

theorem witness_upper (K₀ : X) : IsUpperSet {T | K₀ ≤ T} ∧ IsUpperSet {T | K₀ < T} :=
  ⟨fun _ _ hab ha => le_trans ha hab, fun _ _ hab ha => lt_of_lt_of_le ha hab⟩

theorem settles_upper_mem_iff (M : Set X) (K₀ : X) :
    Settles {U : Set X | IsUpperSet U} M (fun U => K₀ ∈ U) ↔ K₀ ∈ M := by
  rw [settles_upper_mem_iff_determined]
  constructor
  · intro H
    rcases H {T | K₀ < T} (witness_upper K₀).2 with ⟨p, ⟨_, hpU⟩, hpK⟩ | ⟨n, ⟨hnM, hnU⟩, hKn⟩
    · exact absurd (lt_of_lt_of_le hpU hpK) (lt_irrefl _)
    · rcases hKn.lt_or_eq with hlt | heq
      · exact absurd hlt hnU
      · exact heq ▸ hnM
  · intro hK U _
    by_cases h : K₀ ∈ U
    · exact Or.inl ⟨K₀, ⟨hK, h⟩, le_rfl⟩
    · exact Or.inr ⟨K₀, ⟨hK, h⟩, le_rfl⟩

end Partial

end

/-! ## 4. Restricted rivals: an example on `Finset (Fin 3)` -/

section

/-- Comparisons on three premises, as finsets. -/
abbrev F3 := Finset (Fin 3)

/-- `U₁`: every nonempty retained set warrants. -/
def U₁ : Set F3 := {K | K.Nonempty}

/-- `U₂`: a retained set warrants iff it has at least two premises. -/
def U₂ : Set F3 := {K | 2 ≤ K.card}

theorem isUpperSet_U₁ : IsUpperSet U₁ := fun _ _ hab ha => Finset.Nonempty.mono hab ha

theorem isUpperSet_U₂ : IsUpperSet U₂ := fun _ _ hab ha => le_trans ha (Finset.card_le_card hab)

theorem empty_not_mem_U : (∅ : F3) ∉ U₁ ∧ (∅ : F3) ∉ U₂ := by
  simp [U₁, U₂]

theorem pair_mem_U : ∀ K : F3, K.card = 2 → K ∈ U₁ ∧ K ∈ U₂ := by
  intro K hK
  exact ⟨Finset.card_pos.1 (by omega), show 2 ≤ K.card by omega⟩

theorem differ_at_zero : ({0} : F3) ∈ U₁ ∧ ({0} : F3) ∉ U₂ := by
  simp [U₁, U₂]

theorem U₁_ne_U₂ : U₁ ≠ U₂ := fun h => differ_at_zero.2 (h ▸ differ_at_zero.1)

/-- `R₈`: upper families on three premises omitting `∅` and containing all three pairs. -/
def R₈ : Set (Set F3) := {U | IsUpperSet U ∧ (∅ : F3) ∉ U ∧ ∀ K : F3, K.card = 2 → K ∈ U}

/-- The member of `R₈` with singleton bits `S`. -/
def fam (S : F3) : Set F3 := {K | 2 ≤ K.card ∨ (K.Nonempty ∧ K ⊆ S)}

open Classical in
/-- The singleton bits of a family. -/
noncomputable def bits (U : Set F3) : F3 := Finset.univ.filter (fun i => ({i} : F3) ∈ U)

theorem mem_bits {U : Set F3} {i : Fin 3} : i ∈ bits U ↔ ({i} : F3) ∈ U := by
  simp [bits]

theorem singleton_mem_fam {S : F3} {i : Fin 3} : ({i} : F3) ∈ Comparisons.fam S ↔ i ∈ S := by
  simp [Comparisons.fam]

theorem fam_mem (S : F3) : Comparisons.fam S ∈ R₈ := by
  refine ⟨?_, by simp [Comparisons.fam], fun K hK => Or.inl (by omega)⟩
  intro a b hab ha
  rcases ha with h | ⟨hne, hS⟩
  · exact Or.inl (h.trans (Finset.card_le_card hab))
  · by_cases hb : b ⊆ S
    · exact Or.inr ⟨hne.mono hab, hb⟩
    · left
      have hlt : a ⊂ b := ⟨hab, fun h => hb (h.trans hS)⟩
      have h1 := Finset.card_lt_card hlt
      have h2 := Finset.card_pos.2 hne
      omega

theorem bits_fam (S : F3) : bits (Comparisons.fam S) = S := by
  ext i
  rw [mem_bits, singleton_mem_fam]

theorem shape (K : F3) : K = ∅ ∨ (∃ i, K = {i}) ∨ ∃ P ⊆ K, P.card = 2 := by
  rcases Nat.lt_or_ge K.card 2 with h | h
  · rcases Nat.lt_or_ge K.card 1 with h' | h'
    · exact Or.inl (Finset.card_eq_zero.1 (by omega))
    · exact Or.inr (Or.inl (Finset.card_eq_one.1 (by omega)))
  · exact Or.inr (Or.inr (Finset.exists_subset_card_eq h))

theorem fam_bits {U : Set F3} (hU : U ∈ R₈) : Comparisons.fam (bits U) = U := by
  ext K
  rcases shape K with rfl | ⟨i, rfl⟩ | ⟨P, hPK, hP⟩
  · exact iff_of_false (by simp [Comparisons.fam]) hU.2.1
  · rw [singleton_mem_fam, mem_bits]
  · exact iff_of_true (Or.inl (hP ▸ Finset.card_le_card hPK)) (hU.1 hPK (hU.2.2 P hP))

/-- `R₈` is in bijection with the subsets of the singletons (singleton bits). -/
noncomputable def equivR₈ : R₈ ≃ F3 where
  toFun U := bits U.1
  invFun S := ⟨Comparisons.fam S, fam_mem S⟩
  left_inv U := Subtype.ext (fam_bits U.2)
  right_inv S := bits_fam S

theorem card_R₈ : Nat.card R₈ = 8 := by
  rw [Nat.card_congr equivR₈]
  simp [Nat.card_eq_fintype_card, Fintype.card_finset]

theorem U₁_mem_R₈ : U₁ ∈ R₈ :=
  ⟨isUpperSet_U₁, empty_not_mem_U.1, fun K hK => (pair_mem_U K hK).1⟩

theorem U₂_mem_R₈ : U₂ ∈ R₈ :=
  ⟨isUpperSet_U₂, empty_not_mem_U.2, fun K hK => (pair_mem_U K hK).2⟩

theorem not_settles_R₈_id : ¬ Settles R₈ {{0}} id := by
  intro h
  have he : Comparisons.fam {0} = Comparisons.fam {0, 1} := by
    apply h _ (fam_mem _) _ (fam_mem _)
    intro K hK
    rw [Set.mem_singleton_iff.1 hK, singleton_mem_fam, singleton_mem_fam]
    decide
  have := congrArg bits he
  rw [bits_fam, bits_fam] at this
  exact absurd this (by decide)

end

/-! ## 5. Whole-source comparisons -/

section

variable {X T D : Type}

/-- Pull a rival family back along a way `ret : T → X` of naming comparisons (for whole-source
comparisons `ret = (src ⁻¹' ·)`, and `lift ret U = Û = {T | src ⁻¹' T ∈ U}`). -/
def lift (ret : T → X) (U : Set X) : Set T := ret ⁻¹' U

theorem agree_range_iff {ret : T → X} {U V : Set X} :
    Agree (Set.range ret) U V ↔ lift ret U = lift ret V := by
  constructor
  · intro h
    ext t
    exact h (ret t) ⟨t, rfl⟩
  · rintro h K ⟨t, rfl⟩
    exact Set.ext_iff.1 h t

theorem isUpperSet_lift [Preorder T] [Preorder X] {ret : T → X} (hm : Monotone ret)
    {U : Set X} (hU : IsUpperSet U) : IsUpperSet (lift ret U) :=
  fun _ _ hab ha => hU (hm hab) ha

theorem settles_range_iff_resolves {ret : T → X} {R : Set (Set X)} {d : Set X → D} :
    Settles R (Set.range ret) d ↔ Resolves R (lift ret) d := by
  constructor
  · intro h U hU V hV he
    exact h U hU V hV (agree_range_iff.2 he)
  · intro h U hU V hV ha
    exact h U hU V hV (agree_range_iff.1 ha)

theorem settles_range_iff_factors [Nonempty D] {ret : T → X} {R : Set (Set X)} {d : Set X → D} :
    Settles R (Set.range ret) d ↔ ∃ g : Set T → D, ∀ U ∈ R, d U = g (lift ret U) := by
  rw [settles_range_iff_resolves, resolves_iff_factor]

variable {C S : Type}

/-- Whole-source comparison: retain exactly the premises whose source lies in `T`. -/
def wholeSource (src : C → S) (T : Set S) : Set C := src ⁻¹' T

theorem wholeSource_monotone (src : C → S) : Monotone (wholeSource src) :=
  fun _ _ h => Set.preimage_mono h

/-! ### Example on three premises: `src 0 = A`, `src 1 = src 2 = B` (sources `Fin 2`, `A = 0`, `B = 1`).
Finset form: the whole-source comparison of `T : Finset (Fin 2)` retains `{c | srcEx c ∈ T}`. -/

def srcEx : Fin 3 → Fin 2 := ![0, 1, 1]

def retEx (T : Finset (Fin 2)) : F3 := Finset.univ.filter (fun c => srcEx c ∈ T)

theorem retEx_A : retEx {0} = {0} := by decide

theorem not_agree_wholeSourceEx : ¬ Agree (Set.range retEx) U₁ U₂ := fun h =>
  differ_at_zero.2 ((h {0} ⟨{0}, retEx_A⟩).1 differ_at_zero.1)

end

/-! ## 6. Minimal members, and bounded deletion menus on finite premise sets -/

theorem agree_iff_minimal_of_isLowerSet {X : Type} [PartialOrder X] {M U V : Set X} (hM : IsLowerSet M)
    (hf : ∀ K ∈ M, (Set.Iic K).Finite) (hU : IsUpperSet U) (hV : IsUpperSet V) :
    Agree M U V ↔ ∀ K ∈ M, (Minimal (· ∈ U) K ↔ Minimal (· ∈ V) K) := by
  have h1 {U V : Set X} (h : Agree M U V) {K : X} (hK : K ∈ M) (hm : Minimal (· ∈ U) K) : Minimal (· ∈ V) K :=
    ⟨(h K hK).1 hm.1, fun L hL hle => hm.2 ((h L (hM hle hK)).2 hL) hle⟩
  have h2 {U V : Set X} (hV : IsUpperSet V) (h : ∀ K ∈ M, Minimal (· ∈ U) K → Minimal (· ∈ V) K) {K : X} (hK : K ∈ M)
      (hKU : K ∈ U) : K ∈ V := by
    obtain ⟨L, hle, hL⟩ := ((hf K hK).inter_of_left U).exists_le_minimal ⟨le_rfl, hKU⟩
    exact hV hle (h L (hM hle hK) ⟨hL.1.2, fun J hJ hJL => hL.2 ⟨hJL.trans hle, hJ⟩ hJL⟩).1
  exact ⟨fun h K hK => ⟨h1 h hK, h1 h.symm hK⟩,
    fun h K hK => ⟨h2 hV (fun K hK => (h K hK).1) hK, h2 hU (fun K hK => (h K hK).2) hK⟩⟩

section

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Deletions of at most `h` premises. -/
def delMenu (h : ℕ) : Set (Finset C) := {K | Kᶜ.card ≤ h}

/-- Deleting `Y` leaves a set outside `U`.  The full set need not be in `U`. -/
def Destructive (U : Set (Finset C)) (Y : Finset C) : Prop := Yᶜ ∉ U

theorem destructive_mono {U : Set (Finset C)} (hU : IsUpperSet U) {Y Y' : Finset C}
    (hYY : Y ⊆ Y') (hY : Destructive U Y) : Destructive U Y' :=
  fun hY' => hY (hU (compl_le_compl hYY) hY')

theorem agree_delMenu_iff {h : ℕ} {U V : Set (Finset C)} :
    Agree (delMenu h) U V ↔
      ∀ Y : Finset C, Y.card ≤ h → (Destructive U Y ↔ Destructive V Y) := by
  constructor
  · intro H Y hY
    have hm : Yᶜ ∈ (delMenu h : Set (Finset C)) := by
      show Yᶜᶜ.card ≤ h
      rw [compl_compl]; exact hY
    exact not_congr (H Yᶜ hm)
  · intro H K hK
    have := H Kᶜ hK
    unfold Destructive at this
    rw [compl_compl] at this
    exact not_iff_not.1 this

theorem agree_delMenu_iff_minimal {h : ℕ} {U V : Set (Finset C)}
    (hU : IsUpperSet U) (hV : IsUpperSet V) :
    Agree (delMenu h) U V ↔
      ∀ Y : Finset C, Y.card ≤ h → (Minimal (Destructive U) Y ↔ Minimal (Destructive V) Y) :=
  agree_delMenu_iff.trans <| agree_iff_minimal_of_isLowerSet (M := {Y : Finset C | Y.card ≤ h})
    (U := {Y : Finset C | Destructive U Y}) (V := {Y : Finset C | Destructive V Y})
    (fun _ _ hle hY => (Finset.card_le_card hle).trans hY) (fun _ _ => Set.toFinite _)
    (fun _ _ => destructive_mono hU) (fun _ _ => destructive_mono hV)

theorem agree_delMenu_one : Agree (delMenu 1) U₁ U₂ := by
  intro K hK
  show K.Nonempty ↔ 2 ≤ K.card
  have hK' : Kᶜ.card ≤ 1 := hK
  rw [Finset.card_compl, Fintype.card_fin] at hK'
  exact ⟨fun _ => by omega, fun _ => Finset.card_pos.1 (by omega)⟩

theorem not_settles_delMenu_one_id : ¬ Settles ({U₁, U₂} : Set (Set F3)) (delMenu 1) id :=
  fun h => U₁_ne_U₂ (settles_pair_iff.1 h agree_delMenu_one)

theorem pair_deletion_differs :
    ¬ Destructive U₁ ({1, 2} : F3) ∧ Destructive U₂ ({1, 2} : F3) := by
  have h : ({1, 2}ᶜ : F3) = {0} := by decide
  unfold Destructive U₁ U₂
  simp [h]

omit [Fintype C] [DecidableEq C] in
theorem minimal_iff_of_empty {P : Finset C → Prop} (h0 : P ∅) (Y : Finset C) :
    Minimal P Y ↔ Y = ∅ :=
  ⟨fun hm => Finset.subset_empty.1 (hm.2 h0 (Finset.empty_subset _)),
    fun hY => hY ▸ ⟨h0, fun y _ _ => Finset.empty_subset y⟩⟩

theorem minimal_criterion_needs_upper :
    ∃ U V : Set (Finset (Fin 2)), ¬ Agree (delMenu 1) U V ∧
      ∀ Y : Finset (Fin 2), Y.card ≤ 1 →
        (Minimal (Destructive U) Y ↔ Minimal (Destructive V) Y) := by
  refine ⟨{K | K = {1}}, ∅, ?_, ?_⟩
  · intro h
    have hm : ({1} : Finset (Fin 2)) ∈ (delMenu 1 : Set (Finset (Fin 2))) :=
      show ({1}ᶜ : Finset (Fin 2)).card ≤ 1 by decide
    exact Set.notMem_empty _ ((h {1} hm).1 rfl)
  · intro Y _
    have hU0 : Destructive {K : Finset (Fin 2) | K = {1}} ∅ :=
      show ¬ ((∅ : Finset (Fin 2))ᶜ = {1}) by decide
    have hV0 : Destructive (∅ : Set (Finset (Fin 2))) ∅ := Set.notMem_empty _
    rw [minimal_iff_of_empty hU0, minimal_iff_of_empty hV0]

end

/-! ## 7. Whole-source comparisons and deletions of single premises

Sources as in section 5: `srcEx = ![0, 1, 1]`.  Deleting source `B` is the pair deletion `{1, 2}`
(`retEx_A_is_pair_deletion`), so deletions of at most two premises separate `U₁` and `U₂`
(`not_agree_delMenu_two_U₁U₂`).  `Ua` and `Ub` agree on every whole-source comparison (`agree_wholeSource_UaUb`) and
differ on a single deletion (`not_agree_delMenu_one_UaUb`). -/

section

/-- `Ua`: the answer is warranted exactly when premises 0 and 1 are both retained. -/
def Ua : Set F3 := {K | ({0, 1} : F3) ⊆ K}

/-- `Ub`: the answer is warranted exactly when premises 0 and 2 are both retained. -/
def Ub : Set F3 := {K | ({0, 2} : F3) ⊆ K}

theorem isUpperSet_Ua : IsUpperSet Ua := fun _ _ hab ha => Finset.Subset.trans ha hab

theorem isUpperSet_Ub : IsUpperSet Ub := fun _ _ hab ha => Finset.Subset.trans ha hab

theorem retEx_pair_iff : ∀ T : Finset (Fin 2),
    (({0, 1} : F3) ⊆ retEx T ↔ ({0, 2} : F3) ⊆ retEx T) := by
  decide

theorem agree_wholeSource_UaUb : Agree (Set.range retEx) Ua Ub := by
  rintro K ⟨T, rfl⟩
  exact retEx_pair_iff T

theorem survives_two : ({0, 1} : F3) ∈ Ua ∧ ({0, 1} : F3) ∉ Ub := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  show ¬ ({0, 2} : F3) ⊆ {0, 1}
  decide

theorem not_settles_wholeSource_survives :
    ¬ Settles ({Ua, Ub} : Set (Set F3)) (Set.range retEx) (fun U => ({0, 1} : F3) ∈ U) := fun h =>
  survives_two.2 (Eq.mp (settles_pair_iff.1 h agree_wholeSource_UaUb) survives_two.1)

theorem not_agree_delMenu_one_UaUb : ¬ Agree (delMenu 1) Ua Ub := by
  intro h
  have hm : ({0, 1} : F3) ∈ (delMenu 1 : Set F3) :=
    show ({0, 1}ᶜ : F3).card ≤ 1 by decide
  exact survives_two.2 ((h _ hm).1 survives_two.1)

theorem retEx_A_is_pair_deletion : retEx {0} = ({1, 2}ᶜ : F3) := by decide

theorem not_agree_delMenu_two_U₁U₂ : ¬ Agree (delMenu 2) U₁ U₂ := by
  intro h
  have hm : ({0} : F3) ∈ (delMenu 2 : Set F3) := show ({0}ᶜ : F3).card ≤ 2 by decide
  exact differ_at_zero.2 ((h _ hm).1 differ_at_zero.1)

end

end Cascade.Support.Comparisons
