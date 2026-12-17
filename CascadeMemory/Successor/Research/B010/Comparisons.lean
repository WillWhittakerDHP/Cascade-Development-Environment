import Cascade.Observation
import Mathlib.Tactic
import Mathlib.Order.UpperLower.Closure
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Minimal

/-!
# B010 — what a menu of comparisons determines about a support family

Research Lean (not adopted), commission B010, participant formalizer-1.

A *rival account* is a family `U : Set X` of retained descriptions (comparisons) that warrant the
answer; in the target reading `X = Set C` (retained sets of premises, ordered by `⊆`) and `U` is
upward closed.  Running the comparison `K` on `U` reports whether `K ∈ U`.  A *menu* is
`M : Set X`, a *rival class* `R : Set (Set X)`, a *decision* `d : Set X → D`.

Sections 1–3 are stated over an arbitrary type / preorder / partial order `X` of comparisons, so
they apply verbatim at `X = Set C` (where `≤` is `⊆`) and at `X = Finset C` (used for the finite
examples, where `decide` is available).

Reuse: `Research/B003/Refinement.lean` and `Research/B005/*.lean` are not present on the base
(`main`) of this workspace, so they are not importable.  B003's completion lemma is restated
minimally below (`Confused`, `resolves_pair_iff`, same statement and proof as
`B003.Refinement.resolves_pair_iff` at exp:93b31b5c), over the adopted
`Cascade.Observation.Resolves`.
-/

namespace B010.Comparisons

open Cascade.Observation

/-! ## 1. Decision-relative sufficiency (T1) -/

section T1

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

/-- **T1.** A menu settles a decision on `R` iff every pair of rivals in `R` with different
decisions is separated by some comparison of the menu. -/
theorem settles_iff_separates {R : Set (Set X)} {M : Set X} {d : Set X → D} :
    Settles R M d ↔ ∀ U ∈ R, ∀ V ∈ R, d U ≠ d V → ∃ K ∈ M, ¬ (K ∈ U ↔ K ∈ V) := by
  constructor
  · intro h U hU V hV hd
    exact not_agree_iff.mp (fun ha => hd (h U hU V hV ha))
  · intro h U hU V hV ha
    by_contra hd
    obtain ⟨K, hK, hn⟩ := h U hU V hV hd
    exact hn (ha K hK)

/-- The observation "run every comparison of `M`": the report of `U` on `M`. -/
def report (M U : Set X) : M → Prop := fun K => (K : X) ∈ U

theorem report_eq_iff {M U V : Set X} : report M U = report M V ↔ Agree M U V := by
  constructor
  · intro h K hK
    exact Iff.of_eq (congrFun h ⟨K, hK⟩)
  · intro h
    funext K
    exact propext (h K K.2)

/-- **Bridge to the adopted vocabulary.** `Settles R M d` is the adopted
`Cascade.Observation.Resolves` with situations `R`, observation `report M`, question `d`. -/
theorem settles_iff_resolves {R : Set (Set X)} {M : Set X} {d : Set X → D} :
    Settles R M d ↔ Resolves R (report M) d := by
  constructor
  · intro h U hU V hV he
    exact h U hU V hV (report_eq_iff.mp he)
  · intro h U hU V hV ha
    exact h U hU V hV (report_eq_iff.mpr ha)

/-- Minimal restatement of `B003.Refinement.Confused` (not importable on this base). -/
def Confused {α β γ : Type} (Γ : Set α) (s : α → β) (q : α → γ) (x y : α) : Prop :=
  x ∈ Γ ∧ y ∈ Γ ∧ s x = s y ∧ q x ≠ q y

/-- Minimal restatement of `B003.Refinement.resolves_pair_iff` (same statement and proof):
adding `o` to `s` resolves `q` iff `o` separates every pair that `s` leaves confused. -/
theorem resolves_pair_iff {α β γ ε : Type} {Γ : Set α} {s : α → β} {o : α → ε} {q : α → γ} :
    Resolves Γ (fun m => (s m, o m)) q ↔ ∀ x y, Confused Γ s q x y → o x ≠ o y := by
  constructor
  · rintro h x y ⟨hx, hy, hs, hq⟩ ho
    exact hq (h x hx y hy (Prod.ext hs ho))
  · intro h x hx y hy he
    by_contra hq
    exact h x y ⟨hx, hy, congrArg Prod.fst he, hq⟩ (congrArg Prod.snd he)

/-- A pair of rivals of `R` that the menu `M` leaves confused for `d`. -/
def ConfusedPair (R : Set (Set X)) (M : Set X) (d : Set X → D) (U V : Set X) : Prop :=
  U ∈ R ∧ V ∈ R ∧ Agree M U V ∧ d U ≠ d V

theorem confusedPair_iff {R : Set (Set X)} {M : Set X} {d : Set X → D} {U V : Set X} :
    ConfusedPair R M d U V ↔ Confused R (report M) d U V := by
  unfold ConfusedPair Confused
  rw [report_eq_iff]

/-- The joint observation `(report M, report M')` has the same kernel as `report (M ∪ M')`. -/
theorem report_union_eq_iff {M M' U V : Set X} :
    report (M ∪ M') U = report (M ∪ M') V ↔
      (report M U, report M' U) = (report M V, report M' V) := by
  rw [report_eq_iff, agree_union, Prod.ext_iff, report_eq_iff, report_eq_iff]

/-- **T1, completion form**, derived from the (restated) B003 completion lemma with situations
`R`, `s = report M`, `o = report M'`, `q = d`: the enlarged menu `M ∪ M'` settles `d` on `R` iff
`M'` separates every pair of `R` that `M` leaves confused. -/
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

/-- Any menu containing `K₀` settles the decision "`K₀ ∈ U`", on any rival class. -/
theorem settles_mem_of_mem {R : Set (Set X)} {M : Set X} {K₀ : X} (hK : K₀ ∈ M) :
    Settles R M (fun U => K₀ ∈ U) :=
  fun _ _ _ _ h => propext (h K₀ hK)

end T1

/-! ## 2. What consistent test results allow (T2) -/

section T2

variable {X : Type} [Preorder X]

/-- The upward closure of the positive results (`= upperClosure P`, see `up_eq_upperClosure`). -/
def Up (P : Set X) : Set X := {T | ∃ p ∈ P, p ≤ T}

/-- The downward closure of the negative results (`= lowerClosure N`). -/
def Down (N : Set X) : Set X := {T | ∃ n ∈ N, T ≤ n}

theorem up_eq_upperClosure (P : Set X) : Up P = (upperClosure P : Set X) := by
  ext T; simp [Up, mem_upperClosure]

theorem down_eq_lowerClosure (N : Set X) : Down N = (lowerClosure N : Set X) := by
  ext T; simp [Down, mem_lowerClosure]

/-- `U` agrees with the results: every positive result is in `U`, no negative one is. -/
def Fits (P N U : Set X) : Prop := P ⊆ U ∧ ∀ n ∈ N, n ∉ U

theorem isUpperSet_up (P : Set X) : IsUpperSet (Up P) :=
  fun _ _ hab ⟨p, hp, hpa⟩ => ⟨p, hp, hpa.trans hab⟩

theorem isUpperSet_compl_down (N : Set X) : IsUpperSet (Down N)ᶜ :=
  fun _ _ hab ha ⟨n, hn, hbn⟩ => ha ⟨n, hn, hab.trans hbn⟩

/-- **T2 (bounds).** An upper set agrees with the results iff it lies between
`Up P` (= `upperClosure P`) and the complement of `Down N` (= `lowerClosure N`). -/
theorem fits_iff {P N U : Set X} (hU : IsUpperSet U) :
    Fits P N U ↔ Up P ⊆ U ∧ U ⊆ (Down N)ᶜ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun T ⟨p, hp, hpT⟩ => hU hpT (h1 hp), fun T hT ⟨n, hn, hTn⟩ => h2 n hn (hU hTn hT)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp => h1 ⟨p, hp, le_rfl⟩, fun n hn hnU => h2 hnU ⟨n, hn, le_rfl⟩⟩

/-- Some upper set agrees with the results. -/
def Consistent (P N : Set X) : Prop := ∃ U, IsUpperSet U ∧ Fits P N U

theorem fits_up {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) : Fits P N (Up P) :=
  ⟨fun p hp => ⟨p, hp, le_rfl⟩, fun n hn ⟨p, hp, hpn⟩ => h p hp n hn hpn⟩

theorem fits_compl_down {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) :
    Fits P N (Down N)ᶜ :=
  ⟨fun p hp ⟨n, hn, hpn⟩ => h p hp n hn hpn, fun n hn hc => hc ⟨n, hn, le_rfl⟩⟩

/-- **T2 (consistency).** The results are consistent with some upper set iff no positive result
lies below a negative one. -/
theorem consistent_iff {P N : Set X} : Consistent P N ↔ ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n := by
  constructor
  · rintro ⟨U, hU, hf⟩ p hp n hn hpn
    exact hf.2 n hn (hU hpn (hf.1 hp))
  · intro h
    exact ⟨Up P, isUpperSet_up P, fits_up h⟩

end T2

/-! ## 3. Pointwise determination under monotonicity alone (T3) -/

section T3

variable {X : Type}

section Pre
variable [Preorder X]

/-- **T3 (in).** With consistent results, every agreeing upper set contains `K₀` iff some
positive result lies below `K₀`. -/
theorem forall_mem_iff {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) (K₀ : X) :
    (∀ U, IsUpperSet U → Fits P N U → K₀ ∈ U) ↔ ∃ p ∈ P, p ≤ K₀ := by
  constructor
  · intro H
    exact H _ (isUpperSet_up P) (fits_up h)
  · intro hK U hU hf
    exact ((fits_iff hU).1 hf).1 hK

/-- **T3 (out).** With consistent results, every agreeing upper set omits `K₀` iff `K₀` lies
below some negative result. -/
theorem forall_not_mem_iff {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) (K₀ : X) :
    (∀ U, IsUpperSet U → Fits P N U → K₀ ∉ U) ↔ ∃ n ∈ N, K₀ ≤ n := by
  constructor
  · intro H
    by_contra hc
    exact H _ (isUpperSet_compl_down N) (fits_compl_down h) hc
  · intro hK U hU hf hKU
    exact ((fits_iff hU).1 hf).2 hKU hK

/-- `K₀`'s membership is the same in every upper set agreeing with the results. -/
def Determined (P N : Set X) (K₀ : X) : Prop :=
  ∀ U V, IsUpperSet U → IsUpperSet V → Fits P N U → Fits P N V → (K₀ ∈ U ↔ K₀ ∈ V)

/-- **T3 (determination).** With consistent results, `K₀`'s membership is determined iff
`K₀ ∈ ↑P ∪ ↓N`.  (Without consistency `Determined` holds vacuously for every `K₀`.) -/
theorem determined_iff {P N : Set X} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ≤ n) (K₀ : X) :
    Determined P N K₀ ↔ K₀ ∈ Up P ∪ Down N := by
  constructor
  · intro H
    have hb := H (Up P) (Down N)ᶜ (isUpperSet_up P) (isUpperSet_compl_down N)
      (fits_up h) (fits_compl_down h)
    by_cases hK : K₀ ∈ Up P
    · exact Or.inl hK
    · right
      by_contra hD
      exact hK (hb.2 hD)
  · rintro (hK | hK) U V hU hV hfU hfV
    · exact iff_of_true ((forall_mem_iff h K₀).2 hK U hU hfU) ((forall_mem_iff h K₀).2 hK V hV hfV)
    · exact iff_of_false ((forall_not_mem_iff h K₀).2 hK U hU hfU)
        ((forall_not_mem_iff h K₀).2 hK V hV hfV)

omit [Preorder X] in
/-- Running the menu `M` on `U` yields positives `M ∩ U` and negatives `M \ U`; `V` agrees with `U`
on `M` iff `V` fits these results. -/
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

/-- Over all upper sets, `M` settles "`K₀ ∈ U`" iff, for every upper `U`, `K₀` lies in the
up-closure of `U`'s positive results on `M` or the down-closure of its negative results. -/
theorem settles_upper_mem_iff_determined (M : Set X) (K₀ : X) :
    Settles {U : Set X | IsUpperSet U} M (fun U => K₀ ∈ U) ↔
      ∀ U : Set X, IsUpperSet U → K₀ ∈ Up (M ∩ U) ∪ Down (M \ U) := by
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

/-- The witness pair of T3's corollary: `{T | K₀ ≤ T}` and `{T | K₀ < T}` agree on every
comparison other than `K₀`. -/
theorem witness_agree (K₀ : X) : Agree {K | K ≠ K₀} {T | K₀ ≤ T} {T | K₀ < T} := by
  intro K hK
  exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hK), le_of_lt⟩

theorem witness_upper (K₀ : X) : IsUpperSet {T | K₀ ≤ T} ∧ IsUpperSet {T | K₀ < T} :=
  ⟨fun _ _ hab ha => le_trans ha hab, fun _ _ hab ha => lt_of_lt_of_le ha hab⟩

/-- **T3 corollary.** Over the class of all upper sets, a menu settles "`K₀ ∈ U`" iff `K₀` is
itself on the menu.  Derived from `settles_upper_mem_iff_determined` (hence from
`determined_iff`) by testing the rival `{T | K₀ < T}`. -/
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

end T3

/-! ### The target reading: `X = Set C` (retained sets of premises, ordered by `⊆`). -/

section SetReading

variable {C : Type}

theorem set_consistent_iff {P N : Set (Set C)} :
    Consistent P N ↔ ∀ p ∈ P, ∀ n ∈ N, ¬ p ⊆ n :=
  consistent_iff

theorem set_determined_iff {P N : Set (Set C)} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ p ⊆ n) (K₀ : Set C) :
    Determined P N K₀ ↔ (∃ p ∈ P, p ⊆ K₀) ∨ ∃ n ∈ N, K₀ ⊆ n :=
  determined_iff h K₀

theorem set_settles_upper_mem_iff (M : Set (Set C)) (K₀ : Set C) :
    Settles {U : Set (Set C) | IsUpperSet U} M (fun U => K₀ ∈ U) ↔ K₀ ∈ M :=
  settles_upper_mem_iff M K₀

end SetReading

/-! ## 4. Restricted rivals: the scope-collision example (T4), on `Finset (Fin 3)` -/

section T4

/-- Comparisons on three premises, as finsets (the `Set (Fin 3)` reading is by coercion). -/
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

/-- The full set and every single deletion. -/
def topMenu : Set F3 := {K | K = Finset.univ ∨ K.card = 2}

theorem agree_topMenu : Agree topMenu U₁ U₂ := by
  intro K hK
  show K.Nonempty ↔ 2 ≤ K.card
  rcases hK with rfl | hK
  · exact ⟨fun _ => by simp, fun _ => Finset.univ_nonempty⟩
  · exact ⟨fun _ => by omega, fun _ => Finset.card_pos.1 (by omega)⟩

theorem differ_at_zero : ({0} : F3) ∈ U₁ ∧ ({0} : F3) ∉ U₂ := by
  simp [U₁, U₂]

theorem U₁_ne_U₂ : U₁ ≠ U₂ := fun h => differ_at_zero.2 (h ▸ differ_at_zero.1)

/-- Within `{U₁, U₂}`, the single comparison `{0}` identifies the family. -/
theorem settles_pair_id : Settles ({U₁, U₂} : Set (Set F3)) {{0}} id := by
  intro U hU V hV h
  have h0 := h {0} (Set.mem_singleton _)
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
  · rfl
  · exact absurd (h0.1 differ_at_zero.1) differ_at_zero.2
  · exact absurd (h0.2 differ_at_zero.1) differ_at_zero.2
  · rfl

/-- … whereas the full set together with all single deletions does not. -/
theorem not_settles_topMenu_id : ¬ Settles ({U₁, U₂} : Set (Set F3)) topMenu id :=
  fun h => U₁_ne_U₂ (h U₁ (Or.inl rfl) U₂ (Or.inr rfl) agree_topMenu)

/-- `R₈`: upper families on three premises omitting `∅` and containing all three pairs. -/
def R₈ : Set (Set F3) := {U | IsUpperSet U ∧ (∅ : F3) ∉ U ∧ ∀ K : F3, K.card = 2 → K ∈ U}

/-- The member of `R₈` with singleton bits `S`. -/
def fam (S : F3) : Set F3 := {K | 2 ≤ K.card ∨ (K.Nonempty ∧ K ⊆ S)}

open Classical in
/-- The singleton bits of a family. -/
noncomputable def bits (U : Set F3) : F3 := Finset.univ.filter (fun i => ({i} : F3) ∈ U)

theorem mem_bits {U : Set F3} {i : Fin 3} : i ∈ bits U ↔ ({i} : F3) ∈ U := by
  simp [bits]

theorem singleton_mem_fam {S : F3} {i : Fin 3} : ({i} : F3) ∈ fam S ↔ i ∈ S := by
  simp [fam]

theorem fam_mem (S : F3) : fam S ∈ R₈ := by
  refine ⟨?_, by simp [fam], fun K hK => Or.inl (by omega)⟩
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

theorem bits_fam (S : F3) : bits (fam S) = S := by
  ext i
  rw [mem_bits, singleton_mem_fam]

theorem shape (K : F3) : K = ∅ ∨ (∃ i, K = {i}) ∨ ∃ P ⊆ K, P.card = 2 := by
  rcases Nat.lt_or_ge K.card 2 with h | h
  · rcases Nat.lt_or_ge K.card 1 with h' | h'
    · exact Or.inl (Finset.card_eq_zero.1 (by omega))
    · exact Or.inr (Or.inl (Finset.card_eq_one.1 (by omega)))
  · exact Or.inr (Or.inr (Finset.exists_subset_card_eq h))

theorem fam_bits {U : Set F3} (hU : U ∈ R₈) : fam (bits U) = U := by
  ext K
  rcases shape K with rfl | ⟨i, rfl⟩ | ⟨P, hPK, hP⟩
  · exact iff_of_false (by simp [fam]) hU.2.1
  · rw [singleton_mem_fam, mem_bits]
  · exact iff_of_true (Or.inl (hP ▸ Finset.card_le_card hPK)) (hU.1 hPK (hU.2.2 P hP))

/-- `R₈` is in bijection with the subsets of the singletons (singleton bits). -/
noncomputable def equivR₈ : R₈ ≃ F3 where
  toFun U := bits U.1
  invFun S := ⟨fam S, fam_mem S⟩
  left_inv U := Subtype.ext (fam_bits U.2)
  right_inv S := bits_fam S

theorem card_R₈ : Nat.card R₈ = 8 := by
  rw [Nat.card_congr equivR₈]
  simp [Nat.card_eq_fintype_card, Fintype.card_finset]

theorem ncard_R₈ : R₈.ncard = 8 := by
  rw [← Nat.card_coe_set_eq]
  exact card_R₈

theorem U₁_mem_R₈ : U₁ ∈ R₈ :=
  ⟨isUpperSet_U₁, empty_not_mem_U.1, fun K hK => (pair_mem_U K hK).1⟩

theorem U₂_mem_R₈ : U₂ ∈ R₈ :=
  ⟨isUpperSet_U₂, empty_not_mem_U.2, fun K hK => (pair_mem_U K hK).2⟩

/-- The rivals of `R₈` with the bit at `{0}` set correspond to the subsets containing `0`. -/
noncomputable def equivR₈_in : {U // U ∈ R₈ ∧ ({0} : F3) ∈ U} ≃ {S : F3 // (0 : Fin 3) ∈ S} where
  toFun U := ⟨bits U.1, mem_bits.2 U.2.2⟩
  invFun S := ⟨fam S.1, fam_mem S.1, singleton_mem_fam.2 S.2⟩
  left_inv U := Subtype.ext (fam_bits U.2.1)
  right_inv S := Subtype.ext (bits_fam S.1)

noncomputable def equivR₈_out :
    {U // U ∈ R₈ ∧ ({0} : F3) ∉ U} ≃ {S : F3 // (0 : Fin 3) ∉ S} where
  toFun U := ⟨bits U.1, fun h => U.2.2 (mem_bits.1 h)⟩
  invFun S := ⟨fam S.1, fam_mem S.1, fun h => S.2 (singleton_mem_fam.1 h)⟩
  left_inv U := Subtype.ext (fam_bits U.2.1)
  right_inv S := Subtype.ext (bits_fam S.1)

/-- Toggling `0` matches the subsets containing `0` with those omitting it. -/
def toggle0 : {S : F3 // (0 : Fin 3) ∈ S} ≃ {S : F3 // (0 : Fin 3) ∉ S} where
  toFun S := ⟨S.1.erase 0, by simp⟩
  invFun S := ⟨insert 0 S.1, by simp⟩
  left_inv S := Subtype.ext (Finset.insert_erase S.2)
  right_inv S := Subtype.ext (Finset.erase_insert S.2)

theorem card_bit_in : Fintype.card {S : F3 // (0 : Fin 3) ∈ S} = 4 := by
  have h1 := Fintype.card_congr toggle0
  have h2 := Fintype.card_subtype_compl (fun S : F3 => (0 : Fin 3) ∈ S)
  have h3 : Fintype.card F3 = 8 := by simp [Fintype.card_finset]
  have h4 := Fintype.card_subtype_le (fun S : F3 => (0 : Fin 3) ∈ S)
  omega

theorem card_bit_out : Fintype.card {S : F3 // (0 : Fin 3) ∉ S} = 4 := by
  rw [← Fintype.card_congr toggle0, card_bit_in]

/-- The bit at `{0}` leaves exactly 4 rivals of `R₈` (either answer). -/
theorem card_R₈_bit_in : Nat.card {U // U ∈ R₈ ∧ ({0} : F3) ∈ U} = 4 := by
  rw [Nat.card_congr equivR₈_in, Nat.card_eq_fintype_card, card_bit_in]

theorem card_R₈_bit_out : Nat.card {U // U ∈ R₈ ∧ ({0} : F3) ∉ U} = 4 := by
  rw [Nat.card_congr equivR₈_out, Nat.card_eq_fintype_card, card_bit_out]

/-- Within `R₈`, the comparison `{0}` settles the decision "`{0} ∈ U`". -/
theorem settles_R₈_bit : Settles R₈ {{0}} (fun U => ({0} : F3) ∈ U) :=
  settles_mem_of_mem (Set.mem_singleton _)

/-- … but not the identity of the family. -/
theorem not_settles_R₈_id : ¬ Settles R₈ {{0}} id := by
  intro h
  have he : fam {0} = fam {0, 1} := by
    apply h _ (fam_mem _) _ (fam_mem _)
    intro K hK
    rw [Set.mem_singleton_iff.1 hK, singleton_mem_fam, singleton_mem_fam]
    decide
  have := congrArg bits he
  rw [bits_fam, bits_fam] at this
  exact absurd this (by decide)

end T4

/-! ## 5. Whole-source comparisons (T5) -/

section T5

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

/-- The decision factors through `lift ret` on `R`. -/
theorem settles_range_iff_factors [Nonempty D] {ret : T → X} {R : Set (Set X)} {d : Set X → D} :
    Settles R (Set.range ret) d ↔ ∃ g : Set T → D, ∀ U ∈ R, d U = g (lift ret U) := by
  rw [settles_range_iff_resolves, resolves_iff_factor]

variable {C S : Type}

/-- Whole-source comparison: retain exactly the premises whose source lies in `T`. -/
def wholeSource (src : C → S) (T : Set S) : Set C := src ⁻¹' T

theorem wholeSource_monotone (src : C → S) : Monotone (wholeSource src) :=
  fun _ _ h => Set.preimage_mono h

/-- `Û` is upper when `U` is. -/
theorem isUpperSet_hat (src : C → S) {U : Set (Set C)} (hU : IsUpperSet U) :
    IsUpperSet (lift (wholeSource src) U) :=
  isUpperSet_lift (wholeSource_monotone src) hU

/-- **T5.** Agreement on all whole-source comparisons is equality of source-level families. -/
theorem agree_wholeSource_iff (src : C → S) {U V : Set (Set C)} :
    Agree (Set.range (wholeSource src)) U V ↔
      {T : Set S | src ⁻¹' T ∈ U} = {T : Set S | src ⁻¹' T ∈ V} :=
  agree_range_iff

/-- **T5.** The whole-source menu settles `d` on `R` iff `d` factors through `U ↦ Û` on `R`. -/
theorem settles_wholeSource_iff [Nonempty D] (src : C → S) {R : Set (Set (Set C))}
    {d : Set (Set C) → D} :
    Settles R (Set.range (wholeSource src)) d ↔
      ∃ g : Set (Set S) → D, ∀ U ∈ R, d U = g {T : Set S | src ⁻¹' T ∈ U} :=
  settles_range_iff_factors

/-! ### Example (T4 setting): `src 0 = A`, `src 1 = src 2 = B` (sources `Fin 2`, `A = 0`, `B = 1`).
Finset form: the whole-source comparison of `T : Finset (Fin 2)` retains `{c | srcEx c ∈ T}`. -/

def srcEx : Fin 3 → Fin 2 := ![0, 1, 1]

def retEx (T : Finset (Fin 2)) : F3 := Finset.univ.filter (fun c => srcEx c ∈ T)

/-- Deleting source `B` retains exactly premise `0`. -/
theorem retEx_A : retEx {0} = {0} := by decide

/-- The whole-source menu separates `U₁` and `U₂`. -/
theorem not_agree_wholeSourceEx : ¬ Agree (Set.range retEx) U₁ U₂ := fun h =>
  differ_at_zero.2 ((h {0} ⟨{0}, retEx_A⟩).1 differ_at_zero.1)

/-- No single-premise deletion (nor the full set) separates them. -/
theorem agree_singleDeletions : Agree {K : F3 | K.card = 2} U₁ U₂ :=
  agree_topMenu.mono (fun _ hK => Or.inr hK)

theorem settles_pair_id_wholeSourceEx : Settles ({U₁, U₂} : Set (Set F3)) (Set.range retEx) id := by
  intro U hU V hV h
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
  · rfl
  · exact absurd h not_agree_wholeSourceEx
  · exact absurd h.symm not_agree_wholeSourceEx
  · rfl

end T5

/-! ## 6. Bounded deletion menus on finite premise sets (T6), Finset form -/

section T6

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Deletions of at most `h` premises. -/
def delMenu (h : ℕ) : Set (Finset C) := {K | Kᶜ.card ≤ h}

/-- Deleting `Y` destroys the warrant of `U`. -/
def Destructive (U : Set (Finset C)) (Y : Finset C) : Prop := Yᶜ ∉ U

theorem destructive_mono {U : Set (Finset C)} (hU : IsUpperSet U) {Y Y' : Finset C}
    (hYY : Y ⊆ Y') (hY : Destructive U Y) : Destructive U Y' :=
  fun hY' => hY (hU (compl_le_compl hYY) hY')

/-- **T6 (a).** Agreement on deletions of at most `h` premises is having the same destructive
sets of size `≤ h` (no upperness needed). -/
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

theorem minimal_transfer {h : ℕ} {U V : Set (Finset C)}
    (H : ∀ Y : Finset C, Y.card ≤ h → (Destructive U Y ↔ Destructive V Y))
    {Y : Finset C} (hY : Y.card ≤ h) (hm : Minimal (Destructive U) Y) :
    Minimal (Destructive V) Y :=
  ⟨(H Y hY).1 hm.1, fun y hy hyY =>
    hm.2 ((H y (le_trans (Finset.card_le_card hyY) hY)).2 hy) hyY⟩

theorem destructive_of_minimal {h : ℕ} {U V : Set (Finset C)} (hV : IsUpperSet V)
    (H : ∀ Y : Finset C, Y.card ≤ h →
      (Minimal (Destructive U) Y → Minimal (Destructive V) Y))
    {Y : Finset C} (hY : Y.card ≤ h) (hD : Destructive U Y) : Destructive V Y := by
  obtain ⟨Y₀, hY₀le, hmin⟩ := exists_minimal_le_of_wellFoundedLT (Destructive U) Y hD
  exact destructive_mono hV hY₀le (H Y₀ (le_trans (Finset.card_le_card hY₀le) hY) hmin).1

/-- **T6 (b).** For upper `U, V`: agreement on deletions of at most `h` premises is having the
same inclusion-minimal destructive sets (minimal among *all* destructive sets) of size `≤ h`. -/
theorem agree_delMenu_iff_minimal {h : ℕ} {U V : Set (Finset C)}
    (hU : IsUpperSet U) (hV : IsUpperSet V) :
    Agree (delMenu h) U V ↔
      ∀ Y : Finset C, Y.card ≤ h → (Minimal (Destructive U) Y ↔ Minimal (Destructive V) Y) := by
  rw [agree_delMenu_iff]
  constructor
  · intro H Y hY
    exact ⟨minimal_transfer H hY, minimal_transfer (fun Y hY => (H Y hY).symm) hY⟩
  · intro H Y hY
    exact ⟨destructive_of_minimal hV (fun Y hY => (H Y hY).1) hY,
      destructive_of_minimal hU (fun Y hY => (H Y hY).2) hY⟩

/-- **T6 (what is not determined).** On three premises, `U₁` and `U₂` agree on every deletion of
at most one premise, yet differ on the deletion of the pair `{1, 2}`. -/
theorem agree_delMenu_one : Agree (delMenu 1) U₁ U₂ := by
  intro K hK
  show K.Nonempty ↔ 2 ≤ K.card
  have hK' : Kᶜ.card ≤ 1 := hK
  rw [Finset.card_compl, Fintype.card_fin] at hK'
  exact ⟨fun _ => by omega, fun _ => Finset.card_pos.1 (by omega)⟩

theorem pair_deletion_differs :
    ¬ Destructive U₁ ({1, 2} : F3) ∧ Destructive U₂ ({1, 2} : F3) := by
  have h : ({1, 2}ᶜ : F3) = {0} := by decide
  unfold Destructive U₁ U₂
  simp [h]

omit [Fintype C] [DecidableEq C] in
/-- If `∅` satisfies `P`, the only `P`-minimal finset is `∅`. -/
theorem minimal_iff_of_empty {P : Finset C → Prop} (h0 : P ∅) (Y : Finset C) :
    Minimal P Y ↔ Y = ∅ :=
  ⟨fun hm => Finset.subset_empty.1 (hm.2 h0 (Finset.empty_subset _)),
    fun hY => hY ▸ ⟨h0, fun y _ _ => Finset.empty_subset y⟩⟩

/-- **T6 (b) needs upperness.** Without it, two families on two premises can have the same
minimal destructive sets of size `≤ 1` (only `∅`) and still disagree on a single deletion. -/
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

end T6

/-! ## 7. What whole-source comparisons cannot see (S1)

Sources as in the T5 example: `srcEx = ![0, 1, 1]` (premise 0 from source A, premises 1 and 2
from source B).  critic-1 observed that the T5 example is not source-specific: deleting source B
is the pair deletion `{1, 2}` (`retEx_A_is_pair_deletion`), so deletions of at most two premises
already separate `U₁, U₂` (`not_agree_delMenu_two_U₁U₂`).  Here the converse direction. -/

section S1

/-- `Ua`: the answer is warranted exactly when premises 0 and 1 are both retained. -/
def Ua : Set F3 := {K | ({0, 1} : F3) ⊆ K}

/-- `Ub`: the answer is warranted exactly when premises 0 and 2 are both retained. -/
def Ub : Set F3 := {K | ({0, 2} : F3) ⊆ K}

theorem isUpperSet_Ua : IsUpperSet Ua := fun _ _ hab ha => Finset.Subset.trans ha hab

theorem isUpperSet_Ub : IsUpperSet Ub := fun _ _ hab ha => Finset.Subset.trans ha hab

theorem retEx_pair_iff : ∀ T : Finset (Fin 2),
    (({0, 1} : F3) ⊆ retEx T ↔ ({0, 2} : F3) ⊆ retEx T) := by
  decide

/-- `Ua` and `Ub` agree on every whole-source comparison. -/
theorem agree_wholeSource_UaUb : Agree (Set.range retEx) Ua Ub := by
  rintro K ⟨T, rfl⟩
  exact retEx_pair_iff T

/-- … equivalently, their source-level pullbacks are equal. -/
theorem lift_UaUb : lift retEx Ua = lift retEx Ub :=
  agree_range_iff.1 agree_wholeSource_UaUb

/-- They disagree on "survives losing premise 2" (the comparison `{0, 1}`). -/
theorem survives_two : ({0, 1} : F3) ∈ Ua ∧ ({0, 1} : F3) ∉ Ub := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  show ¬ ({0, 2} : F3) ⊆ {0, 1}
  decide

/-- Hence the whole-source menu does not settle that decision on `{Ua, Ub}`. -/
theorem not_settles_wholeSource_survives :
    ¬ Settles ({Ua, Ub} : Set (Set F3)) (Set.range retEx) (fun U => ({0, 1} : F3) ∈ U) := by
  intro h
  have := h Ua (Or.inl rfl) Ub (Or.inr rfl) agree_wholeSource_UaUb
  exact survives_two.2 (Eq.mp this survives_two.1)

/-- The single-deletion menu (`h = 1`) separates `Ua` and `Ub`. -/
theorem not_agree_delMenu_one_UaUb : ¬ Agree (delMenu 1) Ua Ub := by
  intro h
  have hm : ({0, 1} : F3) ∈ (delMenu 1 : Set F3) :=
    show ({0, 1}ᶜ : F3).card ≤ 1 by decide
  exact survives_two.2 ((h _ hm).1 survives_two.1)

/-- … and so settles the identity of the family on `{Ua, Ub}`. -/
theorem settles_delMenu_one_UaUb : Settles ({Ua, Ub} : Set (Set F3)) (delMenu 1) id := by
  intro U hU V hV h
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
  · rfl
  · exact absurd h not_agree_delMenu_one_UaUb
  · exact absurd h.symm not_agree_delMenu_one_UaUb
  · rfl

/-- critic-1: the whole-source comparison "delete source B" is the pair deletion `{1, 2}`. -/
theorem retEx_A_is_pair_deletion : retEx {0} = ({1, 2}ᶜ : F3) := by decide

/-- So deletions of at most two premises already separate `U₁, U₂`. -/
theorem not_agree_delMenu_two_U₁U₂ : ¬ Agree (delMenu 2) U₁ U₂ := by
  intro h
  have hm : ({0} : F3) ∈ (delMenu 2 : Set F3) := show ({0}ᶜ : F3).card ≤ 2 by decide
  exact differ_at_zero.2 ((h _ hm).1 differ_at_zero.1)

end S1

/-! ## 8. `Finset (Fin 3)` ↔ `Set (Fin 3)` transfer for the T4 rival classes (S2) -/

section S2

/-- Agreement transfers along any order isomorphism of comparison spaces (pullback form). -/
theorem agree_preimage {X Y : Type} [Preorder X] [Preorder Y] (e : X ≃o Y) {M U V : Set Y} :
    Agree (e ⁻¹' M) (e ⁻¹' U) (e ⁻¹' V) ↔ Agree M U V := by
  constructor
  · intro h K hK
    have := h (e.symm K) (show e (e.symm K) ∈ M by rw [OrderIso.apply_symm_apply]; exact hK)
    simpa only [Set.mem_preimage, OrderIso.apply_symm_apply] using this
  · intro h K hK
    exact h (e K) hK

open Classical in
/-- Finsets of three premises are exactly the sets of three premises, order included. -/
noncomputable def finSet : F3 ≃o Set (Fin 3) where
  toFun K := (K : Set (Fin 3))
  invFun S := Finset.univ.filter (· ∈ S)
  left_inv K := by ext i; simp
  right_inv S := by ext i; simp
  map_rel_iff' := Finset.coe_subset

theorem finSet_apply (K : F3) : finSet K = (K : Set (Fin 3)) := rfl

theorem symm_preimage_preimage (𝒰 : Set (Set (Fin 3))) :
    finSet.symm ⁻¹' (finSet ⁻¹' 𝒰) = 𝒰 := by
  ext S
  show finSet (finSet.symm S) ∈ 𝒰 ↔ S ∈ 𝒰
  rw [OrderIso.apply_symm_apply]

/-- Set reading of `U₁`. -/
def U₁S : Set (Set (Fin 3)) := {S | S.Nonempty}

/-- Set reading of `U₂`. -/
def U₂S : Set (Set (Fin 3)) := {S | 2 ≤ S.ncard}

/-- Set reading of the full set and all single deletions. -/
def topMenuS : Set (Set (Fin 3)) := {S | S = Set.univ ∨ S.ncard = 2}

theorem preimage_U₁S : finSet ⁻¹' U₁S = U₁ := by
  ext K; simp [U₁S, U₁, finSet_apply]

theorem preimage_U₂S : finSet ⁻¹' U₂S = U₂ := by
  ext K; simp [U₂S, U₂, finSet_apply, Set.ncard_coe_finset]

theorem preimage_topMenuS : finSet ⁻¹' topMenuS = topMenu := by
  ext K; simp [topMenuS, topMenu, finSet_apply, Set.ncard_coe_finset]

theorem isUpperSet_U₁S : IsUpperSet U₁S := by
  rw [← symm_preimage_preimage U₁S, preimage_U₁S]
  exact fun _ _ hab ha => isUpperSet_U₁ (finSet.symm.monotone hab) ha

theorem isUpperSet_U₂S : IsUpperSet U₂S := by
  rw [← symm_preimage_preimage U₂S, preimage_U₂S]
  exact fun _ _ hab ha => isUpperSet_U₂ (finSet.symm.monotone hab) ha

/-- T4 on sets: `U₁S, U₂S` agree on the full set and every single deletion … -/
theorem agree_topMenuS : Agree topMenuS U₁S U₂S := by
  rw [← agree_preimage finSet, preimage_topMenuS, preimage_U₁S, preimage_U₂S]
  exact agree_topMenu

/-- … and differ at `{0}`. -/
theorem differ_at_zeroS : ({0} : Set (Fin 3)) ∈ U₁S ∧ ({0} : Set (Fin 3)) ∉ U₂S := by
  simp [U₁S, U₂S]

theorem settles_pair_idS : Settles ({U₁S, U₂S} : Set (Set (Set (Fin 3)))) {{0}} id := by
  intro U hU V hV h
  have h0 := h {0} (Set.mem_singleton _)
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
  · rfl
  · exact absurd (h0.1 differ_at_zeroS.1) differ_at_zeroS.2
  · exact absurd (h0.2 differ_at_zeroS.1) differ_at_zeroS.2
  · rfl

/-- Set reading of `R₈`. -/
def R₈S : Set (Set (Set (Fin 3))) :=
  {𝒰 | IsUpperSet 𝒰 ∧ (∅ : Set (Fin 3)) ∉ 𝒰 ∧ ∀ S : Set (Fin 3), S.ncard = 2 → S ∈ 𝒰}

theorem preimage_mem_R₈ {𝒰 : Set (Set (Fin 3))} (h : 𝒰 ∈ R₈S) : finSet ⁻¹' 𝒰 ∈ R₈ := by
  refine ⟨fun _ _ hab ha => h.1 (finSet.monotone hab) ha, ?_, fun K hK => h.2.2 _ ?_⟩
  · show finSet ∅ ∉ 𝒰
    rw [finSet_apply, Finset.coe_empty]
    exact h.2.1
  · rw [finSet_apply, Set.ncard_coe_finset]
    exact hK

theorem symm_preimage_mem_R₈S {U : Set F3} (h : U ∈ R₈) : finSet.symm ⁻¹' U ∈ R₈S := by
  refine ⟨fun _ _ hab ha => h.1 (finSet.symm.monotone hab) ha, ?_, fun S hS => h.2.2 _ ?_⟩
  · show finSet.symm ∅ ∉ U
    have he : finSet.symm (∅ : Set (Fin 3)) = ∅ := by
      apply finSet.injective
      rw [OrderIso.apply_symm_apply, finSet_apply, Finset.coe_empty]
    rw [he]
    exact h.2.1
  · have hc : ((finSet.symm S : F3) : Set (Fin 3)) = S := by
      rw [← finSet_apply, OrderIso.apply_symm_apply]
    rw [← Set.ncard_coe_finset, hc]
    exact hS

/-- `R₈S ≃ R₈` by pulling back along `finSet`. -/
noncomputable def equivR₈S : R₈S ≃ R₈ where
  toFun 𝒰 := ⟨finSet ⁻¹' 𝒰.1, preimage_mem_R₈ 𝒰.2⟩
  invFun U := ⟨finSet.symm ⁻¹' U.1, symm_preimage_mem_R₈S U.2⟩
  left_inv 𝒰 := Subtype.ext (by
    ext S
    show finSet (finSet.symm S) ∈ 𝒰.1 ↔ S ∈ 𝒰.1
    rw [OrderIso.apply_symm_apply])
  right_inv U := Subtype.ext (by
    ext K
    show finSet.symm (finSet K) ∈ U.1 ↔ K ∈ U.1
    rw [OrderIso.symm_apply_apply])

theorem card_R₈S : Nat.card R₈S = 8 := by
  rw [Nat.card_congr equivR₈S, card_R₈]

theorem U₁S_mem_R₈S : U₁S ∈ R₈S := by
  rw [← symm_preimage_preimage U₁S, preimage_U₁S]
  exact symm_preimage_mem_R₈S U₁_mem_R₈

theorem U₂S_mem_R₈S : U₂S ∈ R₈S := by
  rw [← symm_preimage_preimage U₂S, preimage_U₂S]
  exact symm_preimage_mem_R₈S U₂_mem_R₈

theorem finSet_zero : finSet ({0} : F3) = {0} := by
  rw [finSet_apply, Finset.coe_singleton]

theorem finSet_symm_zero : finSet.symm ({0} : Set (Fin 3)) = {0} := by
  rw [← finSet_zero, OrderIso.symm_apply_apply]

noncomputable def equivR₈S_in :
    {𝒰 // 𝒰 ∈ R₈S ∧ ({0} : Set (Fin 3)) ∈ 𝒰} ≃ {U // U ∈ R₈ ∧ ({0} : F3) ∈ U} where
  toFun 𝒰 := ⟨finSet ⁻¹' 𝒰.1, preimage_mem_R₈ 𝒰.2.1,
    show finSet {0} ∈ 𝒰.1 by rw [finSet_zero]; exact 𝒰.2.2⟩
  invFun U := ⟨finSet.symm ⁻¹' U.1, symm_preimage_mem_R₈S U.2.1,
    show finSet.symm {0} ∈ U.1 by rw [finSet_symm_zero]; exact U.2.2⟩
  left_inv 𝒰 := Subtype.ext (by
    ext S
    show finSet (finSet.symm S) ∈ 𝒰.1 ↔ S ∈ 𝒰.1
    rw [OrderIso.apply_symm_apply])
  right_inv U := Subtype.ext (by
    ext K
    show finSet.symm (finSet K) ∈ U.1 ↔ K ∈ U.1
    rw [OrderIso.symm_apply_apply])

noncomputable def equivR₈S_out :
    {𝒰 // 𝒰 ∈ R₈S ∧ ({0} : Set (Fin 3)) ∉ 𝒰} ≃ {U // U ∈ R₈ ∧ ({0} : F3) ∉ U} where
  toFun 𝒰 := ⟨finSet ⁻¹' 𝒰.1, preimage_mem_R₈ 𝒰.2.1,
    show finSet {0} ∉ 𝒰.1 by rw [finSet_zero]; exact 𝒰.2.2⟩
  invFun U := ⟨finSet.symm ⁻¹' U.1, symm_preimage_mem_R₈S U.2.1,
    show finSet.symm {0} ∉ U.1 by rw [finSet_symm_zero]; exact U.2.2⟩
  left_inv 𝒰 := Subtype.ext (by
    ext S
    show finSet (finSet.symm S) ∈ 𝒰.1 ↔ S ∈ 𝒰.1
    rw [OrderIso.apply_symm_apply])
  right_inv U := Subtype.ext (by
    ext K
    show finSet.symm (finSet K) ∈ U.1 ↔ K ∈ U.1
    rw [OrderIso.symm_apply_apply])

theorem card_R₈S_bit_in : Nat.card {𝒰 // 𝒰 ∈ R₈S ∧ ({0} : Set (Fin 3)) ∈ 𝒰} = 4 := by
  rw [Nat.card_congr equivR₈S_in, card_R₈_bit_in]

theorem card_R₈S_bit_out : Nat.card {𝒰 // 𝒰 ∈ R₈S ∧ ({0} : Set (Fin 3)) ∉ 𝒰} = 4 := by
  rw [Nat.card_congr equivR₈S_out, card_R₈_bit_out]

theorem settles_R₈S_bit : Settles R₈S {{0}} (fun 𝒰 => ({0} : Set (Fin 3)) ∈ 𝒰) :=
  settles_mem_of_mem (Set.mem_singleton _)

end S2

end B010.Comparisons
