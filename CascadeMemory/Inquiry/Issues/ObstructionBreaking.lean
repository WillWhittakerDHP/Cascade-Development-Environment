import CascadeMemory.Inquiry.Issues.ResidualPairs
import CascadeMemory.Inquiry.Menus.HellyNumber

/-!
# Progress by breaking obstructions, the k-witnessed hierarchy, and three progress measures

**Breaking obstructions.** `breaksSomeIn_partIssue_iff`: for `partIssue q`, breaking an obstruction inside one `s`-cell
is separating some pair that `s` confuses.  Hypothesis `Nonempty A ∨ Nonempty O`; without both it
holds exactly when `B` is empty (`Limits.ObstructionBreaking.breaksSomeIn_partIssue_iff_exact_of_isEmpty`).

One response acceptable everywhere makes every state resolve, and nothing else does (`mentionSome_eq_univ_iff`).

**The hierarchy.** `kWitnessed_iff` (finite `W`, no downward closure needed); level 2 = `PairwiseWitnessed` up to
`∅ ∈ I` (`pairwiseWitnessed_iff_kWitnessed_two`, and `pairwiseWitnessed_iff` for finite `W`).  The issue `avoiding S`
of the states that do not contain `S` has `S` as its only obstruction (`avoiding_obstruction_iff`), so it is
`k`-witnessed iff `S` has at most `k` elements (`avoiding_kWitnessed_iff`).  Hence on every type with at least `k + 1`
situations, `k ≥ 1`, some issue is `(k + 1)`-witnessed and not `k`-witnessed (`kWitnessed_strict`), while levels 0 and
1 coincide for issues (`IsIssue.kWitnessed_one_iff_zero`).  The mention-some issue of `AllBut` is `avoiding Set.univ`
(`mentionSome_allBut`).

**Progress measures.** For `Γ' ⊆ Γ` and a relation `R`: (a) `Acq`: `Γ ∉ I`, `Γ' ∈ I`; (b) `UpGrows`:
`up R Γ ⊂ up R Γ'`; (c) `ExShrinks`: `exImg R Γ' ⊂ exImg R Γ`.

| a | b | c | status   | witness / proof                                          |
|---|---|---|----------|----------------------------------------------------------|
| T | T | T | possible | `pattern_TTT` (Idg, `{0,1} → {0}`)                       |
| T | T | F | possible | `pattern_TTF` (Tri, `univ → {0,1}`)                      |
| T | F | T | impossible | `Acq.upGrows`: (a) ⇒ (b)                             |
| T | F | F | impossible | `Acq.upGrows`                                        |
| F | T | T | possible | `pattern_FTT` (Rftt, `univ → {1}`, both resolve)         |
| F | T | F | possible | `pattern_FTF` (Rftf, `univ → {1}`, both resolve)         |
| F | F | T | possible | `pattern_FFT` (Idg, `univ → {0,1}`)                      |
| F | F | F | possible | `pattern_FFF` (Rtriv, `univ → {0}`, proper restriction)  |

The only implication is (a) ⇒ (b).  Further: (b) ⇒ `Γ' ∈ I` (`UpGrows.mem`), so (b) without (a)
happens only between two resolving states (`UpGrows.mem_of_not_acq`).

**Issue or relation.** (a) depends only on the issue (`acq_congr`); (b) and (c) do not (`upGrows_not_issue_level`,
`exShrinks_not_issue_level`, with `Rc1`, `Rc2` posing the same issue).
-/

namespace Cascade.Inquiry.Issues.ObstructionBreaking

open _root_.Inquiry.Resolution _root_.Organization.Incidence MentionSome Family.Expansion.Refinement
  ResidualPairs

/-! ## Breaking obstructions -/

section

variable {W M A B O : Type}

theorem mentionSome_eq_univ_iff {R : W → B → Prop} : mentionSome R = Set.univ ↔ ∃ b, ∀ w, R w b :=
  ⟨fun h => (h.ge (Set.mem_univ Set.univ)).imp fun _ hb w => hb w trivial,
    fun ⟨b, hb⟩ => Set.eq_univ_of_forall fun _ => ⟨b, fun w _ => hb w⟩⟩

/-- `o` **breaks some obstruction** of `I` inside `Γ`: some obstruction `S ⊆ Γ` is not contained in a
single fibre of `o`. -/
def BreaksSome (I : Issue W) (Γ : Set W) (o : W → O) : Prop :=
  ∃ S ⊆ Γ, IsObstruction I S ∧ ¬ ∃ c, ∀ w ∈ S, o w = c

/-- Relative form: obstructions are taken inside `Γ` **and inside one cell of the available
distinctions `s`**, and `o` breaks one of them. -/
def BreaksSomeIn (I : Issue W) (Γ : Set W) (s : W → B) (o : W → O) : Prop :=
  ∃ S ⊆ Γ, IsObstruction I S ∧ (∃ b, ∀ w ∈ S, s w = b) ∧ ¬ ∃ c, ∀ w ∈ S, o w = c

theorem breaksSome_iff_in_const (I : Issue W) (Γ : Set W) (o : W → O) :
    BreaksSome I Γ o ↔ BreaksSomeIn I Γ (fun _ => ()) o :=
  ⟨fun ⟨S, h1, h2, h3⟩ => ⟨S, h1, h2, ⟨(), fun _ _ => rfl⟩, h3⟩,
   fun ⟨S, h1, h2, _, h3⟩ => ⟨S, h1, h2, h3⟩⟩

theorem breaksSomeIn_iff_cells (I : Issue W) (Γ : Set W) (s : W → B) (o : W → O) :
    BreaksSomeIn I Γ s o ↔ ∃ b, BreaksSome I (Γ ∩ s ⁻¹' {b}) o := by
  constructor
  · rintro ⟨S, hSΓ, hS, ⟨b, hb⟩, ho⟩
    exact ⟨b, S, fun w hw => ⟨hSΓ hw, hb w hw⟩, hS, ho⟩
  · rintro ⟨b, S, hS', hS, ho⟩
    exact ⟨S, fun w hw => (hS' hw).1, hS, ⟨b, fun w hw => (hS' hw).2⟩, ho⟩

theorem breaksSomeIn_partIssue_iff (hAO : Nonempty A ∨ Nonempty O) (Γ : Set M) (s : M → B)
    (q : M → A) (o : M → O) :
    BreaksSomeIn (partIssue q) Γ s o ↔ ∃ x y, Confused Γ s q x y ∧ o x ≠ o y := by
  by_cases hA : Nonempty A
  · constructor
    · rintro ⟨S, hSΓ, hS, hb, ho⟩
      obtain ⟨x, y, hc, rfl⟩ := (obstruction_in_cell_iff_confused Γ s q S).1 ⟨hSΓ, hS, hb⟩
      refine ⟨x, y, hc, fun hxy => ho ⟨o x, fun w hw => ?_⟩⟩
      rcases hw with rfl | rfl
      · rfl
      · exact hxy.symm
    · rintro ⟨x, y, hc, hxy⟩
      obtain ⟨hSΓ, hS, hb⟩ := (obstruction_in_cell_iff_confused Γ s q {x, y}).2 ⟨x, y, hc, rfl⟩
      exact ⟨{x, y}, hSΓ, hS, hb,
        fun ⟨c, hc'⟩ => hxy ((hc' x (by simp)).trans (hc' y (by simp)).symm)⟩
  · have hO : Nonempty O := hAO.resolve_left hA
    have hM : IsEmpty M := ⟨fun m => hA ⟨q m⟩⟩
    constructor
    · rintro ⟨S, -, -, -, ho⟩
      exact absurd ⟨Classical.arbitrary O, fun w _ => (hM.«false» w).elim⟩ ho
    · rintro ⟨x, -⟩
      exact (hM.«false» x).elim

theorem breaksSome_partIssue_iff [Nonempty A] (Γ : Set M) (q : M → A) (o : M → O) :
    BreaksSome (partIssue q) Γ o ↔ ∃ x y, Confused Γ (fun _ => ()) q x y ∧ o x ≠ o y := by
  rw [breaksSome_iff_in_const]; exact breaksSomeIn_partIssue_iff (Or.inl inferInstance) Γ _ q o

end

/-! ## The k-witnessed hierarchy -/

section

variable {W : Type}

/-- `I` is **k-witnessed**: a state resolves as soon as every sub-state with at most `k` elements resolves. The size
bound is `encard ≤ k`, so infinite `T` are never tested; with `ncard`, an infinite `T` would have `ncard = 0` and
would be tested. For `mentionSome R` this says that the response sets `wholesOf R m` have Helly number at most `k`:
every subfamily of which every at most `k` members have a common member has one. -/
def KWitnessed (k : ℕ) (I : Issue W) : Prop :=
  ∀ Γ : Set W, (∀ T ⊆ Γ, T.encard ≤ k → T ∈ I) → Γ ∈ I

theorem kWitnessed_iff [Finite W] (k : ℕ) (I : Issue W) :
    KWitnessed k I ↔ ∀ S, IsObstruction I S → S.ncard ≤ k := by
  have h := Menus.Preservation.forall_small_mem_iff (I := I) isLowerSet_univ (fun Γ _ hn => by
    simpa only [isObstruction_iff_minimal] using exists_obstruction_of_not_mem (Set.toFinite Γ) hn) k
  simp only [Set.mem_univ, true_implies, ← isObstruction_iff_minimal] at h
  refine h.trans (forall₂_congr fun S _ => ?_)
  rw [← (Set.toFinite S).cast_ncard_eq, Nat.cast_le]

theorem KWitnessed.mono {k l : ℕ} (hkl : k ≤ l) {I : Issue W} (h : KWitnessed k I) :
    KWitnessed l I :=
  fun Γ hT => h Γ fun T hTΓ hTk => hT T hTΓ (hTk.trans (by exact_mod_cast hkl))

theorem pairwiseWitnessed_iff_kWitnessed_two (I : Issue W) :
    PairwiseWitnessed I ↔ KWitnessed 2 I ∧ (∅ : Set W) ∈ I := by
  constructor
  · intro h
    refine ⟨fun Γ hT => h Γ fun x hx y hy => hT {x, y}
      (Set.insert_subset hx (Set.singleton_subset_iff.2 hy)) ?_, h ∅ fun _ hx => hx.elim⟩
    calc ({x, y} : Set W).encard ≤ ({y} : Set W).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; rfl
  · rintro ⟨hk, h0⟩ Γ hpair
    apply hk Γ
    intro T hTΓ hT2
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact h0
    by_cases hsub : T ⊆ {x}
    · have : T = {x, x} := by
        rw [Set.pair_eq_singleton]
        exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hx)
      rw [this]; exact hpair x (hTΓ hx) x (hTΓ hx)
    obtain ⟨y, hy, hyx⟩ := Set.not_subset.1 hsub
    have hxy : x ≠ y := fun e => hyx (e ▸ rfl)
    have hcov : T ⊆ {x, y} := by
      intro z hz
      by_contra hz'
      have hxz : x ≠ z := fun e => hz' (e ▸ Or.inl rfl)
      have hyz : y ≠ z := fun e => hz' (e ▸ Or.inr rfl)
      have h3 : ({x, y, z} : Set W).encard = 3 := Set.encard_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      have hsub3 : ({x, y, z} : Set W) ⊆ T :=
        Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.2 hz))
      have := Set.encard_le_encard hsub3
      rw [h3] at this
      have := this.trans hT2
      norm_num at this
    have : T = {x, y} :=
      Set.Subset.antisymm hcov (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))
    rw [this]; exact hpair x (hTΓ hx) y (hTΓ hy)

theorem pairwiseWitnessed_iff [Finite W] {I : Issue W} :
    PairwiseWitnessed I ↔ (∅ : Set W) ∈ I ∧ ∀ S, IsObstruction I S → S.ncard ≤ 2 := by
  rw [pairwiseWitnessed_iff_kWitnessed_two, kWitnessed_iff, and_comm]

theorem two_le_ncard_of_obstruction [Finite W] {I : Issue W} (hI : IsIssue I) {S : Set W}
    (hS : IsObstruction I S) : 2 ≤ S.ncard := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact hS.1 hI.empty_mem
  · have h1 : S.ncard = 1 := by
      have := (Set.ncard_pos (Set.toFinite S)).2 ⟨x, hx⟩
      omega
    obtain ⟨y, rfl⟩ := Set.ncard_eq_one.1 h1
    exact hS.1 (hI.cover y)

/-- The states that do not contain all of `S`. -/
def avoiding (S : Set W) : Issue W := {Γ | ¬ S ⊆ Γ}

theorem avoiding_obstruction_iff (S T : Set W) : IsObstruction (avoiding S) T ↔ T = S := by
  simp only [isObstruction_iff_minimal, avoiding, Set.mem_setOf_eq, not_not]
  exact ⟨fun h => (h.eq_of_subset subset_rfl h.prop).symm, fun h => h ▸ ⟨subset_rfl, fun _ h _ => h⟩⟩

theorem avoiding_kWitnessed_iff (S : Set W) (k : ℕ) : KWitnessed k (avoiding S) ↔ S.encard ≤ k := by
  refine ⟨fun h => ?_, fun h _ hT hS => hT S hS h subset_rfl⟩
  by_contra hk
  exact h S (fun T _ hT hS => hk ((Set.encard_le_encard hS).trans hT)) subset_rfl

theorem isIssue_avoiding_iff (S : Set W) : IsIssue (avoiding S) ↔ S.Nontrivial := by
  rw [← Set.not_subsingleton_iff]
  refine ⟨fun h hs => ?_, fun h => ⟨fun h' => h (Set.subsingleton_empty.anti h'),
    fun _ _ ht hs h' => hs (h'.trans ht), fun w h' => h (Set.subsingleton_singleton.anti h')⟩⟩
  rcases hs.eq_empty_or_singleton with rfl | ⟨w, rfl⟩
  · exact h.empty_mem (Set.empty_subset _)
  · exact h.cover w subset_rfl

theorem kWitnessed_strict {k : ℕ} (hk : 1 ≤ k) (hW : ((k + 1 : ℕ) : ℕ∞) ≤ (Set.univ : Set W).encard) :
    ∃ I : Issue W, IsIssue I ∧ KWitnessed (k + 1) I ∧ ¬ KWitnessed k I := by
  obtain ⟨S, -, hS⟩ := Set.exists_subset_encard_eq hW
  refine ⟨avoiding S, (isIssue_avoiding_iff S).2 ?_, (avoiding_kWitnessed_iff S _).2 hS.le, ?_⟩
  · rw [← Set.one_lt_encard_iff_nontrivial, hS]
    exact_mod_cast (by omega : 1 < k + 1)
  · rw [avoiding_kWitnessed_iff, hS, Nat.cast_le]
    omega

/-- "Every response except the situation's own label." -/
def AllBut (m a : W) : Prop := a ≠ m

theorem mem_mentionSome_allBut_iff (Γ : Set W) :
    Γ ∈ mentionSome (AllBut (W := W)) ↔ Γ ≠ Set.univ := by
  constructor
  · rintro ⟨a, ha⟩ rfl
    exact ha a trivial rfl
  · intro h
    obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem Γ).1 h
    exact ⟨a, fun w hw e => ha (by subst e; exact hw)⟩

theorem mentionSome_allBut : mentionSome (AllBut (W := W)) = avoiding Set.univ := by
  ext Γ; simp [mem_mentionSome_allBut_iff, avoiding, Set.univ_subset_iff]

theorem allBut_obstruction_iff (S : Set W) :
    IsObstruction (mentionSome (AllBut (W := W))) S ↔ S = Set.univ := by
  rw [mentionSome_allBut, avoiding_obstruction_iff]

theorem allBut_kWitnessed_iff (n k : ℕ) :
    KWitnessed k (mentionSome (AllBut (W := Fin n))) ↔ n ≤ k := by
  rw [mentionSome_allBut, avoiding_kWitnessed_iff]
  simp [Set.encard_univ]

theorem IsIssue.kWitnessed_one_iff_zero {I : Issue W} (hI : IsIssue I) :
    KWitnessed 1 I ↔ KWitnessed 0 I := by
  refine ⟨fun h Γ _ => h Γ fun T _ hT => ?_, KWitnessed.mono (Nat.zero_le 1)⟩
  rcases Set.encard_le_one_iff_eq.1 (by exact_mod_cast hT) with rfl | ⟨w, rfl⟩
  · exact hI.empty_mem
  · exact hI.cover w

/-- The triangle is 3-witnessed and not 2-witnessed. -/
example : KWitnessed 3 (mentionSome Tri) ∧ ¬ KWitnessed 2 (mentionSome Tri) := by
  refine ⟨?_, fun h => Tri_not_pairwiseWitnessed ((pairwiseWitnessed_iff_kWitnessed_two _).2
    ⟨h, isIssue_Tri.empty_mem⟩)⟩
  rw [kWitnessed_iff]
  intro S _
  calc S.ncard ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_le_ncard (Set.subset_univ S)
    _ = 3 := by simp [Set.ncard_univ]

end

/-! ## Three progress measures under restriction -/

section

variable {M A : Type}

/-- (a) **Acquisition**: `Γ` does not resolve, `Γ'` does. -/
def Acq (R : M → A → Prop) (Γ Γ' : Set M) : Prop :=
  Γ ∉ mentionSome R ∧ Γ' ∈ mentionSome R

/-- (b) **`up` strictly grows** from `Γ` to `Γ'`. -/
def UpGrows (R : M → A → Prop) (Γ Γ' : Set M) : Prop := up R Γ ⊂ up R Γ'

/-- (c) **`exImg` strictly shrinks** from `Γ` to `Γ'`. -/
def ExShrinks (R : M → A → Prop) (Γ Γ' : Set M) : Prop := exImg R Γ' ⊂ exImg R Γ

theorem acq_iff (R : M → A → Prop) (Γ Γ' : Set M) :
    Acq R Γ Γ' ↔ (¬ ∃ a, ∀ m ∈ Γ, R m a) ∧ ∃ a, ∀ m ∈ Γ', R m a := Iff.rfl

theorem upGrows_iff (R : M → A → Prop) {Γ Γ' : Set M} (h : Γ' ⊆ Γ) :
    UpGrows R Γ Γ' ↔ ∃ a, (∀ m ∈ Γ', R m a) ∧ ¬ ∀ m ∈ Γ, R m a := by
  unfold UpGrows
  rw [Set.ssubset_iff_of_subset (up_antitone R h)]
  exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, fun m hm => h1 hm, fun h3 => h2 fun m hm => h3 m hm⟩,
    fun ⟨a, h1, h2⟩ => ⟨a, fun m hm => h1 m hm, fun h3 => h2 fun m hm => h3 hm⟩⟩

theorem exShrinks_iff (R : M → A → Prop) {Γ Γ' : Set M} (h : Γ' ⊆ Γ) :
    ExShrinks R Γ Γ' ↔ ∃ a, (∃ m ∈ Γ, R m a) ∧ ¬ ∃ m ∈ Γ', R m a := by
  unfold ExShrinks
  rw [Set.ssubset_iff_of_subset (exImg_mono R h)]
  rfl

theorem Acq.upGrows {R : M → A → Prop} {Γ Γ' : Set M} (ha : Acq R Γ Γ') :
    UpGrows R Γ Γ' := by
  obtain ⟨a, ha'⟩ := ha.2
  have hup : up R Γ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun b hb =>
    ha.1 ⟨b, fun m hm => hb hm⟩
  rw [UpGrows, hup]
  exact Set.empty_ssubset.2 ⟨a, fun m hm => ha' m hm⟩

theorem UpGrows.mem {R : M → A → Prop} {Γ Γ' : Set M} (hb : UpGrows R Γ Γ') :
    Γ' ∈ mentionSome R := by
  obtain ⟨a, ha, -⟩ := Set.exists_of_ssubset hb
  exact ⟨a, fun m hm => ha hm⟩

theorem UpGrows.mem_of_not_acq {R : M → A → Prop} {Γ Γ' : Set M} (hb : UpGrows R Γ Γ')
    (ha : ¬ Acq R Γ Γ') : Γ ∈ mentionSome R := by
  by_contra hΓ
  exact ha ⟨hΓ, hb.mem⟩

/-- A two-situation relation: `R 0 = {0,1}`, `R 1 = {0,2}`. -/
def Rftt (m : Fin 2) (a : Fin 3) : Prop := a = 0 ∨ a.val = m.val + 1
/-- `R 0 = {0,1}`, `R 1 = {0,1,2}`. -/
def Rftf (m : Fin 2) (a : Fin 3) : Prop := a.val ≤ m.val + 1
/-- Every situation accepts the one response. -/
def Rtriv (_ : Fin 2) (_ : Fin 1) : Prop := True

instance : DecidableRel Rftt := fun m a => by unfold Rftt; infer_instance
instance : DecidableRel Rftf := fun m a => by unfold Rftf; infer_instance
instance : DecidableRel Rtriv := fun m a => by unfold Rtriv; infer_instance

theorem pattern_TTT :
    ({m | m = 0} : Set (Fin 3)) ⊆ {m | m ≠ 2} ∧
      Acq Idg {m | m ≠ 2} {m | m = 0} ∧ UpGrows Idg {m | m ≠ 2} {m | m = 0} ∧
      ExShrinks Idg {m | m ≠ 2} {m | m = 0} := by
  have h : ({m | m = 0} : Set (Fin 3)) ⊆ {m | m ≠ 2} := fun m hm => by
    simp only [Set.mem_ofPred_eq] at hm ⊢; subst hm; decide
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [acq_iff]; decide
  · rw [upGrows_iff _ h]; decide
  · rw [exShrinks_iff _ h]; decide

theorem pattern_TTF :
    ({m | m ≠ 2} : Set (Fin 3)) ⊆ Set.univ ∧
      Acq Tri Set.univ {m | m ≠ 2} ∧ UpGrows Tri Set.univ {m | m ≠ 2} ∧
      ¬ ExShrinks Tri Set.univ {m | m ≠ 2} := by
  have h : ({m | m ≠ 2} : Set (Fin 3)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [acq_iff]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

theorem pattern_FTT :
    ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ ∧
      ¬ Acq Rftt Set.univ {m | m = 1} ∧ UpGrows Rftt Set.univ {m | m = 1} ∧
      ExShrinks Rftt Set.univ {m | m = 1} := by
  have h : ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [acq_iff]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

theorem pattern_FTF :
    ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ ∧
      ¬ Acq Rftf Set.univ {m | m = 1} ∧ UpGrows Rftf Set.univ {m | m = 1} ∧
      ¬ ExShrinks Rftf Set.univ {m | m = 1} := by
  have h : ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [acq_iff]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

theorem pattern_FFT :
    ({m | m ≠ 2} : Set (Fin 3)) ⊆ Set.univ ∧
      ¬ Acq Idg Set.univ {m | m ≠ 2} ∧ ¬ UpGrows Idg Set.univ {m | m ≠ 2} ∧
      ExShrinks Idg Set.univ {m | m ≠ 2} := by
  have h : ({m | m ≠ 2} : Set (Fin 3)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [acq_iff]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

theorem pattern_FFF :
    ({m | m = 0} : Set (Fin 2)) ⊂ Set.univ ∧
      ¬ Acq Rtriv Set.univ {m | m = 0} ∧ ¬ UpGrows Rtriv Set.univ {m | m = 0} ∧
      ¬ ExShrinks Rtriv Set.univ {m | m = 0} := by
  have h : ({m | m = 0} : Set (Fin 2)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨Set.ssubset_univ_iff.2 fun e => ?_, ?_, ?_, ?_⟩
  · have : (1 : Fin 2) ∈ ({m | m = 0} : Set (Fin 2)) := e ▸ Set.mem_univ _
    exact absurd this (by decide)
  · rw [acq_iff]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

end

/-! ## Issue-level versus relation-level -/

section

variable {M A A' : Type}

theorem acq_congr {R : M → A → Prop} {R' : M → A' → Prop}
    (h : mentionSome R = mentionSome R') (Γ Γ' : Set M) : Acq R Γ Γ' ↔ Acq R' Γ Γ' := by
  unfold Acq; rw [h]

/-- Only response `0` is acceptable, everywhere. -/
def Rc1 (_ : Fin 2) (a : Fin 2) : Prop := a = 0
/-- Response `0` everywhere, and also `1` at situation `1`. -/
def Rc2 (m : Fin 2) (a : Fin 2) : Prop := a = 0 ∨ m = 1

instance : DecidableRel Rc1 := fun m a => by unfold Rc1; infer_instance
instance : DecidableRel Rc2 := fun m a => by unfold Rc2; infer_instance

theorem Rc_same_issue : Rc1 ≠ Rc2 ∧ mentionSome Rc1 = mentionSome Rc2 := by
  refine ⟨fun e => ?_, ?_⟩
  · have := congrFun (congrFun e 1) 1
    simp [Rc1, Rc2] at this
  · ext Γ
    exact ⟨fun _ => ⟨0, fun _ _ => Or.inl rfl⟩, fun _ => ⟨0, fun _ _ => rfl⟩⟩

theorem upGrows_not_issue_level :
    mentionSome Rc1 = mentionSome Rc2 ∧
      UpGrows Rc2 Set.univ {m | m = 1} ∧ ¬ UpGrows Rc1 Set.univ {m | m = 1} := by
  have h : ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨Rc_same_issue.2, ?_, ?_⟩
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide

theorem exShrinks_not_issue_level :
    mentionSome Rc1 = mentionSome Rc2 ∧
      ExShrinks Rc2 Set.univ {m | m = 0} ∧ ¬ ExShrinks Rc1 Set.univ {m | m = 0} := by
  have h : ({m | m = 0} : Set (Fin 2)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨Rc_same_issue.2, ?_, ?_⟩
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

end

end Cascade.Inquiry.Issues.ObstructionBreaking
