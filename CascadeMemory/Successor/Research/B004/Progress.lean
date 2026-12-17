import Research.B004.ResidualCorrespondence

/-!
# B004 — progress by breaking obstructions; the k-witnessed hierarchy; three progress measures

Research Lean (not adopted), commission B004, participant formalizer-2, against Cascade 1.0.1.

New notions (the release lacks them): `BreaksSome`, `BreaksSomeIn`, `KWitnessed`, `AllBut`,
`Acq`, `UpGrows`, `ExShrinks`.

**P1.** `breaksSomeIn_partIssue_iff`: for `partIssue q`, breaking an in-`s`-cell obstruction is
B003's "`o` separates some confused pair".  Hypothesis `Nonempty A` (or `Nonempty O`:
`breaksSomeIn_partIssue_iff'`); without both it fails (`breaksSomeIn_partIssue_empty_counterexample`).

**P2.** `kWitnessed_iff` (finite `W`, no downward closure needed); strictness via `AllBut`
(`allBut_strict`, `kWitnessed_hierarchy_strict`); level 2 = `PairwiseWitnessed` up to `∅ ∈ I`
(`pairwiseWitnessed_iff_kWitnessed_two`).

**P3.** For `Γ' ⊆ Γ` and a relation `R`: (a) `Acq`: `Γ ∉ I`, `Γ' ∈ I`; (b) `UpGrows`:
`up R Γ ⊂ up R Γ'`; (c) `ExShrinks`: `exImg R Γ' ⊂ exImg R Γ`.

| a | b | c | status   | witness / proof                                          |
|---|---|---|----------|----------------------------------------------------------|
| T | T | T | possible | `pattern_TTT` (Idg, `{0,1} → {0}`)                       |
| T | T | F | possible | `pattern_TTF` (Tri, `univ → {0,1}`)                      |
| T | F | T | impossible | `not_acq_and_not_upGrows` ((a) ⇒ (b), `Acq.upGrows`)   |
| T | F | F | impossible | `not_acq_and_not_upGrows`                              |
| F | T | T | possible | `pattern_FTT` (Rftt, `univ → {1}`, both resolve)         |
| F | T | F | possible | `pattern_FTF` (Rftf, `univ → {1}`, both resolve)         |
| F | F | T | possible | `pattern_FFT` (Idg, `univ → {0,1}`)                      |
| F | F | F | possible | `pattern_FFF` (Rtriv, `univ → {0}`, proper restriction)  |

The only implication is (a) ⇒ (b).  Further: (b) ⇒ `Γ' ∈ I` (`UpGrows.mem`), so (b) without (a)
happens only between two resolving states (`UpGrows.mem_of_not_acq`).  (c) is independent of both.

**P4.** (a) is issue-level (`acq_congr`); (b) and (c) are not (`upGrows_not_issue_level`,
`exShrinks_not_issue_level`, with `Rc1`, `Rc2` posing the same issue).
-/

namespace B004.Progress

open Inquiry.Resolution Organization.Incidence B004.OverlapResolution B003.Refinement
  B004.ResidualCorrespondence

/-! ## P1. Breaking obstructions -/

section P1

variable {W M A B O : Type}

/-- `o` **breaks some obstruction** of `I` inside `Γ`: some obstruction `S ⊆ Γ` is not contained in a
single fibre of `o`. -/
def BreaksSome (I : Issue W) (Γ : Set W) (o : W → O) : Prop :=
  ∃ S ⊆ Γ, IsObstruction I S ∧ ¬ ∃ c, ∀ w ∈ S, o w = c

/-- Relative form: obstructions are taken inside `Γ` **and inside one cell of the available
distinctions `s`**, and `o` breaks one of them. -/
def BreaksSomeIn (I : Issue W) (Γ : Set W) (s : W → B) (o : W → O) : Prop :=
  ∃ S ⊆ Γ, IsObstruction I S ∧ (∃ b, ∀ w ∈ S, s w = b) ∧ ¬ ∃ c, ∀ w ∈ S, o w = c

/-- With no distinctions available, the relative form is the absolute one. -/
theorem breaksSome_iff_in_const (I : Issue W) (Γ : Set W) (o : W → O) :
    BreaksSome I Γ o ↔ BreaksSomeIn I Γ (fun _ => ()) o :=
  ⟨fun ⟨S, h1, h2, h3⟩ => ⟨S, h1, h2, ⟨(), fun _ _ => rfl⟩, h3⟩,
   fun ⟨S, h1, h2, _, h3⟩ => ⟨S, h1, h2, h3⟩⟩

/-- The relative form is the absolute one applied cell by cell (any issue). -/
theorem breaksSomeIn_iff_cells (I : Issue W) (Γ : Set W) (s : W → B) (o : W → O) :
    BreaksSomeIn I Γ s o ↔ ∃ b, BreaksSome I (Γ ∩ s ⁻¹' {b}) o := by
  constructor
  · rintro ⟨S, hSΓ, hS, ⟨b, hb⟩, ho⟩
    exact ⟨b, S, fun w hw => ⟨hSΓ hw, hb w hw⟩, hS, ho⟩
  · rintro ⟨b, S, hS', hS, ho⟩
    exact ⟨S, fun w hw => (hS' hw).1, hS, ⟨b, fun w hw => (hS' hw).2⟩, ho⟩

/-- **P1.** For the partition issue of `q`, breaking an in-cell obstruction is exactly B003's
"`o` separates some still-confused pair" (given an answer exists). -/
theorem breaksSomeIn_partIssue_iff [Nonempty A] (Γ : Set M) (s : M → B) (q : M → A)
    (o : M → O) :
    BreaksSomeIn (partIssue q) Γ s o ↔ ∃ x y, Confused Γ s q x y ∧ o x ≠ o y := by
  constructor
  · rintro ⟨S, hSΓ, hS, hb, ho⟩
    obtain ⟨x, y, hc, rfl⟩ := (obstruction_in_cell_iff_confused Γ s q S).1 ⟨hSΓ, hS, hb⟩
    refine ⟨x, y, hc, fun hxy => ho ⟨o x, fun w hw => ?_⟩⟩
    rcases hw with rfl | rfl
    · rfl
    · exact hxy.symm
  · rintro ⟨x, y, hc, hxy⟩
    obtain ⟨hSΓ, hS, hb⟩ := (obstruction_in_cell_iff_confused Γ s q {x, y}).2 ⟨x, y, hc, rfl⟩
    exact ⟨{x, y}, hSΓ, hS, hb, fun ⟨c, hc'⟩ => hxy ((hc' x (by simp)).trans (hc' y (by simp)).symm)⟩

/-- **P1, absolute form.** -/
theorem breaksSome_partIssue_iff [Nonempty A] (Γ : Set M) (q : M → A) (o : M → O) :
    BreaksSome (partIssue q) Γ o ↔ ∃ x y, Confused Γ (fun _ => ()) q x y ∧ o x ≠ o y := by
  rw [breaksSome_iff_in_const]; exact breaksSomeIn_partIssue_iff Γ _ q o

/-- **P1, the hypothesis is needed.** With no situations, no answers and no outcomes, `∅` is an
obstruction of the partition issue lying in no fibre of `o`, so `o` "breaks" it, yet there is no
confused pair. -/
theorem breaksSomeIn_partIssue_empty_counterexample :
    BreaksSomeIn (partIssue (fun e : Empty => e)) Set.univ (fun _ => ()) (fun e : Empty => e) ∧
      ¬ ∃ x y, Confused Set.univ (fun _ : Empty => ()) (fun e : Empty => e) x y ∧
        (fun e : Empty => e) x ≠ (fun e : Empty => e) y :=
  ⟨⟨∅, Set.empty_subset _, partIssue_empty_obstruction, ⟨(), fun _ h => h.elim⟩,
      fun ⟨c, _⟩ => c.elim⟩,
   fun ⟨x, _⟩ => x.elim⟩

/-- **P1, exact hypothesis.** The correspondence holds as soon as an answer *or an outcome* exists.
(When `A` is empty so is `M`; then both sides fail iff `O` is nonempty.) -/
theorem breaksSomeIn_partIssue_iff' (hAO : Nonempty A ∨ Nonempty O) (Γ : Set M) (s : M → B)
    (q : M → A) (o : M → O) :
    BreaksSomeIn (partIssue q) Γ s o ↔ ∃ x y, Confused Γ s q x y ∧ o x ≠ o y := by
  by_cases hA : Nonempty A
  · exact breaksSomeIn_partIssue_iff Γ s q o
  · have hO : Nonempty O := hAO.resolve_left hA
    have hM : IsEmpty M := ⟨fun m => hA ⟨q m⟩⟩
    constructor
    · rintro ⟨S, -, -, -, ho⟩
      exact absurd ⟨Classical.arbitrary O, fun w _ => (hM.false w).elim⟩ ho
    · rintro ⟨x, -⟩
      exact (hM.false x).elim

end P1

/-! ## P2. The k-witnessed hierarchy -/

section P2

variable {W : Type}

/-- `I` is **k-witnessed**: a state resolves as soon as every sub-state with at most `k` elements
resolves.  The size bound is `encard ≤ k` (so infinite `T` are never tested); with `ncard`, an
infinite `T` would have `ncard = 0` and would be tested.  Over finite `W` the two coincide. -/
def KWitnessed (k : ℕ) (I : Issue W) : Prop :=
  ∀ Γ : Set W, (∀ T ⊆ Γ, T.encard ≤ k → T ∈ I) → Γ ∈ I

/-- Over finite `W`, any non-member contains an obstruction (no downward closure needed). -/
theorem exists_obstruction_of_not_mem [Finite W] {I : Issue W} {Γ : Set W} (hΓ : Γ ∉ I) :
    ∃ S ⊆ Γ, IsObstruction I S := by
  obtain ⟨S, ⟨hSΓ, hSI⟩, hmin⟩ :=
    (wellFounded_lt (α := Set W)).has_min {S | S ⊆ Γ ∧ S ∉ I} ⟨Γ, subset_rfl, hΓ⟩
  refine ⟨S, hSΓ, hSI, fun T hT => ?_⟩
  by_contra hTI
  exact hmin T ⟨hT.subset.trans hSΓ, hTI⟩ hT

/-- **P2.** Over finite `W`, `I` is k-witnessed iff every obstruction has at most `k` elements.
No downward closure and no condition on `∅` are needed. -/
theorem kWitnessed_iff [Finite W] (k : ℕ) (I : Issue W) :
    KWitnessed k I ↔ ∀ S, IsObstruction I S → S.ncard ≤ k := by
  constructor
  · intro h S hS
    by_contra hlt
    replace hlt := not_le.1 hlt
    apply hS.1
    refine h S fun T hT hTk => hS.2 T (hT.ssubset_of_ne ?_)
    rintro rfl
    rw [← (Set.toFinite T).cast_ncard_eq] at hTk
    norm_cast at hTk
    omega
  · intro h Γ hT
    by_contra hΓ
    obtain ⟨S, hSΓ, hS⟩ := exists_obstruction_of_not_mem hΓ
    apply hS.1
    apply hT S hSΓ
    rw [← (Set.toFinite S).cast_ncard_eq]
    exact_mod_cast h S hS

/-- The hierarchy is monotone. -/
theorem KWitnessed.mono {k l : ℕ} (hkl : k ≤ l) {I : Issue W} (h : KWitnessed k I) :
    KWitnessed l I :=
  fun Γ hT => h Γ fun T hTΓ hTk => hT T hTΓ (hTk.trans (by exact_mod_cast hkl))

/-- Level 2 is pairwise witnessing, up to the empty state (any `W`, any issue). -/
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

/-- For a genuine issue, every obstruction has at least two elements (so levels 0 and 1 coincide
for issues: both say there is no obstruction). -/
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

/-- "Every response except the situation's own label." -/
def AllBut (m a : W) : Prop := a ≠ m

/-- A state resolves `AllBut` iff it is not everything. -/
theorem mem_mentionSome_allBut_iff (Γ : Set W) :
    Γ ∈ mentionSome (AllBut (W := W)) ↔ Γ ≠ Set.univ := by
  constructor
  · rintro ⟨a, ha⟩ rfl
    exact ha a trivial rfl
  · intro h
    obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem Γ).1 h
    exact ⟨a, fun w hw e => ha (by subst e; exact hw)⟩

/-- The only obstruction of `AllBut` (on any type, the empty set included) is `univ`. -/
theorem allBut_obstruction_iff (S : Set W) :
    IsObstruction (mentionSome (AllBut (W := W))) S ↔ S = Set.univ := by
  constructor
  · rintro ⟨h, -⟩
    by_contra hne
    exact h ((mem_mentionSome_allBut_iff S).2 hne)
  · rintro rfl
    exact ⟨fun h => (mem_mentionSome_allBut_iff _).1 h rfl,
      fun T hT => (mem_mentionSome_allBut_iff T).2 hT.ne⟩

/-- `AllBut` on `Fin n` is an issue iff `n ≥ 2`. -/
theorem isIssue_allBut_iff (n : ℕ) : IsIssue (mentionSome (AllBut (W := Fin n))) ↔ 2 ≤ n := by
  rw [isIssue_mentionSome_iff]
  constructor
  · rintro ⟨⟨w⟩, h⟩
    by_contra hn
    have : n = 1 := by have := w.isLt; omega
    subst this
    obtain ⟨a, ha⟩ := h w
    exact ha (Subsingleton.elim _ _)
  · intro hn
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact ⟨⟨⟨0, by omega⟩⟩, fun w => exists_ne w⟩

/-- **P2, strictness.** `AllBut` on `Fin n` is k-witnessed exactly when `n ≤ k`. -/
theorem allBut_kWitnessed_iff (n k : ℕ) :
    KWitnessed k (mentionSome (AllBut (W := Fin n))) ↔ n ≤ k := by
  rw [kWitnessed_iff]
  simp only [allBut_obstruction_iff, forall_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **P2, strictness at every level.** For `n ≥ 1`, `AllBut` on `Fin n` is `n`-witnessed but not
`(n-1)`-witnessed; its only obstruction is `univ`, of size `n`. -/
theorem allBut_strict (n : ℕ) (hn : 1 ≤ n) :
    KWitnessed n (mentionSome (AllBut (W := Fin n))) ∧
      ¬ KWitnessed (n - 1) (mentionSome (AllBut (W := Fin n))) ∧
      (∀ S, IsObstruction (mentionSome (AllBut (W := Fin n))) S ↔ S = Set.univ) ∧
      (Set.univ : Set (Fin n)).ncard = n := by
  refine ⟨(allBut_kWitnessed_iff n n).2 le_rfl, fun h => ?_, allBut_obstruction_iff,
    by simp [Set.ncard_univ]⟩
  have := (allBut_kWitnessed_iff n (n - 1)).1 h
  omega

/-- **P2, the hierarchy is strict among genuine issues** from level 2 on: for every `k ≥ 1` there is
an issue that is `(k+1)`-witnessed but not `k`-witnessed. -/
theorem kWitnessed_hierarchy_strict (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (I : Issue (Fin n)), IsIssue I ∧ KWitnessed (k + 1) I ∧ ¬ KWitnessed k I :=
  ⟨k + 1, _, (isIssue_allBut_iff _).2 (by omega), (allBut_kWitnessed_iff _ _).2 le_rfl,
    fun h => by have := (allBut_kWitnessed_iff _ _).1 h; omega⟩

/-- Levels 0 and 1 coincide for genuine issues over finite `W`. -/
theorem IsIssue.kWitnessed_one_iff_zero [Finite W] {I : Issue W} (hI : IsIssue I) :
    KWitnessed 1 I ↔ KWitnessed 0 I := by
  rw [kWitnessed_iff, kWitnessed_iff]
  constructor
  · intro h S hS; have := h S hS; have := two_le_ncard_of_obstruction hI hS; omega
  · intro h S hS; have := h S hS; omega

/-- Sanity checks: n = 3 (the triangle level) and n = 4. -/
example : KWitnessed 3 (mentionSome (AllBut (W := Fin 3))) ∧
    ¬ KWitnessed 2 (mentionSome (AllBut (W := Fin 3))) :=
  ⟨(allBut_kWitnessed_iff 3 3).2 le_rfl, fun h => absurd ((allBut_kWitnessed_iff 3 2).1 h) (by omega)⟩

example : KWitnessed 4 (mentionSome (AllBut (W := Fin 4))) ∧
    ¬ KWitnessed 3 (mentionSome (AllBut (W := Fin 4))) :=
  ⟨(allBut_kWitnessed_iff 4 4).2 le_rfl, fun h => absurd ((allBut_kWitnessed_iff 4 3).1 h) (by omega)⟩

/-- Consistency with `pairwiseWitnessed_iff`: the triangle is not 2-witnessed but is 3-witnessed. -/
example : KWitnessed 3 (mentionSome Tri) ∧ ¬ KWitnessed 2 (mentionSome Tri) := by
  refine ⟨?_, fun h => Tri_not_pairwiseWitnessed ((pairwiseWitnessed_iff_kWitnessed_two _).2
    ⟨h, isIssue_Tri.empty_mem⟩)⟩
  rw [kWitnessed_iff]
  intro S _
  calc S.ncard ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_le_ncard (Set.subset_univ S)
    _ = 3 := by simp [Set.ncard_univ]

end P2

/-! ## P3. Three progress measures under restriction -/

section P3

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

/-- **P3, (a) ⇒ (b).** Acquisition strictly enlarges `up` (from `∅` to nonempty). -/
theorem Acq.upGrows {R : M → A → Prop} {Γ Γ' : Set M} (h : Γ' ⊆ Γ) (ha : Acq R Γ Γ') :
    UpGrows R Γ Γ' := by
  rw [upGrows_iff R h]
  obtain ⟨a, ha'⟩ := ha.2
  exact ⟨a, ha', fun h' => ha.1 ⟨a, h'⟩⟩

/-- **P3, (b) ⇒ `Γ'` resolves.**  Growth of `up` needs a response at the end. -/
theorem UpGrows.mem {R : M → A → Prop} {Γ Γ' : Set M} (hb : UpGrows R Γ Γ') :
    Γ' ∈ mentionSome R := by
  obtain ⟨a, ha, -⟩ := Set.exists_of_ssubset hb
  exact ⟨a, fun m hm => ha hm⟩

/-- **P3.** Hence (b) without (a) happens only between two resolving states. -/
theorem UpGrows.mem_of_not_acq {R : M → A → Prop} {Γ Γ' : Set M} (hb : UpGrows R Γ Γ')
    (ha : ¬ Acq R Γ Γ') : Γ ∈ mentionSome R := by
  by_contra hΓ
  exact ha ⟨hΓ, hb.mem⟩

/-- **P3, the impossible patterns** `(a, ¬b, c)` and `(a, ¬b, ¬c)`. -/
theorem not_acq_and_not_upGrows {R : M → A → Prop} {Γ Γ' : Set M} (h : Γ' ⊆ Γ) :
    ¬ (Acq R Γ Γ' ∧ ¬ UpGrows R Γ Γ') :=
  fun ⟨ha, hb⟩ => hb (ha.upGrows h)

/-- A two-situation relation: `R 0 = {0,1}`, `R 1 = {0,2}`. -/
def Rftt (m : Fin 2) (a : Fin 3) : Prop := a = 0 ∨ a.val = m.val + 1
/-- `R 0 = {0,1}`, `R 1 = {0,1,2}`. -/
def Rftf (m : Fin 2) (a : Fin 3) : Prop := a.val ≤ m.val + 1
/-- Every situation accepts the one response. -/
def Rtriv (_ : Fin 2) (_ : Fin 1) : Prop := True

instance : DecidableRel Rftt := fun m a => by unfold Rftt; infer_instance
instance : DecidableRel Rftf := fun m a => by unfold Rftf; infer_instance
instance : DecidableRel Rtriv := fun m a => by unfold Rtriv; infer_instance

/-- **(a, b, c)**: identity graph, `{0,1} → {0}`. -/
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

/-- **(a, b, ¬c)**: the triangle, `univ → {0,1}`. -/
theorem pattern_TTF :
    ({m | m ≠ 2} : Set (Fin 3)) ⊆ Set.univ ∧
      Acq Tri Set.univ {m | m ≠ 2} ∧ UpGrows Tri Set.univ {m | m ≠ 2} ∧
      ¬ ExShrinks Tri Set.univ {m | m ≠ 2} := by
  have h : ({m | m ≠ 2} : Set (Fin 3)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [acq_iff]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

/-- **(¬a, b, c)**: `Rftt`, `univ → {1}`; both states resolve. -/
theorem pattern_FTT :
    ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ ∧
      ¬ Acq Rftt Set.univ {m | m = 1} ∧ UpGrows Rftt Set.univ {m | m = 1} ∧
      ExShrinks Rftt Set.univ {m | m = 1} := by
  have h : ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [acq_iff]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

/-- **(¬a, b, ¬c)**: `Rftf`, `univ → {1}`; both states resolve. -/
theorem pattern_FTF :
    ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ ∧
      ¬ Acq Rftf Set.univ {m | m = 1} ∧ UpGrows Rftf Set.univ {m | m = 1} ∧
      ¬ ExShrinks Rftf Set.univ {m | m = 1} := by
  have h : ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [acq_iff]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

/-- **(¬a, ¬b, c)**: identity graph, `univ → {0,1}`; neither state resolves. -/
theorem pattern_FFT :
    ({m | m ≠ 2} : Set (Fin 3)) ⊆ Set.univ ∧
      ¬ Acq Idg Set.univ {m | m ≠ 2} ∧ ¬ UpGrows Idg Set.univ {m | m ≠ 2} ∧
      ExShrinks Idg Set.univ {m | m ≠ 2} := by
  have h : ({m | m ≠ 2} : Set (Fin 3)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [acq_iff]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

/-- **(¬a, ¬b, ¬c)**: a trivial relation, `univ → {0}` (a proper restriction). -/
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

end P3

/-! ## P4. Issue-level versus relation-level -/

section P4

variable {M A A' : Type}

/-- **P4 (a).** Acquisition depends only on the issue. -/
theorem acq_congr {R : M → A → Prop} {R' : M → A' → Prop}
    (h : mentionSome R = mentionSome R') (Γ Γ' : Set M) : Acq R Γ Γ' ↔ Acq R' Γ Γ' := by
  unfold Acq; rw [h]

/-- Only response `0` is acceptable, everywhere. -/
def Rc1 (_ : Fin 2) (a : Fin 2) : Prop := a = 0
/-- Response `0` everywhere, and also `1` at situation `1`. -/
def Rc2 (m : Fin 2) (a : Fin 2) : Prop := a = 0 ∨ m = 1

instance : DecidableRel Rc1 := fun m a => by unfold Rc1; infer_instance
instance : DecidableRel Rc2 := fun m a => by unfold Rc2; infer_instance

/-- `Rc1` and `Rc2` pose the same issue (every state resolves, by `0`). -/
theorem Rc_same_issue : Rc1 ≠ Rc2 ∧ mentionSome Rc1 = mentionSome Rc2 := by
  refine ⟨fun e => ?_, ?_⟩
  · have := congrFun (congrFun e 1) 1
    simp [Rc1, Rc2] at this
  · ext Γ
    exact ⟨fun _ => ⟨0, fun _ _ => Or.inl rfl⟩, fun _ => ⟨0, fun _ _ => rfl⟩⟩

/-- **P4 (b).** Same issue, same restriction `univ → {1}`: `up` strictly grows for `Rc2` and not
for `Rc1`. -/
theorem upGrows_not_issue_level :
    mentionSome Rc1 = mentionSome Rc2 ∧
      UpGrows Rc2 Set.univ {m | m = 1} ∧ ¬ UpGrows Rc1 Set.univ {m | m = 1} := by
  have h : ({m | m = 1} : Set (Fin 2)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨Rc_same_issue.2, ?_, ?_⟩
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide
  · rw [upGrows_iff _ h]; simp only [Set.mem_univ, true_implies]; decide

/-- **P4 (c).** Same issue, same restriction `univ → {0}`: `exImg` strictly shrinks for `Rc2` and
not for `Rc1`. -/
theorem exShrinks_not_issue_level :
    mentionSome Rc1 = mentionSome Rc2 ∧
      ExShrinks Rc2 Set.univ {m | m = 0} ∧ ¬ ExShrinks Rc1 Set.univ {m | m = 0} := by
  have h : ({m | m = 0} : Set (Fin 2)) ⊆ Set.univ := Set.subset_univ _
  refine ⟨Rc_same_issue.2, ?_, ?_⟩
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide
  · rw [exShrinks_iff _ h]; simp only [Set.mem_univ, true_and]; decide

end P4

end B004.Progress
