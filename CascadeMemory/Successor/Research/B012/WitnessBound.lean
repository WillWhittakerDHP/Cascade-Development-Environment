import Research.A009.Obstruct
import Research.B004.Progress
import Research.B012.UpperBoundary

open Choice.Beyond (KWitnessed)


/-!
# B012 — the witness bound for access-relative obstructions, and the upper-set bridge

Research Lean (not adopted), commission B012, participant formalizer-1, Cascade 1.0.1
(build 1.0.1+lean4.36.0). Workspace based on exp:a97e99e0 (B004 `Research/B004/Progress.lean`
and its imports, unchanged). `A009/Settle.lean` and `A009/Obstruct.lean` are verbatim copies of
exp:b59ce880 (sha256 ff867d38… and fee3beb9…, identical), so `A009.Settle.Inseparable` and
`A009.Settle.not_settleable_of_obstruction` are the A009 declarations themselves.

New notion: `IsAObstruction R t A Δ` bundles the A009 hypotheses of
`not_settleable_of_obstruction` (`Δ.Nonempty`, `Inseparable t A Δ`, `Δ ∉ mentionSome R`).

* `Inseparable.mono`, `isLowerSet_inseparable`: subsets of A-inseparable sets are A-inseparable.
* `mentionSome_mono`, `isLowerSet_mentionSome`, `isUpperSet_compl_mentionSome`.
* `exists_small_aObstruction` (**witness bound**): `KWitnessed k (mentionSome R)`, `Nonempty Y`
  ⇒ every A-obstruction contains an A-obstruction of `encard ≤ k`. No finiteness anywhere.
  Exact hypothesis: `Nonempty Y ∨ 1 ≤ k` (`exists_small_aObstruction'`); the counterexample
  `witness_bound_needs_response` (`Y = Empty`, `k = 0`).
* `minimal_aObstruction_iff`: the inclusion-minimal A-obstructions are exactly the A-inseparable
  obstructions (`IsObstruction`) of `mentionSome R`; `isObstruction_iff_mem_minimals_compl`: the
  obstructions of any issue are the minimal elements of its complement, so the minimal
  A-obstructions are `minimals (mentionSome R)ᶜ ∩ {inseparable}` (`setOf_minimal_aObstruction`).
* `determines_lowerIssue_iff` / `determines_mentionSome_iff` (Part 1 transferred): over finite
  `X`, a set `D` of states determines a downward-closed issue among downward-closed issues iff `D`
  contains all its obstructions and all its maximal resolving states.
* `allBut_tight`: for `AllBut` on `Fin n` (`n ≥ 1`) and no accessible tests, the only A-obstruction
  is `univ`, of size `n`, the least `k` for which the issue is k-witnessed.
-/

namespace B012.WitnessBound

open Inquiry.Resolution A009.Settle B004.Progress B004.OverlapResolution B012.UpperBoundary

variable {X Y ι O : Type}

/-! ## Down-closure facts -/

/-- Subsets of A-inseparable sets are A-inseparable. -/
theorem Inseparable.mono {t : ι → X → O} {A : Set ι} {Δ Δ' : Set X}
    (h : Inseparable t A Δ) (hsub : Δ' ⊆ Δ) : Inseparable t A Δ' :=
  fun i hi x hx x' hx' => h i hi x (hsub hx) x' (hsub hx')

theorem isLowerSet_inseparable (t : ι → X → O) (A : Set ι) :
    IsLowerSet {Δ : Set X | Inseparable t A Δ} :=
  fun _ _ hba ha => Inseparable.mono ha hba

/-- Inseparability is also monotone (antitone) in the access. -/
theorem Inseparable.anti_access {t : ι → X → O} {A A' : Set ι} {Δ : Set X}
    (h : Inseparable t A Δ) (hA : A' ⊆ A) : Inseparable t A' Δ :=
  fun i hi => h i (hA hi)

theorem mentionSome_mono (R : X → Y → Prop) {Γ Γ' : Set X} (h : Γ ∈ mentionSome R)
    (hs : Γ' ⊆ Γ) : Γ' ∈ mentionSome R := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, fun x hx => hy x (hs hx)⟩

/-- `mentionSome R` is down-closed. -/
theorem isLowerSet_mentionSome (R : X → Y → Prop) :
    IsLowerSet (mentionSome R : Set (Set X)) :=
  fun _ _ hba ha => mentionSome_mono R ha hba

/-- So its complement (the non-resolving states) is an upper set of `Set X`. -/
theorem isUpperSet_compl_mentionSome (R : X → Y → Prop) :
    IsUpperSet (mentionSome R : Set (Set X))ᶜ :=
  (isLowerSet_mentionSome R).compl

theorem empty_mem_mentionSome [Nonempty Y] (R : X → Y → Prop) :
    (∅ : Set X) ∈ mentionSome R :=
  ⟨Classical.arbitrary Y, fun _ h => h.elim⟩

/-! ## A-obstructions and the witness bound -/

/-- An **A-obstruction**: the hypotheses of `A009.Settle.not_settleable_of_obstruction` on `Δ`. -/
def IsAObstruction (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Δ : Set X) : Prop :=
  Δ.Nonempty ∧ Inseparable t A Δ ∧ Δ ∉ mentionSome R

/-- An A-obstruction inside `Γ` blocks settlement of `Γ` at every allowance (A009). -/
theorem IsAObstruction.not_settleable {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {Γ Δ : Set X} (h : IsAObstruction R t A Δ) (hΔ : Δ ⊆ Γ) (n : ℕ) :
    ¬ Settleable R t A n Γ :=
  not_settleable_of_obstruction R t A hΔ h.1 h.2.1 h.2.2 n

/-- **Witness bound.** If `mentionSome R` is k-witnessed and there is a response, every
A-obstruction contains an A-obstruction with at most `k` elements. No finiteness of `X`, `Y`,
`ι`, `O` or of `Δ` is used. -/
theorem exists_small_aObstruction [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {k : ℕ} (hk : KWitnessed k (mentionSome R)) {Δ : Set X} (hΔ : IsAObstruction R t A Δ) :
    ∃ T ⊆ Δ, IsAObstruction R t A T ∧ T.encard ≤ k := by
  by_contra hcon
  apply hΔ.2.2
  apply hk Δ
  intro T hT hTk
  by_contra hTI
  have hne : T.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => hTI (h ▸ empty_mem_mentionSome R)
  exact hcon ⟨T, hT, ⟨hne, Inseparable.mono hΔ.2.1 hT, hTI⟩, hTk⟩

/-- **Witness bound, certificate form.** If `Γ` contains an A-obstruction, it contains one of size
at most `k`, which by A009 certifies that no allowance settles `Γ` under access `A`. -/
theorem exists_small_certificate [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {k : ℕ} (hk : KWitnessed k (mentionSome R)) {Γ Δ : Set X} (hΔΓ : Δ ⊆ Γ)
    (hΔ : IsAObstruction R t A Δ) :
    ∃ T ⊆ Γ, IsAObstruction R t A T ∧ T.encard ≤ k ∧ ∀ n, ¬ Settleable R t A n Γ := by
  obtain ⟨T, hTΔ, hT, hTk⟩ := exists_small_aObstruction hk hΔ
  exact ⟨T, hTΔ.trans hΔΓ, hT, hTk, fun n => hT.not_settleable (hTΔ.trans hΔΓ) n⟩

/-- **Witness bound, exact hypothesis.** `Nonempty Y` may be replaced by `1 ≤ k`. -/
theorem exists_small_aObstruction' {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {k : ℕ} (hYk : Nonempty Y ∨ 1 ≤ k) (hk : KWitnessed k (mentionSome R)) {Δ : Set X}
    (hΔ : IsAObstruction R t A Δ) :
    ∃ T ⊆ Δ, IsAObstruction R t A T ∧ T.encard ≤ k := by
  by_cases hY : Nonempty Y
  · exact exists_small_aObstruction hk hΔ
  · have hk1 : 1 ≤ k := hYk.resolve_left hY
    obtain ⟨x, hx⟩ := hΔ.1
    refine ⟨{x}, Set.singleton_subset_iff.2 hx,
      ⟨Set.singleton_nonempty x, Inseparable.mono hΔ.2.1 (Set.singleton_subset_iff.2 hx), ?_⟩, ?_⟩
    · rintro ⟨y, -⟩; exact hY ⟨y⟩
    · rw [Set.encard_singleton]; exact_mod_cast hk1

/-- **The hypothesis is needed.** With no responses and `k = 0`, `mentionSome R` is (vacuously)
0-witnessed and `univ` is an A-obstruction, but no A-obstruction has at most `0` elements. -/
theorem witness_bound_needs_response :
    let R : Unit → Empty → Prop := fun _ _ => True
    let t : Empty → Unit → Unit := fun _ _ => ()
    KWitnessed 0 (mentionSome R) ∧ IsAObstruction R t Set.univ Set.univ ∧
      ¬ ∃ T, IsAObstruction R t Set.univ T ∧ T.encard ≤ 0 := by
  intro R t
  refine ⟨fun Γ h => ?_, ⟨⟨(), trivial⟩, fun i => i.elim, fun ⟨b, _⟩ => b.elim⟩, ?_⟩
  · obtain ⟨b, _⟩ := h ∅ (Set.empty_subset _) (by simp)
    exact b.elim
  · rintro ⟨T, ⟨hne, -, -⟩, hT⟩
    have : T.encard = 0 := le_antisymm hT zero_le
    rw [Set.encard_eq_zero] at this
    exact hne.ne_empty this

/-! ## Bridge: minimal A-obstructions are inseparable minimal non-members -/

/-- For any issue (no down-closure needed), the obstructions are the minimal non-members. -/
theorem isObstruction_iff_mem_minimals_compl {W : Type} (I : Issue W) (S : Set W) :
    IsObstruction I S ↔ S ∈ minimals (I : Set (Set W))ᶜ := by
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun T hT hTS => ?_⟩
    by_contra hST
    exact hT (hmin T (HasSubset.Subset.ssubset_of_not_subset hTS hST))
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun T hTS => ?_⟩
    by_contra hT
    exact hTS.2 (hmin hT hTS.1)

/-- **Minimal A-obstructions** (`Nonempty Y`): `Δ` is inclusion-minimal among A-obstructions iff
it is A-inseparable and an obstruction (minimal non-member) of `mentionSome R`. -/
theorem minimal_aObstruction_iff [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι)
    (Δ : Set X) :
    Minimal (IsAObstruction R t A) Δ ↔ Inseparable t A Δ ∧ IsObstruction (mentionSome R) Δ := by
  constructor
  · rintro ⟨hΔ, hmin⟩
    refine ⟨hΔ.2.1, hΔ.2.2, fun T hT => ?_⟩
    by_contra hTI
    have hne : T.Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun h => hTI (h ▸ empty_mem_mentionSome R)
    exact hT.2 (hmin ⟨hne, Inseparable.mono hΔ.2.1 hT.1, hTI⟩ hT.1)
  · rintro ⟨hsep, hI, hsub⟩
    have hne : Δ.Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun h => hI (h ▸ empty_mem_mentionSome R)
    refine ⟨⟨hne, hsep, hI⟩, fun T hT hTΔ => ?_⟩
    by_contra hΔT
    exact hT.2.2 (hsub T (HasSubset.Subset.ssubset_of_not_subset hTΔ hΔT))

/-- Set form: the minimal A-obstructions are the minimal elements of the upper set
`(mentionSome R)ᶜ` that lie in the down-set of A-inseparable sets. -/
theorem setOf_minimal_aObstruction [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) :
    {Δ | Minimal (IsAObstruction R t A) Δ} =
      minimals (mentionSome R : Set (Set X))ᶜ ∩ {Δ | Inseparable t A Δ} := by
  ext Δ
  rw [Set.mem_setOf_eq, minimal_aObstruction_iff, Set.mem_inter_iff,
    ← isObstruction_iff_mem_minimals_compl, and_comm]
  rfl

/-- Without access restriction (`A = ∅`) the minimal A-obstructions are exactly the obstructions. -/
theorem minimal_aObstruction_empty_access_iff [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (Δ : Set X) :
    Minimal (IsAObstruction R t ∅) Δ ↔ IsObstruction (mentionSome R) Δ := by
  rw [minimal_aObstruction_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun i hi => hi.elim, h⟩⟩

/-! ## Part 1 transferred: teaching a downward-closed issue -/

theorem inter_compl_iff {W : Type} (V I D : Set W) :
    V ∩ D = Iᶜ ∩ D ↔ Vᶜ ∩ D = I ∩ D := by
  constructor
  · intro h
    ext x
    constructor
    · rintro ⟨hxV, hxD⟩
      refine ⟨?_, hxD⟩
      by_contra hxI
      exact hxV ((Set.ext_iff.1 h x).2 ⟨hxI, hxD⟩).1
    · rintro ⟨hxI, hxD⟩
      exact ⟨fun hxV => ((Set.ext_iff.1 h x).1 ⟨hxV, hxD⟩).1 hxI, hxD⟩
  · intro h
    ext x
    constructor
    · rintro ⟨hxV, hxD⟩
      exact ⟨fun hxI => ((Set.ext_iff.1 h x).2 ⟨hxI, hxD⟩).1 hxV, hxD⟩
    · rintro ⟨hxI, hxD⟩
      refine ⟨?_, hxD⟩
      by_contra hxV
      exact hxI ((Set.ext_iff.1 h x).1 ⟨hxV, hxD⟩).1

/-- Over finite `X`: a set `D` of states determines the downward-closed issue `I` among all
downward-closed issues iff `D` contains every obstruction of `I` and every maximal resolving
state of `I`. (The boundary of the upper set `Iᶜ`, read back through complements.) -/
theorem determines_lowerIssue_iff [Finite X] {I : Issue X} (hI : IsLowerSet (I : Set (Set X)))
    (D : Set (Set X)) :
    (∀ J : Issue X, IsLowerSet (J : Set (Set X)) → J ∩ D = I ∩ D → J = I) ↔
      {S | IsObstruction I S} ∪ {S | Maximal (· ∈ I) S} ⊆ D := by
  have hU : IsUpperSet (I : Set (Set X))ᶜ := hI.compl
  have hB : boundary (I : Set (Set X))ᶜ = {S | IsObstruction I S} ∪ {S | Maximal (· ∈ I) S} := by
    ext S
    simp only [boundary, Set.mem_union, Set.mem_setOf_eq, isObstruction_iff_mem_minimals_compl,
      maximalsCompl, Set.mem_compl_iff, not_not]
  rw [← hB, ← determines_iff hU]
  constructor
  · intro h V hV hagree
    have := h Vᶜ hV.compl ((inter_compl_iff V I D).1 hagree)
    rw [← this, compl_compl]
  · intro h J hJ hagree
    have := h Jᶜ hJ.compl ((inter_compl_iff Jᶜ I D).2 (by rwa [compl_compl]))
    rw [← compl_compl J, this, compl_compl]

/-- The mention-some case: `D` teaches `mentionSome R` among downward-closed issues iff it
contains every obstruction (missing face of the nerve) and every maximal resolving state. -/
theorem determines_mentionSome_iff [Finite X] (R : X → Y → Prop) (D : Set (Set X)) :
    (∀ J : Issue X, IsLowerSet (J : Set (Set X)) → J ∩ D = mentionSome R ∩ D →
        J = mentionSome R) ↔
      {S | IsObstruction (mentionSome R) S} ∪ {S | Maximal (· ∈ mentionSome R) S} ⊆ D :=
  determines_lowerIssue_iff (isLowerSet_mentionSome R) D

/-! ## Tightness: `AllBut` with no accessible tests -/

/-- For `AllBut` on `Fin n` (`n ≥ 1`) with no accessible tests, `univ` is the only A-obstruction. -/
theorem allBut_aObstruction_iff {n : ℕ} (hn : 1 ≤ n) (t : ι → Fin n → O) (Δ : Set (Fin n)) :
    IsAObstruction (AllBut (W := Fin n)) t ∅ Δ ↔ Δ = Set.univ := by
  constructor
  · rintro ⟨-, -, hΔ⟩
    by_contra hne
    exact hΔ ((mem_mentionSome_allBut_iff Δ).2 hne)
  · rintro rfl
    exact ⟨⟨⟨0, hn⟩, trivial⟩, fun i hi => hi.elim,
      fun h => (mem_mentionSome_allBut_iff _).1 h rfl⟩

/-- **Tightness.** For `AllBut` on `Fin n` (`n ≥ 1`), no accessible tests: the issue is
`n`-witnessed and no smaller `k` works; the only A-obstruction is `univ`, it has exactly `n`
elements, and it blocks settlement of `univ` at every allowance. So the witness bound
`encard ≤ k` is attained at the least admissible `k = n`. -/
theorem allBut_tight {n : ℕ} (hn : 1 ≤ n) (t : ι → Fin n → O) :
    KWitnessed n (mentionSome (AllBut (W := Fin n))) ∧
      (∀ k, KWitnessed k (mentionSome (AllBut (W := Fin n))) → n ≤ k) ∧
      (∀ Δ, IsAObstruction (AllBut (W := Fin n)) t ∅ Δ ↔ Δ = Set.univ) ∧
      (Set.univ : Set (Fin n)).encard = n ∧
      (∀ m, ¬ Settleable (AllBut (W := Fin n)) t ∅ m Set.univ) := by
  refine ⟨(allBut_kWitnessed_iff n n).2 le_rfl, fun k hk => (allBut_kWitnessed_iff n k).1 hk,
    allBut_aObstruction_iff hn t, by simp [Set.encard_univ], fun m => ?_⟩
  exact ((allBut_aObstruction_iff hn t Set.univ).2 rfl).not_settleable subset_rfl m

/-- Small example: `AllBut` on `Fin 3`, no tests: every A-obstruction has exactly 3 elements, and
the witness bound at `k = 3` returns `univ` itself. -/
example (t : ι → Fin 3 → O) (Δ : Set (Fin 3)) (h : IsAObstruction (AllBut (W := Fin 3)) t ∅ Δ) :
    Δ.encard = 3 := by
  rw [(allBut_aObstruction_iff (by norm_num) t Δ).1 h]
  simp [Set.encard_univ]

end B012.WitnessBound
