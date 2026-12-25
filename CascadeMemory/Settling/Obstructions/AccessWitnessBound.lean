import CascadeMemory.Settling.Obstructions.Inseparability
import CascadeMemory.Inquiry.Issues.ObstructionBreaking
import CascadeMemory.Family.UpperSets.Boundary

open Cascade.Inquiry.Issues.ObstructionBreaking (KWitnessed)


/-!
# The witness bound for access-relative obstructions, and the upper-set bridge

`IsAObstruction R t A Δ` bundles the hypotheses of `not_settleable_of_obstruction` (`Δ.Nonempty`, `Inseparable t A Δ`,
`Δ ∉ mentionSome R`).

* `Inseparable.mono`: subsets of A-inseparable sets are A-inseparable.
* `isLowerSet_mentionSome` (from `Cascade.Inquiry.Issues.MentionSome.mentionSome_down`).
* `witness_bound_iff` (**witness bound**): with a response, or `1 ≤ k`, every A-obstruction contains an
  A-obstruction of `encard ≤ k` **iff** `mentionSome R` is k-witnessed on A-inseparable states.  The hypothesis is
  needed (`witness_bound_needs_response`: `Y = Empty`, `k = 0`).  In particular `KWitnessed k (mentionSome R)` suffices
  (`exists_small_aObstruction`).
* `minimal_aObstruction_iff`: with a response, the inclusion-minimal A-obstructions are exactly the A-inseparable
  obstructions (`IsObstruction`) of `mentionSome R`; `isObstruction_iff_mem_minimals_compl`: the
  obstructions of any issue are the minimal elements of its complement, so the minimal
  A-obstructions are `minimals (mentionSome R)ᶜ ∩ {inseparable}` (`setOf_minimal_aObstruction`).
* `determines_lowerIssue_iff`: over finite
  `X`, a set `D` of states determines a downward-closed issue among downward-closed issues iff `D`
  contains all its obstructions and all its maximal resolving states.
* `allBut_tight`: for `AllBut` on `Fin n` (`n ≥ 1`) and no accessible tests, the only A-obstruction
  is `univ`, of size `n`, the least `k` for which the issue is k-witnessed.
-/

namespace Cascade.Settling.Obstructions.AccessWitness

open _root_.Inquiry.Resolution Settling Inquiry.Issues.ObstructionBreaking Inquiry.Issues.MentionSome
  Family.UpperSets.Boundary

variable {X Y ι O : Type}

/-! ## Down-closure facts -/

theorem Inseparable.mono {t : ι → X → O} {A : Set ι} {Δ Δ' : Set X}
    (h : Inseparable t A Δ) (hsub : Δ' ⊆ Δ) : Inseparable t A Δ' :=
  fun i hi x hx x' hx' => h i hi x (hsub hx) x' (hsub hx')

theorem Inseparable.anti_access {t : ι → X → O} {A A' : Set ι} {Δ : Set X}
    (h : Inseparable t A Δ) (hA : A' ⊆ A) : Inseparable t A' Δ :=
  fun i hi => h i (hA hi)

theorem isLowerSet_mentionSome (R : X → Y → Prop) :
    IsLowerSet (mentionSome R : Set (Set X)) :=
  fun _ _ hba ha => mentionSome_down R _ _ hba ha

theorem empty_mem_mentionSome [Nonempty Y] (R : X → Y → Prop) :
    (∅ : Set X) ∈ mentionSome R :=
  ⟨Classical.arbitrary Y, fun _ h => h.elim⟩

/-! ## A-obstructions and the witness bound -/

/-- An **A-obstruction**: the hypotheses of `Cascade.Settling.not_settleable_of_obstruction` on `Δ`.  For any issue in
place of `mentionSome R`, and inside a state `Γ`, this is `Cascade.Choice.Transversal.Obstruction`
(`Cascade.Choice.Transversal.obstruction_mentionSome_iff`). -/
def IsAObstruction (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Δ : Set X) : Prop :=
  Δ.Nonempty ∧ Inseparable t A Δ ∧ Δ ∉ mentionSome R

theorem IsAObstruction.not_settleable {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {Γ Δ : Set X} (h : IsAObstruction R t A Δ) (hΔ : Δ ⊆ Γ) (n : ℕ) :
    ¬ Settleable R t A n Γ :=
  not_settleable_of_obstruction R t A hΔ h.1 h.2.1 h.2.2 n

/-- `I` is k-witnessed on the states satisfying `P`. -/
def KWitnessedOn (k : ℕ) (I : Set (Set X)) (P : Set X → Prop) : Prop :=
  ∀ Γ, P Γ → (∀ T ⊆ Γ, T.encard ≤ k → T ∈ I) → Γ ∈ I

theorem witness_bound_iff {k : ℕ} (hY : Nonempty Y ∨ 1 ≤ k) (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    (∀ Δ, IsAObstruction R t A Δ → ∃ T ⊆ Δ, IsAObstruction R t A T ∧ T.encard ≤ k) ↔
      KWitnessedOn k (mentionSome R : Set (Set X)) (Inseparable t A) := by
  obtain h | h := isEmpty_or_nonempty Y
  · have hk := hY.resolve_left (not_nonempty_iff.2 h)
    have h0 (S : Set X) : S ∉ mentionSome R := fun ⟨y, _⟩ => h.elim y
    refine ⟨fun _ Γ _ hs => (h0 _ (hs ∅ (Set.empty_subset _) (by simp))).elim, fun _ Δ ⟨⟨x, hx⟩, hs, _⟩ => ?_⟩
    exact ⟨{x}, Set.singleton_subset_iff.2 hx, ⟨Set.singleton_nonempty x,
      Inseparable.mono hs (Set.singleton_subset_iff.2 hx), h0 _⟩, by simpa using hk⟩
  · have hne {S : Set X} (hS : S ∉ mentionSome R) : S.Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun e => hS (e ▸ empty_mem_mentionSome R)
    refine ⟨fun h Γ hΓ hs => by_contra fun hno => ?_, fun h Δ hΔ => by_contra fun hno =>
      hΔ.2.2 (h Δ hΔ.2.1 fun T hT hk => by_contra fun hTI =>
        hno ⟨T, hT, ⟨hne hTI, Inseparable.mono hΔ.2.1 hT, hTI⟩, hk⟩)⟩
    obtain ⟨T, hTΓ, hT, hk⟩ := h Γ ⟨hne hno, hΓ, hno⟩
    exact hT.2.2 (hs T hTΓ hk)

theorem KWitnessed.on {k : ℕ} {I : Set (Set X)} (h : KWitnessed k I) (P : Set X → Prop) :
    KWitnessedOn k I P := fun Γ _ hs => h Γ hs

theorem exists_small_aObstruction {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}
    {k : ℕ} (hYk : Nonempty Y ∨ 1 ≤ k) (hk : KWitnessed k (mentionSome R)) {Δ : Set X}
    (hΔ : IsAObstruction R t A Δ) :
    ∃ T ⊆ Δ, IsAObstruction R t A T ∧ T.encard ≤ k :=
  (witness_bound_iff hYk R t A).2 (KWitnessed.on hk _) Δ hΔ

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

theorem setOf_minimal_aObstruction [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) :
    {Δ | Minimal (IsAObstruction R t A) Δ} =
      minimals (mentionSome R : Set (Set X))ᶜ ∩ {Δ | Inseparable t A Δ} := by
  ext Δ
  rw [Set.mem_setOf_eq, minimal_aObstruction_iff, Set.mem_inter_iff,
    ← isObstruction_iff_mem_minimals_compl, and_comm]
  rfl

/-! ## Verdicts that determine a downward-closed issue -/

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

/-! ## Tightness: `AllBut` with no accessible tests -/

theorem allBut_aObstruction_iff {n : ℕ} (hn : 1 ≤ n) (t : ι → Fin n → O) (Δ : Set (Fin n)) :
    IsAObstruction (AllBut (W := Fin n)) t ∅ Δ ↔ Δ = Set.univ := by
  constructor
  · rintro ⟨-, -, hΔ⟩
    by_contra hne
    exact hΔ ((mem_mentionSome_allBut_iff Δ).2 hne)
  · rintro rfl
    exact ⟨⟨⟨0, hn⟩, trivial⟩, fun i hi => hi.elim,
      fun h => (mem_mentionSome_allBut_iff _).1 h rfl⟩

theorem allBut_tight {n : ℕ} (hn : 1 ≤ n) (t : ι → Fin n → O) :
    KWitnessed n (mentionSome (AllBut (W := Fin n))) ∧
      (∀ k, KWitnessed k (mentionSome (AllBut (W := Fin n))) → n ≤ k) ∧
      (∀ Δ, IsAObstruction (AllBut (W := Fin n)) t ∅ Δ ↔ Δ = Set.univ) ∧
      (Set.univ : Set (Fin n)).encard = n ∧
      (∀ m, ¬ Settleable (AllBut (W := Fin n)) t ∅ m Set.univ) := by
  refine ⟨(allBut_kWitnessed_iff n n).2 le_rfl, fun k hk => (allBut_kWitnessed_iff n k).1 hk,
    allBut_aObstruction_iff hn t, by simp [Set.encard_univ], fun m => ?_⟩
  exact ((allBut_aObstruction_iff hn t Set.univ).2 rfl).not_settleable subset_rfl m

end Cascade.Settling.Obstructions.AccessWitness
