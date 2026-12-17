import Research.B005.RestrictionFutures
import Research.B005.WithdrawalSurvival

/-!
# B005 — one theorem behind restriction futures and withdrawal futures

Research Lean (not adopted), commission B005, participant formalizer-4, against Cascade 1.0.1
(build 1.0.1+lean4.36.0).  Imports `Research/B005/RestrictionFutures.lean` (formalizer-1) and
`Research/B005/WithdrawalSurvival.lean` (copied unchanged from commit d8c33d4a), both unchanged.

On the powerset of a type `α`, take a family `U : Set (Set α)` and the operations "meet with `E`".

New notions (the release lacks them):
* `MeetFut U Γ Γ'` : every meet leaves `Γ`, `Γ'` both in `U` or both outside;
* `IsMinU U S` : `S ∈ U` and no proper subset of `S` is in `U`;
* `Min U Γ` : the minimal elements of `U` lying inside `Γ`;
* `MinComplete U Γ` : every member of `U` inside `Γ` contains a minimal element of `U`;
* `Compact U` : every member of `U` contains a finite member;
* `IsMaxOut U M` : `M ∉ U` and every proper superset of `M` is in `U` (for the duality, G5).

* G1 `le_meetFut`, `MeetFut.mem`, `MeetFut.meet`: coarsest meet-stable, membership-preserving relation.
* G2 `min_eq_of_meetFut`: no hypothesis on `U`.
* G3 `meetFut_iff_min_eq` (upward closed, both min-complete); sufficient conditions
  `minComplete_of_finite`, `minComplete_of_compact`; `upper_needed` and `infSets_*` counterexamples.
* G4 `min_inter`.
* G5 (duality) `mem_iff_forall_maxOut`, `not_mem_iff_forall_min`, `min_eq_iff_maxOut_eq`.
* I1 (restriction) and I2 (withdrawal): the earlier theorems as corollaries.
-/

namespace B005.MeetFutures

section General

variable {α : Type}

/-! ## Definitions -/

/-- `Γ` and `Γ'` have the same meet-future for `U`. -/
def MeetFut (U : Set (Set α)) (Γ Γ' : Set α) : Prop := ∀ E : Set α, (Γ ∩ E ∈ U ↔ Γ' ∩ E ∈ U)

/-- `S` is a minimal element of `U` (for inclusion). -/
def IsMinU (U : Set (Set α)) (S : Set α) : Prop := S ∈ U ∧ ∀ T, T ⊂ S → T ∉ U

/-- The minimal elements of `U` lying inside `Γ`. -/
def Min (U : Set (Set α)) (Γ : Set α) : Set (Set α) := {S | S ⊆ Γ ∧ IsMinU U S}

/-- Every member of `U` inside `Γ` contains a minimal element of `U`. -/
def MinComplete (U : Set (Set α)) (Γ : Set α) : Prop :=
  ∀ T ⊆ Γ, T ∈ U → ∃ S ⊆ T, IsMinU U S

/-- Membership in `U` is finitely witnessed. -/
def Compact (U : Set (Set α)) : Prop := ∀ T ∈ U, ∃ T₀ ⊆ T, T₀.Finite ∧ T₀ ∈ U

/-- `IsMinU` agrees with Mathlib's `Minimal`. -/
theorem isMinU_iff_minimal (U : Set (Set α)) (S : Set α) :
    IsMinU U S ↔ Minimal (· ∈ U) S := by
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun T hT hTS => ?_⟩
    by_contra hST
    exact hmin T (Set.ssubset_iff_subset_ne.2 ⟨hTS, fun e => hST (e ▸ subset_rfl)⟩) hT
  · rintro ⟨hS, hmin⟩
    exact ⟨hS, fun T hT hTU => hT.2 (hmin hTU hT.1)⟩

/-! ## G1. Coarsest meet-stable, membership-preserving equivalence (any `U`) -/

theorem meetFut_equivalence (U : Set (Set α)) : Equivalence (MeetFut U) :=
  ⟨fun _ _ => Iff.rfl, fun h E => (h E).symm, fun h h' E => (h E).trans (h' E)⟩

/-- **G1(a).** Meet-future equivalent sets agree on membership. -/
theorem MeetFut.mem {U : Set (Set α)} {Γ Γ' : Set α} (h : MeetFut U Γ Γ') : Γ ∈ U ↔ Γ' ∈ U := by
  simpa using h Set.univ

/-- **G1(b).** Meet-future equivalence is stable under every meet. -/
theorem MeetFut.meet {U : Set (Set α)} {Γ Γ' : Set α} (h : MeetFut U Γ Γ') (E : Set α) :
    MeetFut U (Γ ∩ E) (Γ' ∩ E) := by
  intro F
  simpa only [Set.inter_assoc] using h (E ∩ F)

/-- **G1, coarsest.** Every relation that preserves membership in `U` and is stable under meets is
contained in `MeetFut U`.  No hypothesis on `U`. -/
theorem le_meetFut {U : Set (Set α)} {R : Set α → Set α → Prop}
    (ha : ∀ Γ Γ', R Γ Γ' → (Γ ∈ U ↔ Γ' ∈ U))
    (hb : ∀ Γ Γ' E, R Γ Γ' → R (Γ ∩ E) (Γ' ∩ E)) :
    ∀ Γ Γ', R Γ Γ' → MeetFut U Γ Γ' :=
  fun _ _ h E => ha _ _ (hb _ _ E h)

/-- **G1, together.** `MeetFut U` is the largest relation that preserves membership and is
meet-stable: a relation has both properties iff it is contained in `MeetFut U`. -/
theorem meetFut_greatest (U : Set (Set α)) (R : Set α → Set α → Prop) :
    ((∀ Γ Γ', R Γ Γ' → (Γ ∈ U ↔ Γ' ∈ U)) ∧ (∀ Γ Γ' E, R Γ Γ' → R (Γ ∩ E) (Γ' ∩ E))) →
      ∀ Γ Γ', R Γ Γ' → MeetFut U Γ Γ' :=
  fun ⟨ha, hb⟩ => le_meetFut ha hb

/-! ## G4. Meets act on `Min` by keeping what lies inside -/

/-- **G4.** No hypothesis on `U`. -/
theorem min_inter (U : Set (Set α)) (Γ E : Set α) : Min U (Γ ∩ E) = Min U Γ ∩ {S | S ⊆ E} := by
  ext S
  simp only [Min, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_inter_iff]
  tauto

/-! ## G2. Meet-futures determine `Min` (no hypothesis on `U`) -/

theorem min_subset_of_meetFut {U : Set (Set α)} {Γ Γ' : Set α} (h : MeetFut U Γ Γ') :
    Min U Γ ⊆ Min U Γ' := by
  rintro S ⟨hSΓ, hS⟩
  refine ⟨?_, hS⟩
  have h1 : Γ' ∩ S ∈ U := (h S).1 (by rw [Set.inter_eq_right.2 hSΓ]; exact hS.1)
  by_contra hsub
  exact hS.2 _ ⟨Set.inter_subset_right, fun h => hsub (h.trans Set.inter_subset_left)⟩ h1

/-- **G2.** Meet-future equivalent sets have the same minimal elements of `U` inside them.
No hypothesis at all on `U` (not even upward closure). -/
theorem min_eq_of_meetFut {U : Set (Set α)} {Γ Γ' : Set α} (h : MeetFut U Γ Γ') :
    Min U Γ = Min U Γ' :=
  Set.Subset.antisymm (min_subset_of_meetFut h)
    (min_subset_of_meetFut ((meetFut_equivalence U).symm h))

/-! ## G3. The converse -/

theorem meetFut_half {U : Set (Set α)} (hup : IsUpperSet U) {Γ Γ' : Set α}
    (hc : MinComplete U Γ) (h : Min U Γ ⊆ Min U Γ') (E : Set α) : Γ ∩ E ∈ U → Γ' ∩ E ∈ U := by
  intro hE
  obtain ⟨S, hS, hmin⟩ := hc _ Set.inter_subset_left hE
  have hS' : S ∈ Min U Γ' := h ⟨hS.trans Set.inter_subset_left, hmin⟩
  exact hup (Set.subset_inter hS'.1 (hS.trans Set.inter_subset_right)) hmin.1

/-- **G3.** For an upward-closed `U`, and sets in which every member of `U` contains a minimal one,
meet-future equivalence is equality of `Min`. -/
theorem meetFut_iff_min_eq {U : Set (Set α)} (hup : IsUpperSet U) {Γ Γ' : Set α}
    (hc : MinComplete U Γ) (hc' : MinComplete U Γ') :
    MeetFut U Γ Γ' ↔ Min U Γ = Min U Γ' :=
  ⟨min_eq_of_meetFut, fun h E =>
    ⟨meetFut_half hup hc h.subset E, meetFut_half hup hc' h.symm.subset E⟩⟩

/-- A finite set is min-complete, for any `U`. -/
theorem minComplete_of_finite (U : Set (Set α)) {Γ : Set α} (hΓ : Γ.Finite) : MinComplete U Γ := by
  intro T hT hTU
  have hTf : T.Finite := hΓ.subset hT
  obtain ⟨S, ⟨hST, hSU⟩, hmin⟩ :=
    (measure (Set.ncard (α := α))).wf.has_min {S | S ⊆ T ∧ S ∈ U} ⟨T, subset_rfl, hTU⟩
  refine ⟨S, hST, hSU, fun V hV hVU => ?_⟩
  exact hmin V ⟨hV.subset.trans hST, hVU⟩ (Set.ncard_lt_ncard hV (hTf.subset hST))

/-- Over a compact `U`, every set is min-complete. -/
theorem minComplete_of_compact {U : Set (Set α)} (hU : Compact U) (Γ : Set α) :
    MinComplete U Γ := by
  intro T _ hTU
  obtain ⟨T₀, hT₀, hf, hT₀U⟩ := hU T hTU
  obtain ⟨S, hS, hmin⟩ := minComplete_of_finite U hf T₀ subset_rfl hT₀U
  exact ⟨S, hS.trans hT₀, hmin⟩

theorem meetFut_iff_min_eq_of_finite {U : Set (Set α)} (hup : IsUpperSet U) {Γ Γ' : Set α}
    (hΓ : Γ.Finite) (hΓ' : Γ'.Finite) : MeetFut U Γ Γ' ↔ Min U Γ = Min U Γ' :=
  meetFut_iff_min_eq hup (minComplete_of_finite U hΓ) (minComplete_of_finite U hΓ')

theorem meetFut_iff_min_eq_of_compact {U : Set (Set α)} (hup : IsUpperSet U) (hU : Compact U)
    (Γ Γ' : Set α) : MeetFut U Γ Γ' ↔ Min U Γ = Min U Γ' :=
  meetFut_iff_min_eq hup (minComplete_of_compact hU Γ) (minComplete_of_compact hU Γ')

/-- General shape of every finiteness counterexample: if `U` has no minimal element inside `Γ` or
`Γ'`, and `Γ ∈ U`, `Γ' ∉ U`, then `Min` agrees but `MeetFut` fails. -/
theorem min_eq_not_meetFut_of_noMin {U : Set (Set α)} {Γ Γ' : Set α}
    (h₁ : Min U Γ = ∅) (h₂ : Min U Γ' = ∅) (hΓ : Γ ∈ U) (hΓ' : Γ' ∉ U) :
    Min U Γ = Min U Γ' ∧ ¬ MeetFut U Γ Γ' :=
  ⟨h₁.trans h₂.symm, fun h => hΓ' (h.mem.1 hΓ)⟩

end General

/-! ### Boundary cases for G3 -/

/-- The infinite subsets of `ℕ`: upward closed, with no minimal element. -/
def infSets : Set (Set ℕ) := {s | s.Infinite}

theorem isUpperSet_infSets : IsUpperSet infSets := fun _ _ h hs => Set.Infinite.mono h hs

theorem not_isMinU_infSets (S : Set ℕ) : ¬ IsMinU infSets S := by
  rintro ⟨hS, hmin⟩
  have hSi : S.Infinite := hS
  obtain ⟨x, hx⟩ := hSi.nonempty
  exact hmin _ (Set.sdiff_singleton_ssubset.2 hx) (hSi.sdiff (Set.finite_singleton x))

theorem min_infSets (Γ : Set ℕ) : Min infSets Γ = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun S hS => not_isMinU_infSets S hS.2

/-- **G3, the converse needs min-completeness.** For the upward-closed family of infinite subsets of
`ℕ`, `univ` and `∅` have the same (empty) `Min` but different futures; `∅` is finite, so one finite
side does not suffice. -/
theorem infSets_counterexample :
    IsUpperSet infSets ∧ Min infSets Set.univ = Min infSets ∅ ∧ (∅ : Set ℕ).Finite ∧
      ¬ MeetFut infSets Set.univ ∅ := by
  obtain ⟨h1, h2⟩ := min_eq_not_meetFut_of_noMin (min_infSets Set.univ) (min_infSets ∅)
    (show (Set.univ : Set ℕ) ∈ infSets from Set.infinite_univ)
    (show (∅ : Set ℕ) ∉ infSets from fun h => h Set.finite_empty)
  exact ⟨isUpperSet_infSets, h1, Set.finite_empty, h2⟩

/-- **G3, the converse needs upward closure** (even for finite sets): `U = {{true}}` on `Bool`.
`{true}` and `univ` have the same `Min` (namely `{{true}}`) but `univ ∉ U`. -/
theorem upper_needed :
    ¬ IsUpperSet ({{true}} : Set (Set Bool)) ∧
    Min ({{true}} : Set (Set Bool)) {true} = Min {{true}} Set.univ ∧
      ¬ MeetFut ({{true}} : Set (Set Bool)) {true} Set.univ := by
  have huniv : (Set.univ : Set Bool) ≠ {true} := fun h => by
    have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at this
  refine ⟨fun h => huniv (h (Set.subset_univ {true}) rfl), ?_, fun h => ?_⟩
  · ext S
    simp only [Min, Set.mem_ofPred_eq, Set.subset_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨(Set.mem_singleton_iff.1 h.1).le, h⟩
  · have := (h.mem).1 rfl
    exact huniv this

/-! ## G5. Duality on a finite carrier: minimal members versus maximal non-members -/

section Duality

variable {α : Type}

/-- `M` is a maximal non-member of `U`. -/
def IsMaxOut (U : Set (Set α)) (M : Set α) : Prop := M ∉ U ∧ ∀ T, M ⊂ T → T ∈ U

theorem exists_min_le [Finite α] (U : Set (Set α)) {T : Set α} (hT : T ∈ U) :
    ∃ S ⊆ T, IsMinU U S :=
  minComplete_of_finite U (Set.toFinite T) T subset_rfl hT

theorem exists_maxOut_ge [Finite α] (U : Set (Set α)) {T : Set α} (hT : T ∉ U) :
    ∃ M, T ⊆ M ∧ IsMaxOut U M := by
  obtain ⟨M, ⟨hTM, hMU⟩, hmax⟩ :=
    (wellFounded_gt (α := Set α)).has_min {M | T ⊆ M ∧ M ∉ U} ⟨T, subset_rfl, hT⟩
  refine ⟨M, hTM, hMU, fun V hV => ?_⟩
  by_contra hVU
  exact hmax V ⟨hTM.trans hV.subset, hVU⟩ hV

/-- **G5(a).** On a finite carrier, an upward-closed `U` is determined by its minimal elements:
`T ∈ U` iff `T` contains one. -/
theorem mem_iff_exists_min [Finite α] {U : Set (Set α)} (hup : IsUpperSet U) (T : Set α) :
    T ∈ U ↔ ∃ S, IsMinU U S ∧ S ⊆ T :=
  ⟨fun hT => let ⟨S, hS, hm⟩ := exists_min_le U hT; ⟨S, hm, hS⟩,
   fun ⟨_, hS, hST⟩ => hup hST hS.1⟩

/-- **G5(b).** … and by its maximal non-members: `T ∈ U` iff `T` lies in no maximal non-member,
i.e. `T` meets the complement of every maximal non-member (blocker/transversal form). -/
theorem mem_iff_forall_maxOut [Finite α] {U : Set (Set α)} (hup : IsUpperSet U) (T : Set α) :
    T ∈ U ↔ ∀ M, IsMaxOut U M → (T ∩ Mᶜ).Nonempty := by
  constructor
  · intro hT M hM
    by_contra hne
    apply hM.1
    refine hup (fun x hx => ?_) hT
    by_contra hxM
    exact hne ⟨x, hx, hxM⟩
  · intro h
    by_contra hT
    obtain ⟨M, hTM, hM⟩ := exists_maxOut_ge U hT
    obtain ⟨x, hx, hxM⟩ := h M hM
    exact hxM (hTM hx)

/-- **G5(c).** Dually, `T ∉ U` iff `T` contains no minimal element of `U`. -/
theorem not_mem_iff_forall_min [Finite α] {U : Set (Set α)} (hup : IsUpperSet U) (T : Set α) :
    T ∉ U ↔ ∀ S, IsMinU U S → ¬ S ⊆ T := by
  rw [mem_iff_exists_min hup]; push Not; rfl

/-- **G5, duality.** On a finite carrier, two upward-closed families have the same minimal elements
iff they are equal iff they have the same maximal non-members. -/
theorem min_eq_iff_maxOut_eq [Finite α] {U V : Set (Set α)} (hU : IsUpperSet U)
    (hV : IsUpperSet V) :
    ((∀ S, IsMinU U S ↔ IsMinU V S) ↔ U = V) ∧ ((∀ M, IsMaxOut U M ↔ IsMaxOut V M) ↔ U = V) := by
  refine ⟨⟨fun h => ?_, fun h => h ▸ fun _ => Iff.rfl⟩,
    ⟨fun h => ?_, fun h => h ▸ fun _ => Iff.rfl⟩⟩
  · ext T; rw [mem_iff_exists_min hU, mem_iff_exists_min hV]
    exact exists_congr fun S => by rw [h S]
  · ext T; rw [mem_iff_forall_maxOut hU, mem_iff_forall_maxOut hV]
    exact forall_congr' fun M => by rw [h M]

end Duality

/-! ## I1. Restriction futures (B005.RestrictionFutures, on B004) -/

namespace Restriction

open Inquiry.Resolution B004.OverlapResolution B005.RestrictionFutures

variable {W : Type}

/-- A downward-closed issue has an upward-closed complement. -/
theorem isUpperSet_compl {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) :
    IsUpperSet (Iᶜ : Set (Set W)) :=
  fun _ _ hab ha hb => ha (hdown _ _ hab hb)

/-- **I1.** Restriction futures are meet-futures of the complement (any `I`). -/
theorem rfut_iff_meetFut (I : Issue W) (Γ Γ' : Set W) : RFut I Γ Γ' ↔ MeetFut Iᶜ Γ Γ' :=
  forall_congr' fun _ => not_iff_not.symm

/-- **I1.** Obstructions of `I` are exactly the minimal elements of `Iᶜ` (any `I`). -/
theorem isObstruction_iff_isMinU (I : Issue W) (S : Set W) :
    IsObstruction I S ↔ IsMinU Iᶜ S := by
  simp only [IsObstruction, IsMinU, Set.mem_compl_iff, not_not]

theorem Obs_eq_Min (I : Issue W) (Γ : Set W) : Obs I Γ = Min Iᶜ Γ := by
  ext S; simp only [Obs, Min, Set.mem_ofPred_eq, isObstruction_iff_isMinU]

theorem obsComplete_iff (I : Issue W) (Γ : Set W) : ObsComplete I Γ ↔ MinComplete Iᶜ Γ := by
  simp only [ObsComplete, MinComplete, isObstruction_iff_isMinU, Set.mem_compl_iff]

theorem finitary_iff (I : Issue W) : Finitary I ↔ Compact Iᶜ := by
  simp only [Finitary, Compact, Set.mem_compl_iff]

/-- `Obs_eq_of_rfut` as an instance of G2. -/
theorem Obs_eq_of_rfut' {I : Issue W} {Γ Γ' : Set W} (h : RFut I Γ Γ') : Obs I Γ = Obs I Γ' := by
  rw [Obs_eq_Min, Obs_eq_Min]; exact min_eq_of_meetFut ((rfut_iff_meetFut I Γ Γ').1 h)

/-- `rfut_iff_Obs_eq` as an instance of G3 (same statement). -/
theorem rfut_iff_Obs_eq' {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) {Γ Γ' : Set W}
    (hc : ObsComplete I Γ) (hc' : ObsComplete I Γ') :
    RFut I Γ Γ' ↔ Obs I Γ = Obs I Γ' := by
  rw [rfut_iff_meetFut, Obs_eq_Min, Obs_eq_Min]
  exact meetFut_iff_min_eq (isUpperSet_compl hdown) ((obsComplete_iff I Γ).1 hc)
    ((obsComplete_iff I Γ').1 hc')

/-- `rfut_iff_Obs_eq_of_finite` as an instance of G3. -/
theorem rfut_iff_Obs_eq_of_finite' {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    {Γ Γ' : Set W} (hΓ : Γ.Finite) (hΓ' : Γ'.Finite) :
    RFut I Γ Γ' ↔ Obs I Γ = Obs I Γ' := by
  rw [rfut_iff_meetFut, Obs_eq_Min, Obs_eq_Min]
  exact meetFut_iff_min_eq_of_finite (isUpperSet_compl hdown) hΓ hΓ'

/-- `rfut_iff_Obs_eq_of_finitary` as an instance of G3. -/
theorem rfut_iff_Obs_eq_of_finitary' {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (hI : Finitary I) (Γ Γ' : Set W) :
    RFut I Γ Γ' ↔ Obs I Γ = Obs I Γ' := by
  rw [rfut_iff_meetFut, Obs_eq_Min, Obs_eq_Min]
  exact meetFut_iff_min_eq_of_compact (isUpperSet_compl hdown) ((finitary_iff I).1 hI) Γ Γ'

/-- `finSets` is the complement of `infSets`. -/
theorem finSets_compl : (finSets : Set (Set ℕ))ᶜ = infSets := by
  ext s; simp [finSets, infSets]

/-- `finSets_Obs_eq_not_rfut` as an instance of the G3 counterexample (same statement). -/
theorem finSets_Obs_eq_not_rfut' :
    IsIssue finSets ∧ Obs finSets Set.univ = Obs finSets ∅ ∧ (∅ : Set ℕ).Finite ∧
      ¬ RFut finSets Set.univ ∅ := by
  obtain ⟨-, h1, h2, h3⟩ := infSets_counterexample
  refine ⟨isIssue_finSets, ?_, h2, ?_⟩
  · rw [Obs_eq_Min, Obs_eq_Min, finSets_compl]; exact h1
  · rw [rfut_iff_meetFut, finSets_compl]; exact h3

/-- G4 for restriction: `Obs_inter` as an instance. -/
theorem Obs_inter' (I : Issue W) (Γ E : Set W) : Obs I (Γ ∩ E) = Obs I Γ ∩ {S | S ⊆ E} := by
  rw [Obs_eq_Min, Obs_eq_Min]; exact min_inter _ _ _

end Restriction

/-! ## I2. Withdrawal futures (B005.WithdrawalSurvival, on the release's `Cascade.Support`) -/

namespace Withdrawal

open Cascade.Support B005.WithdrawalSurvival

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

variable (base prem q X) in
/-- The excluding catalogues. -/
def ExU : Set (Set P) := {C | Excludes base prem q X C}

theorem isUpperSet_exU : IsUpperSet (ExU base prem q X) := fun _ _ h hC => Excludes.mono hC h

/-- **I2.** The release's supports within `C` are exactly `Min` of the excluding catalogues
inside `C` (definitional, via the release's `IsSupport`). -/
theorem isSupport_iff_mem_min (C S : Set P) :
    IsSupport base prem q X C S ↔ S ∈ Min (ExU base prem q X) C := Iff.rfl

/-- **I2.** Withdrawal futures are meet-futures: `C \ Y = C ∩ Yᶜ`, and every `E` is `(Eᶜ)ᶜ`. -/
theorem futureEquiv_iff_meetFut (C₁ C₂ : Set P) :
    FutureEquiv base prem q X C₁ C₂ ↔ MeetFut (ExU base prem q X) C₁ C₂ := by
  constructor
  · intro h E
    have := h Eᶜ
    rwa [Set.sdiff_eq, Set.sdiff_eq, compl_compl] at this
  · intro h Y
    rw [Set.sdiff_eq, Set.sdiff_eq]
    exact h Yᶜ

/-- **I2, general (no finiteness of the catalogues).** Under min-completeness (every excluding
subcatalogue contains a support), withdrawal futures are equality of supports. -/
theorem futureEquiv_iff_supports_of_minComplete {C₁ C₂ : Set P}
    (h₁ : MinComplete (ExU base prem q X) C₁) (h₂ : MinComplete (ExU base prem q X) C₂) :
    FutureEquiv base prem q X C₁ C₂ ↔
      ∀ S, IsSupport base prem q X C₁ S ↔ IsSupport base prem q X C₂ S := by
  rw [futureEquiv_iff_meetFut, meetFut_iff_min_eq isUpperSet_exU h₁ h₂, Set.ext_iff]
  rfl

/-- `futureEquiv_iff_supports` as an instance of G3 (same statement). -/
theorem futureEquiv_iff_supports' [DecidableEq P] (C₁ C₂ : Finset P) :
    FutureEquiv base prem q X ↑C₁ ↑C₂ ↔
      ∀ S, IsSupport base prem q X ↑C₁ S ↔ IsSupport base prem q X ↑C₂ S :=
  futureEquiv_iff_supports_of_minComplete (minComplete_of_finite _ C₁.finite_toSet)
    (minComplete_of_finite _ C₂.finite_toSet)

/-- `FutureEquiv.supports` as an instance of G2. -/
theorem FutureEquiv.supports' {C₁ C₂ : Set P} (h : FutureEquiv base prem q X C₁ C₂) (S : Set P) :
    IsSupport base prem q X C₁ S → IsSupport base prem q X C₂ S := by
  have := min_eq_of_meetFut ((futureEquiv_iff_meetFut C₁ C₂).1 h)
  intro hS
  rw [isSupport_iff_mem_min, ← this]; exact hS

/-- `isSupport_withdraw_iff` as an instance of G4. -/
theorem isSupport_withdraw_iff' {C Y S : Set P} :
    IsSupport base prem q X (C \ Y) S ↔ IsSupport base prem q X C S ∧ S ⊆ Yᶜ := by
  rw [isSupport_iff_mem_min, Set.sdiff_eq, min_inter]; rfl

/-- `future_needs_finite` as an instance of the general shape `min_eq_not_meetFut_of_noMin`
(same statement). -/
theorem future_needs_finite' :
    (∀ S, IsSupport Set.univ Infinite.prem Infinite.q Set.univ (Set.univ : Set ℕ) S ↔
        IsSupport Set.univ Infinite.prem Infinite.q Set.univ (∅ : Set ℕ) S) ∧
      ¬ FutureEquiv Set.univ Infinite.prem Infinite.q Set.univ (Set.univ : Set ℕ) ∅ := by
  have hnot : ¬ Excludes Set.univ Infinite.prem Infinite.q Set.univ (∅ : Set ℕ) := fun h => by
    obtain ⟨n, hn, -⟩ := (Infinite.excludes_iff ∅).1 h 0; exact hn
  have hmin : ∀ C : Set ℕ,
      Min (ExU Set.univ Infinite.prem Infinite.q Set.univ) C = ∅ := fun C =>
    Set.eq_empty_iff_forall_notMem.2 fun S hS => Infinite.no_support S
      ((isSupport_iff_mem_min C S).2 hS |> fun h => ⟨Set.subset_univ _, h.2.1, h.2.2⟩)
  obtain ⟨h1, h2⟩ := min_eq_not_meetFut_of_noMin (hmin Set.univ) (hmin ∅)
    (show Set.univ ∈ ExU Set.univ Infinite.prem Infinite.q Set.univ from
      Infinite.catalogue_excludes) hnot
  refine ⟨fun S => ?_, fun h => h2 ((futureEquiv_iff_meetFut _ _).1 h)⟩
  rw [isSupport_iff_mem_min, isSupport_iff_mem_min, h1]

end Withdrawal

end B005.MeetFutures
