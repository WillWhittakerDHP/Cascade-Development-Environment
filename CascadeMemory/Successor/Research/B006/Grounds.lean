import Research.B005.MeetFutures
import Cascade.Support
import Organization.Incidence

/-!
# B006 — transition law, grounds families, label loss

Research Lean (not adopted), commission B006, participant formalizer-1, against Cascade 1.0.1
(build 1.0.1+lean4.36.0).  Imports `Research/B005/MeetFutures.lean` (formal-b005-common, ba8da7d3,
unchanged; it imports `WithdrawalSurvival.lean` from d8c33d4a unchanged) for `Min`, `IsMinU`,
`MinComplete`, `minComplete_of_finite`, `infSets`.  `up`, `exImg` are the release's
`Organization.Incidence.up / exImg` (the same ones `B005.HullAccount` uses); `Γ_S` is the release's
`Cascade.Support.fam base prem S`.

* T1: `T_sdiff`, `T_pieces_disjoint`, `T_pieces_subset`, `T_ssubset_iff`, `T_sdiff_needs_nonempty`,
  `compl_exImg`, `T_sdiff_of_up_empty`, `newly_settled_negative`.
* T2: `Dset`, `D`; (a) `mem_up_fam_iff`, `mem_up_fam_iff_excludes`, `Dset_eq_excludes`,
  `mem_min_Dset_iff_isSupport`; (b) `Dset_upward`, `D_upward`; (c) `Min_D_subset`;
  (d) `Min_D_subset_Min_union`, `Min_D_eq_of_minComplete`, `Min_D_eq_of_minComplete_each`,
  with `Min_D_eq_needs_hyp`, `each_not_D`, `D_not_each` (the two hypotheses are independent and one
  is needed); (e) `Recovers`, `recovers_of_minComplete`, `recovers_of_finite`,
  `mem_D_iff_of_minComplete_each`, `recovery_fails_infinite`; (f) `LabelLoss.*`.
* Realization: `realize_Dset` — every family of upward-closed families is the `Dset` of some model.
* T3: `D_eq_of_sameIssue`, `D_eq_of_sameIssue_withdraw`, `SameIssue.*`, `up_eq_setOf_Dset`,
  `up_eq_of_Dset_eq`, `up_eq_of_minDset`, `up_eq_of_minDset_eq`.
-/

namespace B006.Grounds

open Organization.Incidence Cascade.Support B005.MeetFutures

/-! ## T1. Transition law -/

section Transition
variable {M A : Type} (R : M → A → Prop)

theorem mem_up (Γ : Set M) (a : A) : a ∈ up R Γ ↔ ∀ m ∈ Γ, R m a := Iff.rfl
theorem mem_exImg (Γ : Set M) (a : A) :
    a ∈ exImg R Γ ↔ ∃ m ∈ Γ, R m a := Iff.rfl

theorem up_anti {Γ Γ' : Set M} (h : Γ' ⊆ Γ) : up R Γ ⊆ up R Γ' :=
  fun _ ha _ hm => ha (h hm)

theorem exImg_mono {Γ Γ' : Set M} (h : Γ' ⊆ Γ) : exImg R Γ' ⊆ exImg R Γ :=
  fun _ ⟨m, hm, hr⟩ => ⟨m, h hm, hr⟩

theorem up_subset_exImg {Γ : Set M} (h : Γ.Nonempty) : up R Γ ⊆ exImg R Γ :=
  fun _ ha => let ⟨m, hm⟩ := h; ⟨m, hm, ha hm⟩

/-- The undecided responses: possibly but not uniformly acceptable (`P Γ \ W Γ`). -/
def T (Γ : Set M) : Set A := exImg R Γ \ up R Γ

/-- **T1.** Transition law: what a nonempty `Γ' ⊆ Γ` newly settles. -/
theorem T_sdiff {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    T R Γ \ T R Γ' = (up R Γ' \ up R Γ) ∪ (exImg R Γ \ exImg R Γ') := by
  have h1 := up_anti R hsub
  have h2 := exImg_mono R hsub
  have h3 := up_subset_exImg R hne
  ext a
  simp only [T, Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨⟨hP, hW⟩, hn⟩
    by_cases hP' : a ∈ exImg R Γ'
    · exact Or.inl ⟨by by_contra hW'; exact hn ⟨hP', hW'⟩, hW⟩
    · exact Or.inr ⟨hP, hP'⟩
  · rintro (⟨hW', hW⟩ | ⟨hP, hP'⟩)
    · exact ⟨⟨h2 (h3 hW'), hW⟩, fun h => h.2 hW'⟩
    · exact ⟨⟨hP, fun hW => hP' (h3 (h1 hW))⟩, fun h => hP' h.1⟩

/-- **T1.** The two pieces are disjoint (only `Γ'` nonempty is used). -/
theorem T_pieces_disjoint {Γ' : Set M} (Γ : Set M) (hne : Γ'.Nonempty) :
    Disjoint (up R Γ' \ up R Γ) (exImg R Γ \ exImg R Γ') :=
  Set.disjoint_left.2 fun _ h h' => h'.2 (up_subset_exImg R hne h.1)

/-- **T1.** Both pieces lie in `T Γ`. -/
theorem T_pieces_subset {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    up R Γ' \ up R Γ ⊆ T R Γ ∧ exImg R Γ \ exImg R Γ' ⊆ T R Γ := by
  have := T_sdiff R hsub hne
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h : a ∈ T R Γ \ T R Γ' := by rw [this]; exact Or.inl ha
    exact h.1
  · have h : a ∈ T R Γ \ T R Γ' := by rw [this]; exact Or.inr ha
    exact h.1

/-- `T` is monotone along shrinking (no nonemptiness needed). -/
theorem T_mono {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) : T R Γ' ⊆ T R Γ :=
  fun _ ⟨hP, hW⟩ => ⟨exImg_mono R hsub hP, fun h => hW (up_anti R hsub h)⟩

theorem ssub_iff {α : Type} {X Y : Set α} (h : X ⊆ Y) : X ⊂ Y ↔ (Y \ X).Nonempty := by
  rw [Set.ssubset_iff_of_subset h]
  exact ⟨fun ⟨x, hx, hx'⟩ => ⟨x, hx, hx'⟩, fun ⟨x, hx, hx'⟩ => ⟨x, hx, hx'⟩⟩

/-- **T1, corollary.** -/
theorem T_ssubset_iff {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    T R Γ' ⊂ T R Γ ↔ up R Γ ⊂ up R Γ' ∨ exImg R Γ' ⊂ exImg R Γ := by
  rw [ssub_iff (T_mono R hsub), ssub_iff (up_anti R hsub), ssub_iff (exImg_mono R hsub),
    T_sdiff R hsub hne, Set.union_nonempty]

/-- **T1, negative side**, every `Γ` including `∅`. -/
theorem compl_exImg (Γ : Set M) : (exImg R Γ)ᶜ = up (fun m a => ¬ R m a) Γ := by
  ext a
  simp only [Set.mem_compl_iff, mem_exImg, mem_up, not_exists, not_and]

/-- **T1, all-negative.** If nothing is uniformly acceptable on `Γ' ⊆ Γ`, then `up R Γ = ∅` too and
what is newly settled is exactly what becomes uniformly unacceptable: `up (¬R) Γ' \ up (¬R) Γ`.
No nonemptiness needed. -/
theorem T_sdiff_of_up_empty {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hW' : up R Γ' = ∅) :
    up R Γ = ∅ ∧
      T R Γ \ T R Γ' = up (fun m a => ¬ R m a) Γ' \ up (fun m a => ¬ R m a) Γ := by
  have hW : up R Γ = ∅ := Set.eq_empty_of_subset_empty (hW' ▸ up_anti R hsub)
  refine ⟨hW, ?_⟩
  rw [← compl_exImg, ← compl_exImg]
  ext a
  simp only [T, hW, hW', Set.sdiff_empty, Set.mem_sdiff, Set.mem_compl_iff, not_not]
  tauto

/-- The same, under the brief's two hypotheses: every newly settled response is settled
negatively on `Γ'`. -/
theorem newly_settled_negative {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (_hW : up R Γ = ∅)
    (hW' : up R Γ' = ∅) :
    T R Γ \ T R Γ' ⊆ up (fun m a => ¬ R m a) Γ' := by
  intro a ha
  rw [(T_sdiff_of_up_empty R hsub hW').2] at ha
  exact ha.1

end Transition

/-- One situation, one response, never acceptable. -/
def Rnone : Unit → Unit → Prop := fun _ _ => False

/-- **T1, boundary.** Nonemptiness of `Γ'` is needed: for `Rnone`, `Γ = univ`, `Γ' = ∅`, the law,
the inclusion of the first piece and the corollary all fail. -/
theorem T_sdiff_needs_nonempty :
    T Rnone Set.univ \ T Rnone ∅ ≠
        (up Rnone ∅ \ up Rnone Set.univ) ∪ (exImg Rnone Set.univ \ exImg Rnone ∅) ∧
      ¬ (up Rnone ∅ \ up Rnone Set.univ ⊆ T Rnone Set.univ) ∧
      ¬ (T Rnone ∅ ⊂ T Rnone Set.univ ↔
          up Rnone Set.univ ⊂ up Rnone ∅ ∨ exImg Rnone ∅ ⊂ exImg Rnone Set.univ) := by
  have hT : T Rnone Set.univ = ∅ := by
    ext a; simp [T, Rnone, mem_exImg]
  have hW : up Rnone Set.univ = ∅ := by
    ext a; simp [Rnone, mem_up]
  have hW0 : up Rnone ∅ = Set.univ := by
    ext a; simp [mem_up]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : () ∈ (up Rnone ∅ \ up Rnone Set.univ) ∪ (exImg Rnone Set.univ \ exImg Rnone ∅) := by
      rw [hW, hW0]; exact Or.inl ⟨trivial, id⟩
    rw [← h, hT] at this
    exact this.1
  · intro h
    have := h (show () ∈ up Rnone ∅ \ up Rnone Set.univ by rw [hW, hW0]; exact ⟨trivial, id⟩)
    rw [hT] at this; exact this
  · intro h
    have := h.2 (Or.inl (by rw [hW, hW0]; exact Set.empty_ssubset.2 ⟨(), trivial⟩))
    rw [hT] at this
    exact (Set.ssubset_iff_subset_ne.1 this).2 (Set.subset_empty_iff.1 this.1)

/-! ## T2. Grounds families -/

section Grounds
variable {M A P' : Type} (R : M → A → Prop) (base : Set M) (prem : P' → M → Prop) (C : Set P')

/-- Premise sets within `C` that warrant `a`: `a ∈ up R Γ_S`, `Γ_S = fam base prem S`. -/
def Dset (a : A) : Set (Set P') := {S | S ⊆ C ∧ a ∈ up R (fam base prem S)}

/-- Premise sets within `C` that warrant some response. -/
def D : Set (Set P') := ⋃ a, Dset R base prem C a

variable {R base prem C}

theorem mem_Dset {a : A} {S : Set P'} :
    S ∈ Dset R base prem C a ↔ S ⊆ C ∧ a ∈ up R (fam base prem S) := Iff.rfl

theorem mem_D {S : Set P'} : S ∈ D R base prem C ↔ ∃ a, S ∈ Dset R base prem C a :=
  Set.mem_iUnion

theorem mem_D_iff_nonempty {S : Set P'} :
    S ∈ D R base prem C ↔ S ⊆ C ∧ (up R (fam base prem S)).Nonempty :=
  ⟨fun h => let ⟨a, hS, ha⟩ := mem_D.1 h; ⟨hS, a, ha⟩,
   fun ⟨hS, a, ha⟩ => mem_D.2 ⟨a, hS, ha⟩⟩

variable (R base prem) in
/-- **T2(a).** Exclusion equivalence. -/
theorem mem_up_fam_iff (S : Set P') (a : A) :
    a ∈ up R (fam base prem S) ↔ ¬ ∃ m ∈ base, ¬ R m a ∧ ∀ p ∈ S, prem p m := by
  constructor
  · rintro h ⟨m, hm, hn, hS⟩
    exact hn (h (show m ∈ fam base prem S from ⟨hm, hS⟩))
  · intro h m hm
    by_contra hn
    exact h ⟨m, hm.1, hn, hm.2⟩

variable (R base prem) in
/-- **T2(a), bridge.** Response `a` is warranted by `S` iff `S` excludes, in the release's sense,
the value `False` of the question `m ↦ R m a`. -/
theorem mem_up_fam_iff_excludes (S : Set P') (a : A) :
    a ∈ up R (fam base prem S) ↔ Excludes base prem (fun m => R m a) {False} S := by
  constructor
  · intro h m hm hF
    exact cast (Set.mem_singleton_iff.1 hF) (h hm)
  · intro h m hm
    by_contra hn
    exact h m hm (Set.mem_singleton_iff.2 (eq_false hn))

variable (R base prem C) in
theorem Dset_eq_excludes (a : A) :
    Dset R base prem C a = {S | S ⊆ C ∧ Excludes base prem (fun m => R m a) {False} S} := by
  ext S
  exact and_congr_right fun _ => mem_up_fam_iff_excludes R base prem S a

variable (R base prem C) in
/-- **T2(a).** The minimal members of `Dset a` within `C` are exactly the release's supports, in the
catalogue `C`, of the exclusion of `False` for the question `m ↦ R m a`. -/
theorem mem_min_Dset_iff_isSupport (a : A) (S : Set P') :
    S ∈ Min (Dset R base prem C a) C ↔ IsSupport base prem (fun m => R m a) {False} C S := by
  constructor
  · rintro ⟨hSC, ⟨-, hx⟩, hmin⟩
    exact ⟨hSC, (mem_up_fam_iff_excludes R base prem S a).1 hx, fun T hT hTx =>
      hmin T hT ⟨hT.subset.trans hSC, (mem_up_fam_iff_excludes R base prem T a).2 hTx⟩⟩
  · rintro ⟨hSC, hx, hmin⟩
    exact ⟨hSC, ⟨hSC, (mem_up_fam_iff_excludes R base prem S a).2 hx⟩, fun T hT hTD =>
      hmin T hT ((mem_up_fam_iff_excludes R base prem T a).1 hTD.2)⟩

/-- **T2(b).** `Dset a` is upward closed within `C`. -/
theorem Dset_upward {a : A} {S T : Set P'} (hST : S ⊆ T) (hTC : T ⊆ C)
    (hS : S ∈ Dset R base prem C a) : T ∈ Dset R base prem C a :=
  ⟨hTC, fun _ hm => hS.2 ⟨hm.1, fun p hp => hm.2 p (hST hp)⟩⟩

/-- **T2(b).** `D` is upward closed within `C`. -/
theorem D_upward {S T : Set P'} (hST : S ⊆ T) (hTC : T ⊆ C) (hS : S ∈ D R base prem C) :
    T ∈ D R base prem C := by
  obtain ⟨a, ha⟩ := mem_D.1 hS
  exact mem_D.2 ⟨a, Dset_upward hST hTC ha⟩

/-- **T2(c).** No hypothesis: a minimal grounds set is a minimal grounds set for some response. -/
theorem Min_D_subset : Min (D R base prem C) C ⊆ ⋃ a, Min (Dset R base prem C a) C := by
  rintro S ⟨hSC, hSD, hmin⟩
  obtain ⟨a, ha⟩ := mem_D.1 hSD
  exact Set.mem_iUnion.2 ⟨a, hSC, ha, fun T hT hTa => hmin T hT (mem_D.2 ⟨a, hTa⟩)⟩

/-- **T2(d), one inclusion, no hypothesis.** -/
theorem Min_D_subset_Min_union :
    Min (D R base prem C) C ⊆ Min (⋃ a, Min (Dset R base prem C a) C) C := by
  intro S hS
  refine ⟨hS.1, Min_D_subset hS, fun T hT hTU => hS.2.2 T hT ?_⟩
  obtain ⟨a, haT⟩ := Set.mem_iUnion.1 hTU
  exact mem_D.2 ⟨a, haT.2.1⟩

/-- **T2(d)** under `MinComplete D C`. -/
theorem Min_D_eq_of_minComplete (hc : MinComplete (D R base prem C) C) :
    Min (D R base prem C) C = Min (⋃ a, Min (Dset R base prem C a) C) C := by
  refine Set.Subset.antisymm Min_D_subset_Min_union ?_
  rintro S ⟨hSC, hSU, hmin⟩
  obtain ⟨a, haS⟩ := Set.mem_iUnion.1 hSU
  refine ⟨hSC, mem_D.2 ⟨a, haS.2.1⟩, fun T hT hTD => ?_⟩
  obtain ⟨S0, hS0T, hS0⟩ := hc T (hT.subset.trans hSC) hTD
  exact hmin S0 (hS0T.trans_ssubset hT)
    (Min_D_subset ⟨hS0T.trans (hT.subset.trans hSC), hS0⟩)

/-- **T2(d)** under per-response `MinComplete (Dset a) C` for every `a` (a different hypothesis:
see `each_not_D`, `D_not_each`). -/
theorem Min_D_eq_of_minComplete_each (hc : ∀ a, MinComplete (Dset R base prem C a) C) :
    Min (D R base prem C) C = Min (⋃ a, Min (Dset R base prem C a) C) C := by
  refine Set.Subset.antisymm Min_D_subset_Min_union ?_
  rintro S ⟨hSC, hSU, hmin⟩
  obtain ⟨a, haS⟩ := Set.mem_iUnion.1 hSU
  refine ⟨hSC, mem_D.2 ⟨a, haS.2.1⟩, fun T hT hTD => ?_⟩
  obtain ⟨b, hb⟩ := mem_D.1 hTD
  obtain ⟨S0, hS0T, hS0⟩ := hc b T (hT.subset.trans hSC) hb
  exact hmin S0 (hS0T.trans_ssubset hT)
    (Set.mem_iUnion.2 ⟨b, hS0T.trans (hT.subset.trans hSC), hS0⟩)

/-- Recovery of membership from minimal members, within `C`. -/
def Recovers (U : Set (Set P')) (C : Set P') : Prop := ∀ S ⊆ C, S ∈ U ↔ ∃ N ∈ Min U C, N ⊆ S

/-- **T2(e).** Recovery under `MinComplete D C`. -/
theorem recovers_of_minComplete (hc : MinComplete (D R base prem C) C) :
    Recovers (D R base prem C) C := by
  intro S hSC
  constructor
  · intro hS
    obtain ⟨N, hNS, hN⟩ := hc S hSC hS
    exact ⟨N, ⟨hNS.trans hSC, hN⟩, hNS⟩
  · rintro ⟨N, hN, hNS⟩
    exact D_upward hNS hSC hN.2.1

/-- **T2(e).** Recovery for a finite catalogue. -/
theorem recovers_of_finite (hC : C.Finite) : Recovers (D R base prem C) C :=
  recovers_of_minComplete (minComplete_of_finite _ hC)

/-- **T2(e), labelled.** Under per-response min-completeness, `S ∈ D` iff some minimal grounds set
of some response lies in `S`. -/
theorem mem_D_iff_of_minComplete_each (hc : ∀ a, MinComplete (Dset R base prem C a) C)
    {S : Set P'} (hSC : S ⊆ C) :
    S ∈ D R base prem C ↔ ∃ a, ∃ N ∈ Min (Dset R base prem C a) C, N ⊆ S := by
  constructor
  · intro hS
    obtain ⟨a, ha⟩ := mem_D.1 hS
    obtain ⟨N, hNS, hN⟩ := hc a S hSC ha
    exact ⟨a, N, ⟨hNS.trans hSC, hN⟩, hNS⟩
  · rintro ⟨a, N, hN, hNS⟩
    exact mem_D.2 ⟨a, Dset_upward hNS hSC hN.2.1⟩

end Grounds

/-! ### Realization: every family of upward-closed families is a `Dset` -/

section Realize
variable {A P' : Type} (U : A → Set (Set P'))

/-- Situations: a response `b` paired with a premise set `m` outside `U b`. -/
def rBase : Set (A × Set P') := {x | x.2 ∉ U x.1}
/-- A situation satisfies the premises it lists. -/
def rPrem : P' → A × Set P' → Prop := fun p x => p ∈ x.2
/-- The situation `(b, m)` rejects `b` only. -/
def rR : A × Set P' → A → Prop := fun x a => x.1 ≠ a

theorem realize_up (hU : ∀ a, IsUpperSet (U a)) (S : Set P') (a : A) :
    a ∈ up rR (fam (rBase U) rPrem S) ↔ S ∈ U a := by
  constructor
  · intro h
    by_contra hS
    exact h (show ((a, S) : A × Set P') ∈ fam (rBase U) rPrem S from ⟨hS, fun _ hp => hp⟩) rfl
  · intro hS x hx
    show x.1 ≠ a
    intro he
    apply hx.1
    rw [he]
    exact hU a (fun p hp => hx.2 p hp) hS

theorem realize_Dset (hU : ∀ a, IsUpperSet (U a)) (C : Set P') (a : A) :
    Dset rR (rBase U) rPrem C a = {S | S ⊆ C ∧ S ∈ U a} := by
  ext S
  exact and_congr_right fun _ => realize_up U hU S a

theorem realize_Dset_univ (hU : ∀ a, IsUpperSet (U a)) (a : A) :
    Dset rR (rBase U) rPrem Set.univ a = U a := by
  rw [realize_Dset U hU]
  ext S
  exact ⟨fun h => h.2, fun h => ⟨Set.subset_univ _, h⟩⟩

theorem realize_D_univ (hU : ∀ a, IsUpperSet (U a)) :
    D rR (rBase U) rPrem Set.univ = ⋃ a, U a := by
  unfold D
  simp only [realize_Dset_univ U hU]

end Realize

/-! ### T2(e): equal minimal families, no recovery (infinite catalogue) -/

/-- One response, warranted exactly by the infinite premise sets of `ℕ`. -/
def Uinf : Unit → Set (Set ℕ) := fun _ => infSets

theorem Uinf_upper : ∀ a, IsUpperSet (Uinf a) := fun _ => isUpperSet_infSets

theorem D_inf : D rR (rBase Uinf) rPrem Set.univ = infSets := by
  rw [realize_D_univ Uinf Uinf_upper]
  ext S
  simp [Uinf]

/-- **T2(e), separation.** On the catalogue `ℕ`, `D` is nonempty, `Min D = ∅` and
`Min (⋃ Min Dset) = ∅`, so the two minimal families agree; yet the verdict `univ ∈ D` is not
recovered by any minimal member. -/
theorem recovery_fails_infinite :
    (D rR (rBase Uinf) rPrem Set.univ).Nonempty ∧
      Min (D rR (rBase Uinf) rPrem Set.univ) Set.univ = ∅ ∧
      Min (⋃ a, Min (Dset rR (rBase Uinf) rPrem Set.univ a) Set.univ) Set.univ = ∅ ∧
      Set.univ ∈ D rR (rBase Uinf) rPrem Set.univ ∧
      (¬ ∃ N ∈ Min (D rR (rBase Uinf) rPrem Set.univ) Set.univ, N ⊆ Set.univ) ∧
      ¬ Recovers (D rR (rBase Uinf) rPrem Set.univ) Set.univ := by
  have hU : Set.univ ∈ D rR (rBase Uinf) rPrem Set.univ := by
    rw [D_inf]; exact Set.infinite_univ
  have hmin : Min (D rR (rBase Uinf) rPrem Set.univ) Set.univ = ∅ := by
    rw [D_inf]; exact min_infSets _
  have hmin' : ∀ a, Min (Dset rR (rBase Uinf) rPrem Set.univ a) Set.univ = ∅ := by
    intro a; rw [realize_Dset_univ Uinf Uinf_upper]; exact min_infSets _
  refine ⟨⟨_, hU⟩, hmin, ?_, hU, ?_, ?_⟩
  · simp only [hmin', Set.iUnion_empty]
    exact Set.eq_empty_iff_forall_notMem.2 fun S hS => hS.2.1
  · rw [hmin]; rintro ⟨N, hN, -⟩; exact hN
  · intro h
    obtain ⟨N, hN, -⟩ := (h Set.univ subset_rfl).1 hU
    rw [hmin] at hN; exact hN

/-! ### T2(d): the hypotheses are needed, and independent -/

/-- `false ↦` infinite sets, `true ↦ {univ}`. -/
def Uneed : Bool → Set (Set ℕ) := fun b => if b then {S | Set.univ ⊆ S} else infSets

theorem Uneed_upper : ∀ a, IsUpperSet (Uneed a) := by
  intro b
  cases b
  · exact isUpperSet_infSets
  · exact fun S T hST hS => hS.trans hST

/-- **T2(d) needs a hypothesis.** Here `univ` is the unique minimal grounds set for `true` and is
minimal in `⋃ Min Dset`, but it is not minimal in `D` (which has no minimal member). -/
theorem Min_D_eq_needs_hyp :
    Set.univ ∈ Min (⋃ a, Min (Dset rR (rBase Uneed) rPrem Set.univ a) Set.univ) Set.univ ∧
      Set.univ ∉ Min (D rR (rBase Uneed) rPrem Set.univ) Set.univ := by
  have hD : ∀ a, Dset rR (rBase Uneed) rPrem Set.univ a = Uneed a :=
    realize_Dset_univ Uneed Uneed_upper
  have hT : Set.univ ∈ Min (Dset rR (rBase Uneed) rPrem Set.univ true) Set.univ := by
    rw [hD]
    refine ⟨subset_rfl, show Set.univ ⊆ Set.univ from subset_rfl, fun T hT hTU => ?_⟩
    exact (Set.ssubset_iff_subset_ne.1 hT).2 (Set.univ_subset_iff.1 hTU)
  have hF : Min (Dset rR (rBase Uneed) rPrem Set.univ false) Set.univ = ∅ := by
    rw [hD]; exact min_infSets _
  refine ⟨⟨subset_rfl, Set.mem_iUnion.2 ⟨true, hT⟩, fun T hT hTU => ?_⟩, ?_⟩
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hTU
    cases b
    · rw [hF] at hb; exact hb
    · rw [hD] at hb
      exact (Set.ssubset_iff_subset_ne.1 hT).2 (Set.univ_subset_iff.1 hb.2.1)
  · rintro ⟨-, -, hmin⟩
    have hsub : Set.univ \ {0} ⊂ (Set.univ : Set ℕ) :=
      Set.sdiff_singleton_ssubset.2 (Set.mem_univ 0)
    apply hmin _ hsub
    rw [mem_D]
    refine ⟨false, ?_⟩
    rw [hD]
    exact Set.infinite_univ.sdiff (Set.finite_singleton 0)

/-- Response `n` is warranted exactly by the premise sets containing the tail `[n, ∞)`. -/
def Utail : ℕ → Set (Set ℕ) := fun n => {S | Set.Ici n ⊆ S}

theorem Utail_upper : ∀ a, IsUpperSet (Utail a) := fun _ _ _ hST hS => hS.trans hST

/-- **Per-response min-completeness does not give `MinComplete D`.** -/
theorem each_not_D :
    (∀ a, MinComplete (Dset rR (rBase Utail) rPrem Set.univ a) Set.univ) ∧
      ¬ MinComplete (D rR (rBase Utail) rPrem Set.univ) Set.univ := by
  have hD : ∀ a, Dset rR (rBase Utail) rPrem Set.univ a = Utail a :=
    realize_Dset_univ Utail Utail_upper
  refine ⟨fun n T _ hT => ?_, fun hc => ?_⟩
  · rw [hD] at hT ⊢
    refine ⟨Set.Ici n, hT, show Set.Ici n ⊆ Set.Ici n from subset_rfl, fun V hV hVU => ?_⟩
    exact (Set.ssubset_iff_subset_ne.1 hV).2 (Set.Subset.antisymm hV.subset hVU)
  · have huniv : Set.univ ∈ D rR (rBase Utail) rPrem Set.univ :=
      mem_D.2 ⟨0, by rw [hD]; exact Set.subset_univ _⟩
    obtain ⟨S, -, hSD, hmin⟩ := hc Set.univ subset_rfl huniv
    obtain ⟨n, hn⟩ := mem_D.1 hSD
    rw [hD] at hn
    have hnS : n ∈ S := hn (Set.mem_Ici.2 le_rfl)
    apply hmin (S \ {n}) (Set.sdiff_singleton_ssubset.2 hnS)
    refine mem_D.2 ⟨n + 1, ?_⟩
    rw [hD]
    intro k hk
    exact ⟨hn (Set.mem_Ici.2 (Nat.le_of_succ_le hk)),
      fun h => by
        rw [Set.mem_singleton_iff] at h
        subst h
        exact absurd (Set.mem_Ici.1 hk) (by omega)⟩

/-- `false ↦` infinite sets, `true ↦` nonempty sets. -/
def Unon : Bool → Set (Set ℕ) := fun b => if b then {S | S.Nonempty} else infSets

theorem Unon_upper : ∀ a, IsUpperSet (Unon a) := by
  intro b
  cases b
  · exact isUpperSet_infSets
  · exact fun S T hST hS => Set.Nonempty.mono hST hS

/-- **`MinComplete D` does not give per-response min-completeness.** -/
theorem D_not_each :
    MinComplete (D rR (rBase Unon) rPrem Set.univ) Set.univ ∧
      ¬ MinComplete (Dset rR (rBase Unon) rPrem Set.univ false) Set.univ := by
  have hD : ∀ a, Dset rR (rBase Unon) rPrem Set.univ a = Unon a :=
    realize_Dset_univ Unon Unon_upper
  have hDD : ∀ S, S ∈ D rR (rBase Unon) rPrem Set.univ ↔ S.Nonempty := by
    intro S
    rw [mem_D]
    constructor
    · rintro ⟨b, hb⟩
      rw [hD] at hb
      cases b
      · exact Set.Infinite.nonempty hb
      · exact hb
    · intro h; exact ⟨true, by rw [hD]; exact h⟩
  refine ⟨fun T _ hT => ?_, fun hc => ?_⟩
  · obtain ⟨x, hx⟩ := (hDD T).1 hT
    refine ⟨{x}, Set.singleton_subset_iff.2 hx, (hDD _).2 (Set.singleton_nonempty x),
      fun V hV hVD => ?_⟩
    obtain ⟨y, hy⟩ := (hDD V).1 hVD
    have hyx : y = x := hV.subset hy
    subst hyx
    exact (Set.ssubset_iff_subset_ne.1 hV).2
      (Set.Subset.antisymm hV.subset (Set.singleton_subset_iff.2 hy))
  · obtain ⟨S, -, hS⟩ := hc Set.univ subset_rfl (by rw [hD]; exact Set.infinite_univ)
    rw [hD] at hS
    exact not_isMinU_infSets S hS

/-! ### T2(f): label loss -/

namespace LabelLoss

inductive Prem | p | q
  deriving DecidableEq

inductive Resp | a | b
  deriving DecidableEq

/-- A situation records whether `p` holds and whether `q` holds. -/
def prem : Prem → Bool × Bool → Prop
  | .p, m => m.1 = true
  | .q, m => m.2 = true

/-- `a` is acceptable where `p` holds; `b` where both hold. -/
def R : Bool × Bool → Resp → Prop
  | m, .a => m.1 = true
  | m, .b => m.1 = true ∧ m.2 = true

theorem up_a (S : Set Prem) : Resp.a ∈ up R (fam Set.univ prem S) ↔ Prem.p ∈ S := by
  constructor
  · intro h
    by_contra hp
    have hm : ((false, true) : Bool × Bool) ∈ fam Set.univ prem S :=
      ⟨trivial, fun x hx => by
        cases x with
        | p => exact absurd hx hp
        | q => rfl⟩
    exact Bool.false_ne_true (h hm)
  · intro hp m hm
    exact hm.2 .p hp

theorem up_b (S : Set Prem) :
    Resp.b ∈ up R (fam Set.univ prem S) ↔ Prem.p ∈ S ∧ Prem.q ∈ S := by
  constructor
  · intro h
    by_cases hp : Prem.p ∈ S
    · refine ⟨hp, ?_⟩
      by_contra hq
      have hm : ((true, false) : Bool × Bool) ∈ fam Set.univ prem S :=
        ⟨trivial, fun x hx => by
          cases x with
          | p => rfl
          | q => exact absurd hx hq⟩
      exact Bool.false_ne_true (h hm).2
    · have hm : ((false, true) : Bool × Bool) ∈ fam Set.univ prem S :=
        ⟨trivial, fun x hx => by
          cases x with
          | p => exact absurd hx hp
          | q => rfl⟩
      exact (Bool.false_ne_true (h hm).1).elim
  · rintro ⟨hp, hq⟩ m hm
    exact ⟨hm.2 .p hp, hm.2 .q hq⟩

/-- Nothing else warrants anything: every warranted response needs `p`. -/
theorem warranted_needs_p (S : Set Prem) (x : Resp) (h : x ∈ up R (fam Set.univ prem S)) :
    Prem.p ∈ S := by
  cases x
  · exact (up_a S).1 h
  · exact ((up_b S).1 h).1

theorem min_principal {α : Type} {K C : Set α} (hK : K ⊆ C) :
    Min {S | S ⊆ C ∧ K ⊆ S} C = {K} := by
  ext S
  constructor
  · rintro ⟨-, ⟨-, hKS⟩, hmin⟩
    by_contra hne
    exact hmin K (Set.ssubset_iff_subset_ne.2 ⟨hKS, fun h => hne h.symm⟩) ⟨hK, subset_rfl⟩
  · rintro rfl
    exact ⟨hK, ⟨hK, subset_rfl⟩, fun T hT hTD =>
      (Set.ssubset_iff_subset_ne.1 hT).2 (Set.Subset.antisymm hT.subset hTD.2)⟩

theorem Dset_a (C : Set Prem) :
    Dset R Set.univ prem C .a = {S | S ⊆ C ∧ {Prem.p} ⊆ S} := by
  ext S
  exact and_congr_right fun _ => (up_a S).trans Set.singleton_subset_iff.symm

theorem Dset_b (C : Set Prem) :
    Dset R Set.univ prem C .b = {S | S ⊆ C ∧ {Prem.p, Prem.q} ⊆ S} := by
  ext S
  refine and_congr_right fun _ => (up_b S).trans ?_
  rw [Set.insert_subset_iff, Set.singleton_subset_iff]

theorem D_eq (C : Set Prem) : D R Set.univ prem C = Dset R Set.univ prem C .a := by
  ext S
  rw [mem_D]
  constructor
  · rintro ⟨x, hx⟩
    cases x
    · exact hx
    · exact ⟨hx.1, (up_a S).2 ((up_b S).1 hx.2).1⟩
  · exact fun h => ⟨.a, h⟩

/-- `{p}` is the unique (release) support for `a` in the catalogue `univ = {p, q}`. -/
theorem support_a (S : Set Prem) :
    IsSupport Set.univ prem (fun m => R m .a) {False} Set.univ S ↔ S = {Prem.p} := by
  rw [← mem_min_Dset_iff_isSupport, Dset_a, min_principal (Set.subset_univ _)]
  rfl

/-- `{p, q}` is the unique (release) support for `b`. -/
theorem support_b (S : Set Prem) :
    IsSupport Set.univ prem (fun m => R m .b) {False} Set.univ S ↔ S = {Prem.p, Prem.q} := by
  rw [← mem_min_Dset_iff_isSupport, Dset_b, min_principal (Set.subset_univ _)]
  rfl

theorem min_D (C : Set Prem) (hp : Prem.p ∈ C) :
    Min (D R Set.univ prem C) C = {{Prem.p}} := by
  rw [D_eq, Dset_a]
  exact min_principal (Set.singleton_subset_iff.2 hp)

/-- **T2(f), label loss.** On the catalogue `{p, q}`, `Min D = {{p}}`.  Withdrawing `q`: `Min D` is
unchanged, the `D`-verdict is kept, `a` is kept, and `b` is lost. -/
theorem label_loss :
    Min (D R Set.univ prem Set.univ) Set.univ = {{Prem.p}} ∧
      Min (D R Set.univ prem (Set.univ \ {Prem.q})) (Set.univ \ {Prem.q}) = {{Prem.p}} ∧
      Set.univ ∈ D R Set.univ prem Set.univ ∧
      Set.univ \ {Prem.q} ∈ D R Set.univ prem (Set.univ \ {Prem.q}) ∧
      Set.univ ∈ Dset R Set.univ prem Set.univ .a ∧
      Set.univ \ {Prem.q} ∈ Dset R Set.univ prem (Set.univ \ {Prem.q}) .a ∧
      Set.univ ∈ Dset R Set.univ prem Set.univ .b ∧
      Set.univ \ {Prem.q} ∉ Dset R Set.univ prem (Set.univ \ {Prem.q}) .b := by
  have hpq : Prem.p ∈ (Set.univ \ {Prem.q} : Set Prem) := ⟨trivial, by simp⟩
  have ha : Set.univ \ {Prem.q} ∈ Dset R Set.univ prem (Set.univ \ {Prem.q}) .a := by
    rw [Dset_a]; exact ⟨subset_rfl, Set.singleton_subset_iff.2 hpq⟩
  refine ⟨min_D _ trivial, min_D _ hpq, ?_, ?_, ?_, ha, ?_, ?_⟩
  · rw [D_eq, Dset_a]; exact ⟨subset_rfl, Set.subset_univ _⟩
  · rw [D_eq]; exact ha
  · rw [Dset_a]; exact ⟨subset_rfl, Set.subset_univ _⟩
  · rw [Dset_b]; exact ⟨subset_rfl, Set.subset_univ _⟩
  · rw [Dset_b]
    rintro ⟨-, h⟩
    exact (h (show Prem.q ∈ ({Prem.p, Prem.q} : Set Prem) by simp)).2 rfl

end LabelLoss

/-! ## T3. Same issue, same grounds, different answers -/

section SameIssue
variable {M A P' : Type} {base : Set M} {prem : P' → M → Prop}

/-- **T3.** If `R₁`, `R₂` agree on which subfamilies of `base` have a uniformly acceptable response,
they have the same grounds family `D` on every catalogue. -/
theorem D_eq_of_sameIssue {R₁ R₂ : M → A → Prop}
    (h : ∀ Δ ⊆ base, (∃ a, ∀ m ∈ Δ, R₁ m a) ↔ (∃ a, ∀ m ∈ Δ, R₂ m a)) (C : Set P') :
    D R₁ base prem C = D R₂ base prem C := by
  ext S
  rw [mem_D_iff_nonempty, mem_D_iff_nonempty]
  refine and_congr_right fun _ => ?_
  exact h (fam base prem S) (fun _ hm => hm.1)

/-- **T3**, on every subcatalogue `C \ Y`. -/
theorem D_eq_of_sameIssue_withdraw {R₁ R₂ : M → A → Prop}
    (h : ∀ Δ ⊆ base, (∃ a, ∀ m ∈ Δ, R₁ m a) ↔ (∃ a, ∀ m ∈ Δ, R₂ m a)) (C Y : Set P') :
    D R₁ base prem (C \ Y) = D R₂ base prem (C \ Y) :=
  D_eq_of_sameIssue h (C \ Y)

/-- **T3, positive (immediate).** The labelled family determines `S ↦ up R Γ_S` on `S ⊆ C`. -/
theorem up_eq_setOf_Dset (R : M → A → Prop) (C : Set P') {S : Set P'} (hSC : S ⊆ C) :
    up R (fam base prem S) = {a | S ∈ Dset R base prem C a} := by
  ext a
  exact ⟨fun h => ⟨hSC, h⟩, fun h => h.2⟩

theorem up_eq_of_Dset_eq {R₁ R₂ : M → A → Prop} {C : Set P'}
    (h : ∀ a, Dset R₁ base prem C a = Dset R₂ base prem C a) {S : Set P'} (hSC : S ⊆ C) :
    up R₁ (fam base prem S) = up R₂ (fam base prem S) := by
  rw [up_eq_setOf_Dset R₁ C hSC, up_eq_setOf_Dset R₂ C hSC]
  simp only [h]

/-- **T3, positive.** Under per-response min-completeness, `up R Γ_S` is read off `a ↦ Min (Dset a)`. -/
theorem up_eq_of_minDset (R : M → A → Prop) {C : Set P'}
    (hc : ∀ a, MinComplete (Dset R base prem C a) C) {S : Set P'} (hSC : S ⊆ C) :
    up R (fam base prem S) = {a | ∃ N ∈ Min (Dset R base prem C a) C, N ⊆ S} := by
  ext a
  constructor
  · intro h
    obtain ⟨N, hNS, hN⟩ := hc a S hSC ⟨hSC, h⟩
    exact ⟨N, ⟨hNS.trans hSC, hN⟩, hNS⟩
  · rintro ⟨N, hN, hNS⟩
    exact (Dset_upward hNS hSC hN.2.1).2

theorem up_eq_of_minDset_eq {R₁ R₂ : M → A → Prop} {C : Set P'}
    (hc₁ : ∀ a, MinComplete (Dset R₁ base prem C a) C)
    (hc₂ : ∀ a, MinComplete (Dset R₂ base prem C a) C)
    (h : ∀ a, Min (Dset R₁ base prem C a) C = Min (Dset R₂ base prem C a) C)
    {S : Set P'} (hSC : S ⊆ C) :
    up R₁ (fam base prem S) = up R₂ (fam base prem S) := by
  rw [up_eq_of_minDset R₁ hc₁ hSC, up_eq_of_minDset R₂ hc₂ hSC]
  simp only [h]

end SameIssue

namespace SameIssue

open LabelLoss

def swap : Resp → Resp
  | .a => .b
  | .b => .a

/-- `R₂` is `R` with the two answers' labels exchanged. -/
def R₂ : Bool × Bool → Resp → Prop := fun m x => LabelLoss.R m (swap x)

/-- The hypothesis of `D_eq_of_sameIssue` holds for `R` and `R₂`. -/
theorem sameIssue :
    ∀ Δ ⊆ (Set.univ : Set (Bool × Bool)),
      (∃ x, ∀ m ∈ Δ, LabelLoss.R m x) ↔ (∃ x, ∀ m ∈ Δ, R₂ m x) := by
  intro Δ _
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨swap x, fun m hm => by cases x <;> exact hx m hm⟩
  · rintro ⟨x, hx⟩
    exact ⟨swap x, hx⟩

theorem D_same (C : Set Prem) : D LabelLoss.R Set.univ prem C = D R₂ Set.univ prem C :=
  D_eq_of_sameIssue sameIssue C

theorem Dset_R₂_a (C : Set Prem) :
    Dset R₂ Set.univ prem C .a = Dset LabelLoss.R Set.univ prem C .b := rfl

/-- **T3, concrete.** Same `D` on every catalogue, but answer `a` survives withdrawing `q` under
`R` and is lost under `R₂`; in particular the `Dset`s for `a` differ. -/
theorem different_answers :
    (∀ C : Set Prem, D LabelLoss.R Set.univ prem C = D R₂ Set.univ prem C) ∧
      (Set.univ ∈ Dset LabelLoss.R Set.univ prem Set.univ .a ∧
        Set.univ \ {Prem.q} ∈ Dset LabelLoss.R Set.univ prem (Set.univ \ {Prem.q}) .a) ∧
      (Set.univ ∈ Dset R₂ Set.univ prem Set.univ .a ∧
        Set.univ \ {Prem.q} ∉ Dset R₂ Set.univ prem (Set.univ \ {Prem.q}) .a) ∧
      Dset LabelLoss.R Set.univ prem Set.univ .a ≠ Dset R₂ Set.univ prem Set.univ .a := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := label_loss
  refine ⟨D_same, ⟨h1, h2⟩, ⟨h3, h4⟩, fun h => ?_⟩
  have : ({Prem.p} : Set Prem) ∈ Dset R₂ Set.univ prem Set.univ .a := by
    rw [← h, Dset_a]; exact ⟨Set.subset_univ _, subset_rfl⟩
  rw [Dset_R₂_a, Dset_b] at this
  have hq := this.2 (show Prem.q ∈ ({Prem.p, Prem.q} : Set Prem) by simp)
  simp at hq

end SameIssue

end B006.Grounds
