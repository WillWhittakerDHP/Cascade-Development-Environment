import Research.B004.OverlapResolution
import Cascade.Family.Hull
import Cascade.Support
import Mathlib.Order.Antichain

/-!
# B005 — the family hull on response-set fields and on support families

Research Lean (not adopted), commission B005, participant formalizer-6, against Cascade 1.0.1.
Formalizes the core compositions of the record
`2026-12-08-the-family-hull-on-response-set-fields-and-support`.

All statements use the release's `Cascade.Family.hull`, `Cascade.Family.MonoQ`,
`Cascade.Family.twoSearch_exact_iff`, `Organization.Incidence.up / exImg / wholesOf`,
`Inquiry.Resolution.mentionSome`, and `Cascade.Support.Excludes / IsSupport / Essential / Relevant`.

New names (abbreviations, not new notions):
* `respField R Γ := wholesOf R '' Γ` — the (unindexed) response-set field of `Γ`;
* `supportFam base prem q X C := {S | IsSupport base prem q X C S}` — the support family;
* `HullDecides` — survival of every withdrawal `Y` is given by the hull's rule
  "keep iff `Y` misses `⋂₀ supports`" (the second two-search on the monotone question "meets `Y`").

* H1 `hull_respField`: `hull (respField R Γ) = (toDual (up R Γ), exImg R Γ)`, every `Γ`, including `∅`
  (`hull_respField_empty`: `(toDual univ, ∅)`).  `respField_mem`: every family is a response field.
  `hull_forgets_joint`: two fields with the same hull, separated by the joint question.
* H2 `hull_supportFam`: for a finite catalogue that excludes, `hull (supports) = (Essential, Relevant)`;
  `sUnion_supportFam` (relevant = ⋃, no finiteness); `supportFam_eq_empty` (boundary: no exclusion).
* H3 `hullDecides_iff_unique`, `twoSearch_supportFam_iff_unique`, `hullDecides_iff_twoSearch`;
  `antichain_sInter_mem_iff`, `antichain_sUnion_mem_iff`.
* H4 `restrictions_decided_iff`; `exact_not_decided`, `decided_not_exact` (the two conditions separate
  on the response side).
-/

namespace B005.HullAccount

open Organization.Incidence Inquiry.Resolution Cascade.Support

/-! ## H1. Response-set fields -/

section Field

variable {M A : Type} (R : M → A → Prop)

/-- The response-set field of a family of situations: `{ρ_R(m) | m ∈ Γ}`, `ρ_R(m) = wholesOf R m`. -/
def respField (Γ : Set M) : Set (Set A) := wholesOf R '' Γ

/-- `⋂₀` of the field is the polarity intent `up R Γ` (uniformly acceptable responses). -/
theorem sInter_respField (Γ : Set M) : ⋂₀ respField R Γ = up R Γ := by
  rw [respField, Set.sInter_image, B004.OverlapResolution.up_eq_iInter]

/-- `⋃₀` of the field is the existential image `exImg R Γ` (possibly acceptable responses). -/
theorem sUnion_respField (Γ : Set M) : ⋃₀ respField R Γ = exImg R Γ := by
  rw [respField, Set.sUnion_image]
  ext a
  simp [exImg, wholesOf]

/-- **H1.** The release's hull of the response-set field is `(up R Γ, exImg R Γ)`, for every `Γ`. -/
theorem hull_respField (Γ : Set M) :
    Cascade.Family.hull (respField R Γ) = (OrderDual.toDual (up R Γ), exImg R Γ) := by
  simp only [Cascade.Family.hull, sInter_respField, sUnion_respField]

theorem respField_empty : respField R (∅ : Set M) = ∅ := Set.image_empty _

theorem up_empty : up R (∅ : Set M) = Set.univ :=
  Set.eq_univ_of_forall fun _ => Set.empty_subset _

theorem exImg_empty : exImg R (∅ : Set M) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, hm, _⟩ => hm

/-- **H1, `Γ = ∅` convention.** The empty family's field is empty and its hull is `(univ, ∅)`. -/
theorem hull_respField_empty :
    Cascade.Family.hull (respField R (∅ : Set M)) = (OrderDual.toDual Set.univ, ∅) := by
  rw [hull_respField, up_empty, exImg_empty]

/-- **H1, two searches.** Instance of `twoSearch_exact_iff`: the two searches over a response field
(`Q` on `exImg`, `Q` on `up`) decide every monotone question about members exactly iff the field
contains `up R Γ` and `exImg R Γ`. -/
theorem twoSearch_respField_iff (Γ : Set M) :
    (∀ Q : Set A → Prop, Cascade.Family.MonoQ Q →
        ((∃ S ∈ respField R Γ, Q S) ↔ Q (exImg R Γ)) ∧
        ((∃ S ∈ respField R Γ, ¬ Q S) ↔ ¬ Q (up R Γ))) ↔
      (up R Γ ∈ respField R Γ ∧ exImg R Γ ∈ respField R Γ) := by
  rw [← sInter_respField, ← sUnion_respField]
  exact Cascade.Family.twoSearch_exact_iff _

/-- For nonempty `Γ`, the field is a singleton iff `up R Γ = exImg R Γ`. -/
theorem respField_singleton_iff {Γ : Set M} (hΓ : Γ.Nonempty) :
    (∃ S, respField R Γ = {S}) ↔ up R Γ = exImg R Γ := by
  constructor
  · rintro ⟨S, hS⟩
    rw [← sInter_respField, ← sUnion_respField, hS, Set.sInter_singleton, Set.sUnion_singleton]
  · intro h
    have hm : ∀ m ∈ Γ, wholesOf R m = up R Γ := by
      intro m hm
      apply Set.Subset.antisymm
      · intro a ha
        rw [h]
        exact ⟨m, hm, ha⟩
      · intro a ha
        exact ha hm
    refine ⟨up R Γ, Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · obtain ⟨m, hm'⟩ := hΓ
      exact ⟨m, hm', hm m hm'⟩
    · rintro _ ⟨m, hm', rfl⟩
      exact hm m hm'

/-- Boundary: nonemptiness is needed above.  With no responses, `up R ∅ = exImg R ∅` (both empty)
while the field of `∅` is empty, not a singleton. -/
theorem respField_singleton_empty_boundary [IsEmpty A] :
    up R (∅ : Set M) = exImg R ∅ ∧ ¬ ∃ S, respField R (∅ : Set M) = {S} := by
  refine ⟨Set.ext fun a => isEmptyElim a, ?_⟩
  rintro ⟨S, hS⟩
  rw [respField_empty] at hS
  exact Set.singleton_ne_empty S hS.symm

/-- Every family of response sets is a response field: of membership, indexed by itself. -/
theorem respField_mem (F : Set (Set A)) : respField (fun (m : Set A) (a : A) => a ∈ m) F = F := by
  ext S
  simp [respField, wholesOf]

end Field

/-! ### What the hull of a field forgets: joint acceptability -/

/-- `{{0},{1},{0,1}}` -/
def J₁ : Set (Set (Fin 2)) := {{0}, {1}, {0, 1}}
/-- `{{0},{1}}` -/
def J₂ : Set (Set (Fin 2)) := {{0}, {1}}

/-- **H1, joint acceptability.** `J₁` and `J₂` (both response fields, by `respField_mem`) have the same
release hull `(∅, {0,1})`, but only `J₁` has a member accepting both `0` and `1` (a monotone question). -/
theorem hull_forgets_joint :
    Cascade.Family.hull J₁ = Cascade.Family.hull J₂ ∧
      Cascade.Family.hull J₂ = (OrderDual.toDual ∅, Set.univ) ∧
      Cascade.Family.MonoQ (fun S : Set (Fin 2) => ({0, 1} : Set (Fin 2)) ⊆ S) ∧
      (∃ S ∈ J₁, ({0, 1} : Set (Fin 2)) ⊆ S) ∧ ¬ ∃ S ∈ J₂, ({0, 1} : Set (Fin 2)) ⊆ S := by
  have i1 : ⋂₀ J₁ = ∅ := by
    ext x; fin_cases x <;> simp [J₁]
  have i2 : ⋂₀ J₂ = ∅ := by
    ext x; fin_cases x <;> simp [J₂]
  have u1 : ⋃₀ J₁ = Set.univ := by
    ext x; fin_cases x <;> simp [J₁]
  have u2 : ⋃₀ J₂ = Set.univ := by
    ext x; fin_cases x <;> simp [J₂]
  refine ⟨by simp only [Cascade.Family.hull, i1, i2, u1, u2],
    by simp only [Cascade.Family.hull, i2, u2], fun _ _ h h' => h'.trans h,
    ⟨{0, 1}, by simp [J₁], subset_rfl⟩, ?_⟩
  rintro ⟨S, hS, hsub⟩
  simp only [J₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl
  · have := hsub (show (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) by simp); simp at this
  · have := hsub (show (0 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) by simp); simp at this

/-! ## H2. Support families -/

section Support

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

variable (base prem q X) in
/-- The support family of the exclusion of `X` within the catalogue `C`. -/
def supportFam (C : Set P) : Set (Set P) := {S | IsSupport base prem q X C S}

/-- The support family is an antichain (minimality clause of `IsSupport`); no finiteness. -/
theorem supportFam_antichain (C : Set P) : IsAntichain (· ⊆ ·) (supportFam base prem q X C) := by
  intro S _ T hT hne hST
  exact hT.2.2 S (Set.ssubset_iff_subset_ne.2 ⟨hST, hne⟩) ‹IsSupport base prem q X C S›.2.1

/-- **H2 (relevant = ⋃).** No finiteness: the relevant premises are the union of the supports. -/
theorem sUnion_supportFam (C : Set P) :
    ⋃₀ supportFam base prem q X C = {p | Relevant base prem q X C p} := by
  ext p
  exact ⟨fun ⟨S, hS, hp⟩ => ⟨S, hS, hp⟩, fun ⟨S, hS, hp⟩ => ⟨S, hS, hp⟩⟩

/-- Boundary: a catalogue that does not exclude has no supports (no finiteness). -/
theorem supportFam_eq_empty {C : Set P} (hx : ¬ Excludes base prem q X C) :
    supportFam base prem q X C = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hS => hx (hS.2.1.mono hS.1)

/-- **Survival under withdrawal** (re-derived from the release's `exists_support`; same content as
`B005.WithdrawalSurvival.withdraw_survives_iff` at d8c33d4a): withdrawing `Y` from a finite catalogue
keeps the exclusion iff some support avoids `Y`. -/
theorem withdraw_survives_iff [DecidableEq P] (C : Finset P) (Y : Set P) :
    Excludes base prem q X (↑C \ Y) ↔ ∃ S ∈ supportFam base prem q X ↑C, Disjoint S Y := by
  constructor
  · intro hx
    have hfin : ((↑C : Set P) \ Y).Finite := C.finite_toSet.subset Set.sdiff_subset
    obtain ⟨S, hSF, hS⟩ := exists_support (C := (↑C : Set P)) hfin.toFinset
      (by rw [hfin.coe_toFinset]; exact Set.sdiff_subset) (by rw [hfin.coe_toFinset]; exact hx)
    refine ⟨↑S, hS, Set.disjoint_left.2 fun p hp hpY => ?_⟩
    have h1 : p ∈ (↑hfin.toFinset : Set P) := Finset.coe_subset.2 hSF hp
    rw [hfin.coe_toFinset] at h1
    exact h1.2 hpY
  · rintro ⟨S, hS, hd⟩
    exact hS.2.1.mono fun p hp => ⟨hS.1 hp, Set.disjoint_left.1 hd hp⟩

/-- A finite catalogue that excludes has a support. -/
theorem supportFam_nonempty [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C) :
    (supportFam base prem q X ↑C).Nonempty := by
  obtain ⟨S, hS, -⟩ := (withdraw_survives_iff C ∅).1 (by rw [Set.sdiff_empty]; exact hx)
  exact ⟨S, hS⟩

/-- **H2 (essential = ⋂).** For a finite catalogue that excludes, the essential premises are the
intersection of the supports (from the release's `essential_iff_forall_support`). -/
theorem sInter_supportFam [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C) :
    ⋂₀ supportFam base prem q X ↑C = {p | Essential base prem q X ↑C p} := by
  ext p
  change p ∈ ⋂₀ supportFam base prem q X ↑C ↔ Essential base prem q X ↑C p
  rw [essential_iff_forall_support C hx, Set.mem_sInter]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := supportFam_nonempty C hx
    exact ⟨hS.1 (h S hS), fun S hS => h S hS⟩
  · rintro ⟨-, h⟩ S hS
    exact h S hS

/-- **H2.** For a finite catalogue that excludes, the release's hull of the support family is
(essential premises, relevant premises). -/
theorem hull_supportFam [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C) :
    Cascade.Family.hull (supportFam base prem q X ↑C) =
      (OrderDual.toDual {p | Essential base prem q X ↑C p}, {p | Relevant base prem q X ↑C p}) := by
  simp only [Cascade.Family.hull, sInter_supportFam C hx, sUnion_supportFam]

/-- **H2, boundary.** If the catalogue does not exclude, the hull of its (empty) support family is
`(univ, ∅)`, while no premise is essential: the `Excludes` hypothesis above is needed on the `⋂` side. -/
theorem hull_supportFam_of_not_excludes {C : Set P} (hx : ¬ Excludes base prem q X C) :
    Cascade.Family.hull (supportFam base prem q X C) = (OrderDual.toDual Set.univ, ∅) ∧
      ∀ p, ¬ Essential base prem q X C p := by
  refine ⟨?_, fun p hp => hx hp.2.1⟩
  rw [supportFam_eq_empty hx]
  simp [Cascade.Family.hull]

/-! ## H3. The hull decides every withdrawal iff the support is unique -/

/-- For an antichain, containing its own intersection is the same as being a singleton. -/
theorem antichain_sInter_mem_iff {E : Type} {F : Set (Set E)} (hF : IsAntichain (· ⊆ ·) F) :
    ⋂₀ F ∈ F ↔ ∃ S, F = {S} := by
  constructor
  · intro hI
    refine ⟨⋂₀ F, Set.eq_singleton_iff_unique_mem.2 ⟨hI, fun T hT => ?_⟩⟩
    by_contra hne
    exact hF hI hT (Ne.symm hne) (Set.sInter_subset_of_mem hT)
  · rintro ⟨S, rfl⟩
    simp

/-- For an antichain, containing its own union is the same as being a singleton. -/
theorem antichain_sUnion_mem_iff {E : Type} {F : Set (Set E)} (hF : IsAntichain (· ⊆ ·) F) :
    ⋃₀ F ∈ F ↔ ∃ S, F = {S} := by
  constructor
  · intro hU
    refine ⟨⋃₀ F, Set.eq_singleton_iff_unique_mem.2 ⟨hU, fun T hT => ?_⟩⟩
    by_contra hne
    exact hF hT hU hne (Set.subset_sUnion_of_mem hT)
  · rintro ⟨S, rfl⟩
    simp

theorem supportFam_singleton_iff (C : Set P) :
    (∃ S, supportFam base prem q X C = {S}) ↔ ∃! S, IsSupport base prem q X C S := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_, fun T hT => ?_⟩
    · show S ∈ supportFam base prem q X C
      rw [hS]; rfl
    · have : T ∈ supportFam base prem q X C := hT
      rw [hS] at this; exact this
  · rintro ⟨S, hS, huniq⟩
    exact ⟨S, Set.eq_singleton_iff_unique_mem.2 ⟨hS, fun T hT => huniq T hT⟩⟩

/-- **H3 (two-search form).** The two searches over the support family decide every monotone question
about supports exactly iff the support is unique.  No finiteness and no `Excludes` hypothesis: a
catalogue that does not exclude has no support and both sides fail. -/
theorem twoSearch_supportFam_iff_unique (C : Set P) :
    (∀ Q : Set P → Prop, Cascade.Family.MonoQ Q →
        ((∃ S ∈ supportFam base prem q X C, Q S) ↔ Q (⋃₀ supportFam base prem q X C)) ∧
        ((∃ S ∈ supportFam base prem q X C, ¬ Q S) ↔ ¬ Q (⋂₀ supportFam base prem q X C))) ↔
      ∃! S, IsSupport base prem q X C S := by
  rw [Cascade.Family.twoSearch_exact_iff, ← supportFam_singleton_iff]
  constructor
  · rintro ⟨h, -⟩; exact (antichain_sInter_mem_iff (supportFam_antichain C)).1 h
  · intro h
    exact ⟨(antichain_sInter_mem_iff (supportFam_antichain C)).2 h,
      (antichain_sUnion_mem_iff (supportFam_antichain C)).2 h⟩

variable (base prem q X) in
/-- **The hull decides every withdrawal**: for every withdrawn set `Y`, the exclusion survives
`C \ Y` iff `Y` misses the intersection of the supports (the essential premises, when the finite `C`
excludes).  This is the hull's rule: the second two-search, `¬ Q (⋂₀ F)`, for the monotone question
`Q S := S meets Y`, read through `withdraw_survives_iff` ("some support fails `Q`"). -/
def HullDecides (C : Set P) : Prop :=
  ∀ Y : Set P, Excludes base prem q X (C \ Y) ↔ Disjoint (⋂₀ supportFam base prem q X C) Y

/-- The hull's rule is always sound for losses (finite catalogue): if `Y` meets the intersection of
the supports, the withdrawal loses the exclusion. -/
theorem lost_of_meets_sInter [DecidableEq P] (C : Finset P) (Y : Set P)
    (h : ¬ Disjoint (⋂₀ supportFam base prem q X ↑C) Y) : ¬ Excludes base prem q X (↑C \ Y) := by
  intro hx
  obtain ⟨S, hS, hd⟩ := (withdraw_survives_iff C Y).1 hx
  exact h (hd.mono_left (Set.sInter_subset_of_mem hS))

/-- … and for survivals when `Y` avoids every relevant premise (finite catalogue that excludes). -/
theorem survives_of_disjoint_sUnion [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C)
    (Y : Set P) (h : Disjoint (⋃₀ supportFam base prem q X ↑C) Y) :
    Excludes base prem q X (↑C \ Y) := by
  obtain ⟨S, hS⟩ := supportFam_nonempty C hx
  exact (withdraw_survives_iff C Y).2 ⟨S, hS, h.mono_left (Set.subset_sUnion_of_mem hS)⟩

/-- **H3.** For a finite catalogue, the hull decides every withdrawal iff the support is unique.
(No `Excludes` hypothesis: if `C` does not exclude, `Y = ∅` already refutes `HullDecides`.) -/
theorem hullDecides_iff_unique [DecidableEq P] (C : Finset P) :
    HullDecides base prem q X ↑C ↔ ∃! S, IsSupport base prem q X ↑C S := by
  constructor
  · intro h
    have hY := (h (⋃₀ supportFam base prem q X ↑C \ ⋂₀ supportFam base prem q X ↑C)).2
      Set.disjoint_sdiff_right
    obtain ⟨S, hS, hd⟩ := (withdraw_survives_iff C _).1 hY
    have hSI : S ⊆ ⋂₀ supportFam base prem q X ↑C := fun p hp => by
      by_contra hn
      exact Set.disjoint_left.1 hd hp ⟨Set.mem_sUnion_of_mem hp hS, hn⟩
    refine ⟨S, hS, fun T hT => ?_⟩
    by_contra hne
    exact supportFam_antichain _ hS hT (Ne.symm hne) (hSI.trans (Set.sInter_subset_of_mem hT))
  · rintro ⟨S, hS, huniq⟩ Y
    have hF : supportFam base prem q X ↑C = {S} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hS, fun T hT => huniq T hT⟩
    rw [withdraw_survives_iff, hF, Set.sInter_singleton]
    simp

/-- **H3, connection.** For a finite catalogue, the hull decides every withdrawal iff the two searches
over the support family are exact for every monotone question (both iff the support is unique). -/
theorem hullDecides_iff_twoSearch [DecidableEq P] (C : Finset P) :
    HullDecides base prem q X ↑C ↔
      ∀ Q : Set P → Prop, Cascade.Family.MonoQ Q →
        ((∃ S ∈ supportFam base prem q X ↑C, Q S) ↔ Q (⋃₀ supportFam base prem q X ↑C)) ∧
        ((∃ S ∈ supportFam base prem q X ↑C, ¬ Q S) ↔ ¬ Q (⋂₀ supportFam base prem q X ↑C)) := by
  rw [hullDecides_iff_unique, twoSearch_supportFam_iff_unique]

/-- **H3, across catalogues.** Two finite catalogues (any two exclusion models over the same premise
type), each with a unique support and with the same intersection of supports, agree on every
withdrawal.  (Without uniqueness this fails: `B005.WithdrawalSurvival.Realize.hull_forgets`.) -/
theorem withdrawals_agree_of_unique {M' A' : Type} {base' : Set M'} {prem' : P → M' → Prop}
    {q' : M' → A'} {X' : Set A'} [DecidableEq P] (C C' : Finset P)
    (hu : ∃! S, IsSupport base prem q X ↑C S) (hu' : ∃! S, IsSupport base' prem' q' X' ↑C' S)
    (he : ⋂₀ supportFam base prem q X ↑C = ⋂₀ supportFam base' prem' q' X' ↑C') (Y : Set P) :
    Excludes base prem q X (↑C \ Y) ↔ Excludes base' prem' q' X' (↑C' \ Y) := by
  rw [(hullDecides_iff_unique C).2 hu Y, (hullDecides_iff_unique C').2 hu' Y, he]

/-- **H3, adverse example (release's `Alternatives`).** Supports `{0}` and `{1}`: the hull does not
decide withdrawals (withdrawing `{0,1}` misses `⋂₀ = ∅` yet loses) and the support is not unique. -/
theorem alternatives_not_hullDecides :
    ¬ HullDecides Set.univ Alternatives.prem Alternatives.q Alternatives.X Alternatives.C ∧
      ¬ ∃! S, IsSupport Set.univ Alternatives.prem Alternatives.q Alternatives.X Alternatives.C S := by
  obtain ⟨h0, h1, -, hlose⟩ := Alternatives.alternatives
  have hI : ⋂₀ supportFam Set.univ Alternatives.prem Alternatives.q Alternatives.X
      Alternatives.C = ∅ := by
    apply Set.eq_empty_of_subset_empty
    intro p hp
    have a := Set.mem_sInter.1 hp _ h0
    have b := Set.mem_sInter.1 hp _ h1
    rw [Set.mem_singleton_iff] at a b
    exact absurd (a.symm.trans b) (by decide)
  refine ⟨fun h => hlose ((h {0, 1}).2 (by rw [hI]; exact Set.empty_disjoint _)), ?_⟩
  rintro ⟨S, -, hu⟩
  have := (hu _ h0).trans (hu _ h1).symm
  exact absurd (Set.singleton_eq_singleton_iff.1 this) (by decide)

/-- **H3, positive example (release's `Synergy`).** The single support is the whole catalogue, so the
hull decides every withdrawal. -/
theorem synergy_hullDecides :
    HullDecides Set.univ Synergy.prem Synergy.q Synergy.X (Set.univ : Set (Fin 2)) := by
  obtain ⟨hsup, hess⟩ := Synergy.synergy
  have hu : ∃! S, IsSupport Set.univ Synergy.prem Synergy.q Synergy.X
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) S := by
    rw [Finset.coe_univ]
    exact ⟨Set.univ, hsup, fun S hS => Set.eq_univ_of_forall fun i => (hess i).mem_support hS⟩
  have := (hullDecides_iff_unique (base := Set.univ) (prem := Synergy.prem) (q := Synergy.q)
    (X := Synergy.X) Finset.univ).2 hu
  rwa [Finset.coe_univ] at this

end Support

/-! ## H4. Response side: restrictions and mention-some resolution -/

section Restriction

variable {M A : Type} (R : M → A → Prop)

/-- A restriction's mention-some resolution is a property of its own (sub)field: `⋂₀` nonempty. -/
theorem mem_mentionSome_iff_respField (Δ : Set M) :
    Δ ∈ mentionSome R ↔ (⋂₀ respField R Δ).Nonempty := by
  rw [sInter_respField, B004.OverlapResolution.mem_mentionSome_iff_up_nonempty]

/-- **H4.** The hull `(up R Γ, exImg R Γ)` of the field of `Γ` settles the mention-some resolution
of every nonempty restriction `Δ ⊆ Γ` — all resolve when `up R Γ ≠ ∅`, none when `exImg R Γ = ∅` —
and the resolution of every nonempty restriction equals `up R Γ ≠ ∅` exactly when one of these
holds.  Otherwise (`up R Γ = ∅` but `exImg R Γ ≠ ∅`) some singleton restriction resolves while `Γ`
does not. -/
theorem restrictions_decided_iff (Γ : Set M) :
    (∀ Δ ⊆ Γ, Δ.Nonempty → (Δ ∈ mentionSome R ↔ (up R Γ).Nonempty)) ↔
      ((up R Γ).Nonempty ∨ exImg R Γ = ∅) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨hU, ⟨a, m, hm, hma⟩⟩ := hc
    have hres : ({m} : Set M) ∈ mentionSome R :=
      (B004.OverlapResolution.singleton_mem_mentionSome_iff R m).2 ⟨a, hma⟩
    have := (h {m} (Set.singleton_subset_iff.2 hm) (Set.singleton_nonempty m)).1 hres
    rw [hU] at this
    exact Set.not_nonempty_empty this
  · rintro (hU | hP) Δ hΔ ⟨m, hm⟩
    · refine iff_of_true ?_ hU
      rw [B004.OverlapResolution.mem_mentionSome_iff_up_nonempty]
      exact hU.mono (B004.OverlapResolution.up_antitone R hΔ)
    · refine iff_of_false ?_ ?_
      · rintro ⟨b, hb⟩
        have : b ∈ exImg R Γ := ⟨m, hΔ hm, hb m hm⟩
        rw [hP] at this; exact this
      · rintro ⟨a, ha⟩
        have : a ∈ exImg R Γ := ⟨m, hΔ hm, ha (hΔ hm)⟩
        rw [hP] at this; exact this

/-! ### The two conditions separate on the response side -/

/-- One situation with no acceptable response, one where everything is acceptable. -/
def Rgap : Fin 2 → Unit → Prop := fun m _ => m = 1

/-- **H4, separation (exact, not decided).** The field `{∅, univ}` contains its hull, so the two
searches are exact; yet `up = ∅ ≠ exImg`, so restrictions are not decided by the hull. -/
theorem exact_not_decided :
    (up Rgap Set.univ ∈ respField Rgap Set.univ ∧ exImg Rgap Set.univ ∈ respField Rgap Set.univ) ∧
      ¬ ((up Rgap Set.univ).Nonempty ∨ exImg Rgap Set.univ = ∅) := by
  refine ⟨⟨⟨0, trivial, ?_⟩, ⟨1, trivial, ?_⟩⟩, ?_⟩
  · ext a
    constructor
    · intro h; exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
    · intro h; exact h (Set.mem_univ 0)
  · ext a
    exact ⟨fun _ => ⟨1, trivial, rfl⟩, fun _ => rfl⟩
  · rintro (⟨a, ha⟩ | hP)
    · exact absurd (show (0 : Fin 2) = 1 from ha (Set.mem_univ 0)) (by decide)
    · have : () ∈ exImg Rgap Set.univ := ⟨1, trivial, rfl⟩
      rw [hP] at this; exact this

/-- `ρ(0) = {0,1}`, `ρ(1) = {0,2}`. -/
def Rfork : Fin 2 → Fin 3 → Prop := fun m a => a = 0 ∨ a.val = m.val + 1

instance : DecidableRel Rfork := fun m a => by unfold Rfork; infer_instance

/-- **H4, separation (decided, not exact).** `up = {0} ≠ ∅`, so the hull decides every restriction;
yet `up` is no member of the field `{{0,1},{0,2}}`, so the two searches are not exact. -/
theorem decided_not_exact :
    ((up Rfork Set.univ).Nonempty ∨ exImg Rfork Set.univ = ∅) ∧
      ¬ (up Rfork Set.univ ∈ respField Rfork Set.univ ∧
          exImg Rfork Set.univ ∈ respField Rfork Set.univ) := by
  refine ⟨Or.inl ⟨0, fun _ _ => Or.inl rfl⟩, ?_⟩
  rintro ⟨⟨m, -, hm⟩, -⟩
  have key : ∀ m : Fin 2, ∃ a : Fin 3, Rfork m a ∧ ∃ m' : Fin 2, ¬ Rfork m' a := by decide
  obtain ⟨a, ha, m', hm'⟩ := key m
  have : a ∈ up Rfork Set.univ := by
    rw [← hm]; exact ha
  exact hm' (this (Set.mem_univ m'))

end Restriction

end B005.HullAccount
