import CascadeMemory.Inquiry.Issues.MentionSome
import Cascade.Family.Hull
import Cascade.Support
import Mathlib.Order.Antichain
import CascadeMemory.Withdrawal.Exclusion

/-!
# The family hull on response-set fields and on support families

The hull `Cascade.Family.hull F` of a family of sets is the pair `(⋂₀ F, ⋃₀ F)`.  It is computed here for two
families, and its rule for deciding questions is tested on each.

* `respField R Γ := wholesOf R '' Γ` is the (unindexed) response-set field of the situations `Γ`.  Its hull is
  `(up R Γ, exImg R Γ)` for every `Γ` (`hull_respField`), so the two searches over it are exact iff `up R Γ` and
  `exImg R Γ` are members (`twoSearch_respField_iff`).  For nonempty `Γ` the field is a singleton iff the two agree
  (`respField_singleton_iff`); nonemptiness is needed (`respField_singleton_empty_boundary`).  Every family of sets is a
  response field (`respField_mem`).  Two fields with the same hull can differ on whether one situation accepts two
  responses together (`hull_forgets_joint`).
* `supportFam base prem q X C` is the family of supports of an exclusion.  For a finite catalogue that excludes, its
  hull is (essential premises, relevant premises) (`hull_supportFam`).  That the relevant premises are the union needs
  no finiteness (`sUnion_supportFam`); a catalogue that does not exclude has no support (`supportFam_eq_empty`), and
  then the hull is `(univ, ∅)` although no premise is essential (`hull_supportFam_of_not_excludes`).
* `HullDecides` says that the survival of every withdrawal `Y` is given by the hull's rule "keep iff `Y` misses
  `⋂₀ supports`", the second two-search on the monotone question "meets `Y`".  For a finite catalogue this holds iff the
  support is unique (`hullDecides_iff_unique`), iff the two searches over the support family are exact
  (`hullDecides_iff_twoSearch`).  It holds for `Synergy` and fails for `Alternatives` (`synergy_hullDecides`,
  `alternatives_not_hullDecides`).  Two finite catalogues with unique supports and the same intersection of supports
  agree on every withdrawal (`withdrawals_agree_of_unique`); without uniqueness this fails
  (`Cascade.Withdrawal.Survival.Realize.hull_forgets`).
* On the response side the hull settles the mention-some resolution of every nonempty restriction by one answer iff
  `up R Γ ≠ ∅` or `exImg R Γ = ∅` (`restrictions_decided_iff`).  This neither implies nor follows from exactness of the
  two searches (`exact_not_decided`, `decided_not_exact`).
-/

namespace Cascade.Family.Hull.ResponseSets

open _root_.Organization.Incidence _root_.Inquiry.Resolution Cascade.Support

/-! ## Response-set fields -/

section Field

variable {M A : Type} (R : M → A → Prop)

/-- The response-set field of a family of situations: `{ρ_R(m) | m ∈ Γ}`, `ρ_R(m) = wholesOf R m`. -/
def respField (Γ : Set M) : Set (Set A) := wholesOf R '' Γ

theorem sInter_respField (Γ : Set M) : ⋂₀ respField R Γ = up R Γ := by
  rw [respField, Set.sInter_image, Inquiry.Issues.MentionSome.up_eq_iInter]

theorem sUnion_respField (Γ : Set M) : ⋃₀ respField R Γ = exImg R Γ := by
  rw [respField, Set.sUnion_image]
  ext a
  simp [exImg, wholesOf]

theorem hull_respField (Γ : Set M) :
    Cascade.Family.hull (respField R Γ) = (OrderDual.toDual (up R Γ), exImg R Γ) := by
  simp only [Cascade.Family.hull, sInter_respField, sUnion_respField]

theorem twoSearch_respField_iff (Γ : Set M) :
    (∀ Q : Set A → Prop, Cascade.Family.MonoQ Q →
        ((∃ S ∈ respField R Γ, Q S) ↔ Q (exImg R Γ)) ∧
        ((∃ S ∈ respField R Γ, ¬ Q S) ↔ ¬ Q (up R Γ))) ↔
      (up R Γ ∈ respField R Γ ∧ exImg R Γ ∈ respField R Γ) := by
  rw [← sInter_respField, ← sUnion_respField]
  exact Cascade.Family.twoSearch_exact_iff _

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

theorem respField_singleton_empty_boundary [IsEmpty A] :
    up R (∅ : Set M) = exImg R ∅ ∧ ¬ ∃ S, respField R (∅ : Set M) = {S} := by
  refine ⟨Set.ext fun a => isEmptyElim a, ?_⟩
  rintro ⟨S, hS⟩
  rw [respField, Set.image_empty] at hS
  exact Set.singleton_ne_empty S hS.symm

theorem respField_mem (F : Set (Set A)) : respField (fun (m : Set A) (a : A) => a ∈ m) F = F := by
  ext S
  simp [respField, wholesOf]

end Field

/-! ### What the hull of a field forgets: joint acceptability -/

/-- `{{0},{1},{0,1}}` -/
def J₁ : Set (Set (Fin 2)) := {{0}, {1}, {0, 1}}
/-- `{{0},{1}}` -/
def J₂ : Set (Set (Fin 2)) := {{0}, {1}}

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

/-! ## Support families -/

section Support

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

variable (base prem q X) in
/-- The support family of the exclusion of `X` within the catalogue `C`. -/
def supportFam (C : Set P) : Set (Set P) := {S | IsSupport base prem q X C S}

theorem supportFam_antichain (C : Set P) : IsAntichain (· ⊆ ·) (supportFam base prem q X C) := by
  intro S _ T hT hne hST
  exact hT.2.2 S (Set.ssubset_iff_subset_ne.2 ⟨hST, hne⟩) ‹IsSupport base prem q X C S›.2.1

theorem sUnion_supportFam (C : Set P) :
    ⋃₀ supportFam base prem q X C = {p | Relevant base prem q X C p} := by
  ext p
  exact ⟨fun ⟨S, hS, hp⟩ => ⟨S, hS, hp⟩, fun ⟨S, hS, hp⟩ => ⟨S, hS, hp⟩⟩

theorem supportFam_eq_empty {C : Set P} (hx : ¬ Excludes base prem q X C) :
    supportFam base prem q X C = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hS => hx (hS.2.1.mono hS.1)

theorem supportFam_nonempty [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C) :
    (supportFam base prem q X ↑C).Nonempty := by
  obtain ⟨S, hS, -⟩ := (Cascade.Withdrawal.exclusion_survives_iff_finite C.finite_toSet ∅).1
    (by rw [Set.sdiff_empty]; exact hx)
  exact ⟨S, hS⟩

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

theorem hull_supportFam [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C) :
    Cascade.Family.hull (supportFam base prem q X ↑C) =
      (OrderDual.toDual {p | Essential base prem q X ↑C p}, {p | Relevant base prem q X ↑C p}) := by
  simp only [Cascade.Family.hull, sInter_supportFam C hx, sUnion_supportFam]

theorem hull_supportFam_of_not_excludes {C : Set P} (hx : ¬ Excludes base prem q X C) :
    Cascade.Family.hull (supportFam base prem q X C) = (OrderDual.toDual Set.univ, ∅) ∧
      ∀ p, ¬ Essential base prem q X C p := by
  refine ⟨?_, fun p hp => hx hp.2.1⟩
  rw [supportFam_eq_empty hx]
  simp [Cascade.Family.hull]

/-! ## The hull decides every withdrawal iff the support is unique -/

theorem antichain_sInter_mem_iff {E : Type} {F : Set (Set E)} (hF : IsAntichain (· ⊆ ·) F) :
    ⋂₀ F ∈ F ↔ ∃ S, F = {S} := by
  constructor
  · intro hI
    refine ⟨⋂₀ F, Set.eq_singleton_iff_unique_mem.2 ⟨hI, fun T hT => ?_⟩⟩
    by_contra hne
    exact hF hI hT (Ne.symm hne) (Set.sInter_subset_of_mem hT)
  · rintro ⟨S, rfl⟩
    simp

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
excludes). -/
def HullDecides (C : Set P) : Prop :=
  ∀ Y : Set P, Excludes base prem q X (C \ Y) ↔ Disjoint (⋂₀ supportFam base prem q X C) Y

theorem lost_of_meets_sInter [DecidableEq P] (C : Finset P) (Y : Set P)
    (h : ¬ Disjoint (⋂₀ supportFam base prem q X ↑C) Y) : ¬ Excludes base prem q X (↑C \ Y) := by
  intro hx
  obtain ⟨S, hS, hd⟩ := (Cascade.Withdrawal.exclusion_survives_iff_finite C.finite_toSet Y).1 hx
  exact h (hd.mono_left (Set.sInter_subset_of_mem hS))

theorem survives_of_disjoint_sUnion [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C)
    (Y : Set P) (h : Disjoint (⋃₀ supportFam base prem q X ↑C) Y) :
    Excludes base prem q X (↑C \ Y) := by
  obtain ⟨S, hS⟩ := supportFam_nonempty C hx
  exact (Cascade.Withdrawal.exclusion_survives_iff_finite C.finite_toSet Y).2
    ⟨S, hS, h.mono_left (Set.subset_sUnion_of_mem hS)⟩

theorem hullDecides_iff_unique [DecidableEq P] (C : Finset P) :
    HullDecides base prem q X ↑C ↔ ∃! S, IsSupport base prem q X ↑C S := by
  constructor
  · intro h
    have hY := (h (⋃₀ supportFam base prem q X ↑C \ ⋂₀ supportFam base prem q X ↑C)).2
      Set.disjoint_sdiff_right
    obtain ⟨S, hS, hd⟩ := (Cascade.Withdrawal.exclusion_survives_iff_finite C.finite_toSet _).1 hY
    have hSI : S ⊆ ⋂₀ supportFam base prem q X ↑C := fun p hp => by
      by_contra hn
      exact Set.disjoint_left.1 hd hp ⟨Set.mem_sUnion_of_mem hp hS, hn⟩
    refine ⟨S, hS, fun T hT => ?_⟩
    by_contra hne
    exact supportFam_antichain _ hS hT (Ne.symm hne) (hSI.trans (Set.sInter_subset_of_mem hT))
  · rintro ⟨S, hS, huniq⟩ Y
    have hF : supportFam base prem q X ↑C = {S} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hS, fun T hT => huniq T hT⟩
    rw [hF, Set.sInter_singleton, Cascade.Withdrawal.exclusion_survives_iff_finite C.finite_toSet]
    exact ⟨fun ⟨T, hT, hd⟩ => huniq T hT ▸ hd, fun hd => ⟨S, hS, hd⟩⟩

theorem hullDecides_iff_twoSearch [DecidableEq P] (C : Finset P) :
    HullDecides base prem q X ↑C ↔
      ∀ Q : Set P → Prop, Cascade.Family.MonoQ Q →
        ((∃ S ∈ supportFam base prem q X ↑C, Q S) ↔ Q (⋃₀ supportFam base prem q X ↑C)) ∧
        ((∃ S ∈ supportFam base prem q X ↑C, ¬ Q S) ↔ ¬ Q (⋂₀ supportFam base prem q X ↑C)) := by
  rw [hullDecides_iff_unique, twoSearch_supportFam_iff_unique]

theorem withdrawals_agree_of_unique {M' A' : Type} {base' : Set M'} {prem' : P → M' → Prop}
    {q' : M' → A'} {X' : Set A'} [DecidableEq P] (C C' : Finset P)
    (hu : ∃! S, IsSupport base prem q X ↑C S) (hu' : ∃! S, IsSupport base' prem' q' X' ↑C' S)
    (he : ⋂₀ supportFam base prem q X ↑C = ⋂₀ supportFam base' prem' q' X' ↑C') (Y : Set P) :
    Excludes base prem q X (↑C \ Y) ↔ Excludes base' prem' q' X' (↑C' \ Y) := by
  rw [(hullDecides_iff_unique C).2 hu Y, (hullDecides_iff_unique C').2 hu' Y, he]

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

/-! ## Response side: restrictions and mention-some resolution -/

section Restriction

variable {M A : Type} (R : M → A → Prop)

theorem restrictions_decided_iff (Γ : Set M) :
    (∀ Δ ⊆ Γ, Δ.Nonempty → (Δ ∈ mentionSome R ↔ (up R Γ).Nonempty)) ↔
      ((up R Γ).Nonempty ∨ exImg R Γ = ∅) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨hU, ⟨a, m, hm, hma⟩⟩ := hc
    have hres : ({m} : Set M) ∈ mentionSome R :=
      (Inquiry.Issues.MentionSome.singleton_mem_mentionSome_iff R m).2 ⟨a, hma⟩
    have := (h {m} (Set.singleton_subset_iff.2 hm) (Set.singleton_nonempty m)).1 hres
    rw [hU] at this
    exact Set.not_nonempty_empty this
  · rintro (hU | hP) Δ hΔ ⟨m, hm⟩
    · refine iff_of_true ?_ hU
      rw [Inquiry.Issues.MentionSome.mem_mentionSome_iff_up_nonempty]
      exact hU.mono (Inquiry.Issues.MentionSome.up_antitone R hΔ)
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

end Cascade.Family.Hull.ResponseSets
