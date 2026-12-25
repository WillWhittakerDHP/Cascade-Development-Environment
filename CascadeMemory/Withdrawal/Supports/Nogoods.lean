import Mathlib
import CascadeMemory.Withdrawal.Exclusion

/-!
# Supports, labels and nogoods; frozen laws; parity locality

The carrier cut out by a set of requirements is `Cascade.Support.fam`, the points of the carrier that meet every
retained requirement.  Excluding a reading `r` is `Cascade.Support.Excludes` at the one-answer set `{r}`: `r` is not a
reading of the cut-out carrier (`excludes_singleton_iff`).  The supports of `r` are `Cascade.Support.IsSupport` at `{r}`
within the whole catalogue `Set.univ`: the inclusion-minimal excluders (`isSupport_univ_iff_minimal`).

* **Labels and nogoods.**  The label of `r` consists of its minimal consistent excluders, the nogoods are the minimal
  inconsistent sets.  The label members for a set of readings in a catalogue are the supports whose family is inhabited
  (`isLabel_iff`).  Every label member is a support, and every support is a label member or a nogood with no label
  member below it (`label_subset_supports`, `supports_subset`).  If every consistent excluder contains a label member
  (`LabelCovers`), these are all the supports (`supports_eq`), that is, the minimal members of the label and the nogoods
  together (`supports_eq_minimal`).  The hypothesis holds on a complete catalogue (`labelCovers_of_minComplete`), so for
  finitely many requirements (`minComplete_of_finite`).  Without it both equations can fail
  (`Examples.NaturalWitness`).  On a complete catalogue a set excludes `r` iff a label member or a nogood lies in it
  (`excludes_iff_exists_label_or_nogood`), and without completeness this can fail
  (`Examples.NaturalWitness.excludes_without_label_or_nogood_below`).
  Label members alone do not tell a consistent excluder: with the same ones below them, one set can exclude `r`
  consistently and another be inconsistent (`label_not_determines_consistent_exclusion`).
* **Frozen laws.**  If a set `K` of requirements is made part of the carrier, a set excludes iff its union with `K` did
  (`frozen_excludes_iff`), and on a complete catalogue the new supports are the minimal sets among the `S \ K`, `S` an
  old support (`frozen_supports_eq`).
* **Parity locality.**  Prescribing the images of at most `n - 2` of `n ≥ 2` points, injectively, leaves permutations of
  both signs (`exists_extends_both_signs`), equally many (`ncard_even_eq_ncard_odd`), so the uniform laws on the even
  and on all permutations give a placement the same probability (`marginal_even_eq_marginal_all`).  Prescribing `n - 1`
  can leave an odd permutation only (`exists_placement_odd_only`).  For `n = 1` there is no odd one
  (`no_odd_perm_fin_one`).
-/

namespace Cascade.Withdrawal.Supports

open Cascade.Support (fam fam_anti Excludes IsSupport conflict_excludes_everything)

/-! ## Supports, labels and nogoods -/

section Supports

variable {X Y ι : Type}

theorem excludes_singleton_iff {Γ : Set X} {prem : ι → X → Prop} {ρ : X → Y} {r : Y} {S : Set ι} :
    Excludes Γ prem ρ {r} S ↔ r ∉ ρ '' fam Γ prem S := by
  constructor
  · rintro h ⟨m, hm, hq⟩
    exact h m hm hq
  · intro h m hm hq
    exact h ⟨m, hm, hq⟩

theorem isSupport_univ_iff_minimal {Γ : Set X} {prem : ι → X → Prop} {ρ : X → Y} {A : Set Y}
    {S : Set ι} : IsSupport Γ prem ρ A Set.univ S ↔ Minimal (Excludes Γ prem ρ A) S := by
  constructor
  · rintro ⟨-, hx, hmin⟩
    refine ⟨hx, fun T hT hTS => ?_⟩
    by_contra hne
    exact hmin T ⟨hTS, hne⟩ hT
  · intro h
    exact ⟨Set.subset_univ _, h.1, fun T hT hTx => hT.2 (h.2 hTx hT.1)⟩

theorem setOf_isSupport_univ {Γ : Set X} {prem : ι → X → Prop} {ρ : X → Y} {A : Set Y} :
    {S | IsSupport Γ prem ρ A Set.univ S} = {S | Minimal (Excludes Γ prem ρ A) S} :=
  Set.ext fun _ => isSupport_univ_iff_minimal

/-- `S` is inconsistent: nothing in the carrier meets it. -/
def Inconsistent (Γ : Set X) (prem : ι → X → Prop) (S : Set ι) : Prop :=
  fam Γ prem S = ∅

/-- A de Kleer label member for the exclusion of `A` in the catalogue `C`: a consistent environment that excludes `A`
and is minimal among the consistent environments that do. -/
def IsLabel (Γ : Set X) (prem : ι → X → Prop) (ρ : X → Y) (A : Set Y) (C S : Set ι) : Prop :=
  S ⊆ C ∧ (fam Γ prem S).Nonempty ∧ Excludes Γ prem ρ A S ∧
    ∀ T, T ⊂ S → (fam Γ prem T).Nonempty → ¬ Excludes Γ prem ρ A T

/-- Label of `r`: inclusion-minimal consistent excluders. -/
def Label (Γ : Set X) (prem : ι → X → Prop) (ρ : X → Y) (r : Y) : Set (Set ι) :=
  {S | IsLabel Γ prem ρ {r} Set.univ S}

/-- Nogoods: inclusion-minimal inconsistent sets. -/
def Nogoods (Γ : Set X) (prem : ι → X → Prop) : Set (Set ι) :=
  {S | Minimal (Inconsistent Γ prem) S}

/-- Every consistent excluder of `r` contains a member of the label of `r`.  This is sufficient and not necessary for
`supports_eq` (`sharp_without_labelCovers`). -/
def LabelCovers (Γ : Set X) (prem : ι → X → Prop) (ρ : X → Y) (r : Y) : Prop :=
  ∀ T, Excludes Γ prem ρ {r} T → (fam Γ prem T).Nonempty → ∃ L ∈ Label Γ prem ρ r, L ⊆ T

variable {Γ : Set X} {prem : ι → X → Prop} {ρ : X → Y}

theorem isLabel_iff {A : Set Y} {C S : Set ι} :
    IsLabel Γ prem ρ A C S ↔ IsSupport Γ prem ρ A C S ∧ (fam Γ prem S).Nonempty :=
  ⟨fun ⟨hSC, hne, hx, hmin⟩ => ⟨⟨hSC, hx, fun T hT => hmin T hT (hne.mono (fam_anti hT.1))⟩, hne⟩,
    fun ⟨⟨hSC, hx, hmin⟩, hne⟩ => ⟨hSC, hne, hx, fun T hT _ => hmin T hT⟩⟩

theorem label_subset_supports (r : Y) :
    Label Γ prem ρ r ⊆ {S | IsSupport Γ prem ρ {r} Set.univ S} := fun _ hL => (isLabel_iff.1 hL).1

theorem supports_subset (r : Y) :
    {S | IsSupport Γ prem ρ {r} Set.univ S} ⊆
      Label Γ prem ρ r ∪ {N | N ∈ Nogoods Γ prem ∧ ¬ ∃ L ∈ Label Γ prem ρ r, L ⊆ N} := by
  intro S hS'
  have hS := isSupport_univ_iff_minimal.1 hS'
  by_cases hne : (fam Γ prem S).Nonempty
  · exact Or.inl (isLabel_iff.2 ⟨hS', hne⟩)
  · have hinc : Inconsistent Γ prem S := Set.not_nonempty_iff_eq_empty.mp hne
    refine Or.inr ⟨⟨hinc, fun _ hT hTS => hS.2 (conflict_excludes_everything hT {r}) hTS⟩, ?_⟩
    rintro ⟨L, ⟨-, hLne, hLx, -⟩, hLS⟩
    exact hne (hLne.mono (fam_anti (hS.2 hLx hLS)))

theorem nogood_subset_supports {r : Y} (hcov : LabelCovers Γ prem ρ r) :
    {N | N ∈ Nogoods Γ prem ∧ ¬ ∃ L ∈ Label Γ prem ρ r, L ⊆ N} ⊆
      {S | IsSupport Γ prem ρ {r} Set.univ S} := by
  rw [setOf_isSupport_univ]
  rintro N ⟨hN, hno⟩
  refine ⟨conflict_excludes_everything hN.1 {r}, fun T hT hTN => ?_⟩
  by_cases hne : (fam Γ prem T).Nonempty
  · obtain ⟨L, hL, hLT⟩ := hcov T hT hne
    exact absurd ⟨L, hL, hLT.trans hTN⟩ hno
  · exact hN.2 (Set.not_nonempty_iff_eq_empty.mp hne) hTN

theorem supports_eq {r : Y} (hcov : LabelCovers Γ prem ρ r) :
    {S | IsSupport Γ prem ρ {r} Set.univ S} =
      Label Γ prem ρ r ∪ {N | N ∈ Nogoods Γ prem ∧ ¬ ∃ L ∈ Label Γ prem ρ r, L ⊆ N} :=
  subset_antisymm (supports_subset r)
    (Set.union_subset (label_subset_supports r) (nogood_subset_supports hcov))

theorem excludes_of_mem_union {r : Y} {T : Set ι}
    (hT : T ∈ Label Γ prem ρ r ∨ T ∈ Nogoods Γ prem) : Excludes Γ prem ρ {r} T := by
  rcases hT with h | h
  · exact h.2.2.1
  · exact conflict_excludes_everything h.1 {r}

theorem supports_eq_minimal {r : Y} (hcov : LabelCovers Γ prem ρ r) :
    {S | IsSupport Γ prem ρ {r} Set.univ S} =
      {S | Minimal (fun T => T ∈ Label Γ prem ρ r ∨ T ∈ Nogoods Γ prem) S} := by
  rw [supports_eq hcov]
  ext S
  constructor
  · rintro (hL | ⟨hN, hno⟩)
    · exact ⟨Or.inl hL, fun _ hT hTS =>
        (isSupport_univ_iff_minimal.1 (label_subset_supports r hL)).2 (excludes_of_mem_union hT) hTS⟩
    · exact ⟨Or.inr hN, fun _ hT hTS =>
        (isSupport_univ_iff_minimal.1 (nogood_subset_supports hcov ⟨hN, hno⟩)).2
          (excludes_of_mem_union hT) hTS⟩
  · intro hS
    rcases hS.1 with hL | hN
    · exact Or.inl hL
    · refine Or.inr ⟨hN, ?_⟩
      rintro ⟨L, hL, hLS⟩
      have hSL : S ⊆ L := hS.2 (Or.inl hL) hLS
      have := hL.2.1.mono (fam_anti hSL)
      rw [show fam Γ prem S = ∅ from hN.1] at this
      exact Set.not_nonempty_empty this

theorem labelCovers_of_minComplete {r : Y} (h : MinComplete (Excluding Γ prem ρ {r}) Set.univ) :
    LabelCovers Γ prem ρ r := fun T hT hne =>
  let ⟨S, hST, hS⟩ := h T T.subset_univ hT
  ⟨S, isLabel_iff.2 ⟨⟨S.subset_univ, hS⟩, hne.mono (fam_anti hST)⟩, hST⟩

end Supports

theorem label_not_determines_consistent_exclusion :
    let prem : Bool → Bool → Prop := fun i x => x = i
    (∀ L ∈ Label Set.univ prem id false, L ⊆ {true}) ∧
      ((fam Set.univ prem {true}).Nonempty ∧ Excludes Set.univ prem id {false} {true}) ∧
      ¬ (fam Set.univ prem Set.univ).Nonempty := by
  intro prem
  refine ⟨fun L hL i hi => ?_, ⟨⟨true, trivial, by rintro _ rfl; rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨-, ⟨x, -, hx⟩, he, -⟩ := hL
    have hxf : x ≠ false := he x ⟨trivial, hx⟩
    have : x = i := hx i hi
    cases x <;> simp_all
  · rintro x ⟨-, hx⟩ (e : x = false)
    have : x = true := hx true rfl
    simp_all
  · rintro ⟨x, -, hx⟩
    have h1 : x = true := hx true trivial
    have h2 : x = false := hx false trivial
    simp_all

/-! ### Example: infinitely many requirements, `ι = ℕ`

Carrier: all proper subsets `A ⊊ ℕ` (points are "which requirements hold"); requirement `i`
holds at `A` iff `i ∈ A`; reading `A ↦ A.Finite`; target reading `True`.
Excluders are exactly the infinite sets, consistent excluders the infinite proper subsets
(no minimal one), and `Set.univ` is the unique nogood. -/

namespace Examples.NaturalWitness

def Γ : Set (Set ℕ) := {A | A ≠ Set.univ}
def prem : ℕ → Set ℕ → Prop := fun i A => i ∈ A
def ρ : Set ℕ → Prop := fun A => A.Finite

theorem excludes_iff (S : Set ℕ) : Excludes Γ prem ρ {True} S ↔ S.Infinite := by
  rw [excludes_singleton_iff]
  constructor
  · intro h hfin
    apply h
    refine ⟨S, ⟨?_, fun i hi => hi⟩, ?_⟩
    · intro hS
      exact Set.infinite_univ (hS ▸ hfin)
    · simpa [ρ] using hfin
  · rintro hinf ⟨A, ⟨_, hA⟩, hρ⟩
    have hfin : A.Finite := by simpa [ρ] using hρ
    exact hinf (hfin.subset fun i hi => hA i hi)

theorem univ_mem_nogoods : (Set.univ : Set ℕ) ∈ Nogoods Γ prem := by
  refine ⟨?_, fun T hT _ => ?_⟩
  · ext A
    simp only [fam, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hA hall
    exact hA (Set.eq_univ_of_forall fun i => hall i trivial)
  · by_contra hne
    have hTne : T ≠ Set.univ := fun h => hne (h ▸ le_refl _)
    have : T ∈ fam Γ prem T := ⟨hTne, fun i hi => hi⟩
    rw [show fam Γ prem T = ∅ from hT] at this
    exact this

theorem label_eq_empty : Label Γ prem ρ True = ∅ := by
  ext L
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hL
  have hinf : L.Infinite := (excludes_iff L).1 hL.2.2.1
  obtain ⟨a, ha⟩ := hinf.nonempty
  have hL' : Excludes Γ prem ρ {True} (L \ {a}) := (excludes_iff _).2 (hinf.diff (Set.finite_singleton a))
  have hsub : L ⊆ L \ {a} :=
    (isSupport_univ_iff_minimal.1 (label_subset_supports _ hL)).2 hL' Set.diff_subset
  exact (hsub ha).2 rfl

theorem univ_not_mem_supports : ¬ IsSupport Γ prem ρ {True} Set.univ (Set.univ : Set ℕ) := by
  rw [isSupport_univ_iff_minimal]
  intro h
  have hE : Excludes Γ prem ρ {True} (Set.univ \ {0}) :=
    (excludes_iff _).2 (Set.infinite_univ.diff (Set.finite_singleton 0))
  have := h.2 hE Set.diff_subset
  exact (this (Set.mem_univ 0)).2 rfl

theorem supports_eq_empty : {S | IsSupport Γ prem ρ {True} Set.univ S} = ∅ := by
  rw [setOf_isSupport_univ]
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hS
  have hinf : S.Infinite := (excludes_iff S).1 hS.1
  obtain ⟨a, ha⟩ := hinf.nonempty
  have hsub : S ⊆ S \ {a} :=
    hS.2 ((excludes_iff _).2 (hinf.diff (Set.finite_singleton a))) Set.diff_subset
  exact (hsub ha).2 rfl

theorem not_labelCovers : ¬ LabelCovers Γ prem ρ True := by
  intro h
  obtain ⟨L, hL, -⟩ := h (Set.univ \ {0})
    ((excludes_iff _).2 (Set.infinite_univ.diff (Set.finite_singleton 0)))
    ⟨Set.univ \ {0}, fun h => (h.symm ▸ Set.mem_univ 0 : (0:ℕ) ∈ Set.univ \ {0}).2 rfl,
      fun i hi => hi⟩
  rw [label_eq_empty] at hL
  exact hL

theorem supports_ne_sharp :
    {S | IsSupport Γ prem ρ {True} Set.univ S} ≠
      Label Γ prem ρ True ∪
        {N | N ∈ Nogoods Γ prem ∧ ¬ ∃ L ∈ Label Γ prem ρ True, L ⊆ N} := by
  intro h
  apply univ_not_mem_supports
  show Set.univ ∈ {S | IsSupport Γ prem ρ {True} Set.univ S}
  rw [h]
  refine Or.inr ⟨univ_mem_nogoods, ?_⟩
  rintro ⟨L, hL, -⟩
  rw [label_eq_empty] at hL
  exact hL

theorem supports_ne_minimal :
    {S | IsSupport Γ prem ρ {True} Set.univ S} ≠
      {S | Minimal (fun T => T ∈ Label Γ prem ρ True ∨ T ∈ Nogoods Γ prem) S} := by
  intro h
  apply univ_not_mem_supports
  show Set.univ ∈ {S | IsSupport Γ prem ρ {True} Set.univ S}
  rw [h]
  refine ⟨Or.inr univ_mem_nogoods, fun T hT _ => ?_⟩
  rcases hT with hT | hT
  · rw [label_eq_empty] at hT; exact absurd hT id
  · exact univ_mem_nogoods.2 hT.1 (Set.subset_univ T) |> fun h => h

theorem mem_nogoods_iff (N : Set ℕ) : N ∈ Nogoods Γ prem ↔ N = Set.univ := by
  constructor
  · intro h
    by_contra hne
    have : N ∈ fam Γ prem N := ⟨hne, fun i hi => hi⟩
    rw [show fam Γ prem N = ∅ from h.1] at this
    exact this
  · rintro rfl; exact univ_mem_nogoods

theorem excludes_without_label_or_nogood_below :
    Excludes Γ prem ρ {True} (Set.univ \ {0}) ∧
      ¬ ∃ T, (T ∈ Label Γ prem ρ True ∨ T ∈ Nogoods Γ prem) ∧ T ⊆ Set.univ \ {0} := by
  refine ⟨(excludes_iff _).2 (Set.infinite_univ.diff (Set.finite_singleton 0)), ?_⟩
  rintro ⟨T, hT | hT, hTS⟩
  · rw [label_eq_empty] at hT; exact hT
  · rw [(mem_nogoods_iff T).1 hT] at hTS
    exact (hTS (Set.mem_univ 0)).2 rfl

end Examples.NaturalWitness

/-! ### A nogood that is a support

`ι = Fin 2`, points `Bool`, requirement 0 says `true`, requirement 1 says `false`, the reading
is constant. Nothing consistent excludes, so the label is empty and the only support is the
nogood `{0, 1}`. -/

namespace Examples.TwoRequirements

def prem : Fin 2 → Bool → Prop := fun i x => x = decide (i = 0)

def ρ : Bool → Unit := fun _ => ()

theorem label_eq_empty : Label Set.univ prem ρ () = ∅ := by
  ext L
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, ⟨x, hx⟩, hex, -⟩
  exact hex x hx rfl

theorem univ_mem_nogoods : (Set.univ : Set (Fin 2)) ∈ Nogoods Set.univ prem := by
  refine ⟨?_, fun T hT _ => ?_⟩
  · ext x
    constructor
    · rintro ⟨-, hx⟩
      cases x
      · exact absurd (hx 0 trivial) (by unfold prem; decide)
      · exact absurd (hx 1 trivial) (by unfold prem; decide)
    · intro h; exact h.elim
  · have hT' : fam Set.univ prem T = ∅ := hT
    have key : ∀ j : Fin 2, j ≠ 1 → j = 0 := by decide
    have h0 : (0 : Fin 2) ∈ T := by
      by_contra hi
      -- `false` meets every requirement of `T`
      have : false ∈ fam Set.univ prem T := by
        refine ⟨trivial, fun j hj => ?_⟩
        have hne : j ≠ 0 := fun e => hi (e ▸ hj)
        show false = decide (j = 0)
        rw [decide_eq_false hne]
      rw [hT'] at this; exact this
    have h1 : (1 : Fin 2) ∈ T := by
      by_contra hi
      -- `true` meets every requirement of `T`
      have : true ∈ fam Set.univ prem T := by
        refine ⟨trivial, fun j hj => ?_⟩
        have hne : j ≠ 1 := fun e => hi (e ▸ hj)
        show true = decide (j = 0)
        rw [key j hne]; decide
      rw [hT'] at this; exact this
    have hall : ∀ i : Fin 2, i ∈ T := Fin.forall_fin_two.2 ⟨h0, h1⟩
    exact fun i _ => hall i

theorem univ_mem_supports : IsSupport Set.univ prem ρ {()} Set.univ (Set.univ : Set (Fin 2)) := by
  show Set.univ ∈ {S | IsSupport Set.univ prem ρ {()} Set.univ S}
  rw [supports_eq (labelCovers_of_minComplete (minComplete_of_finite _ Set.finite_univ))]
  refine Or.inr ⟨univ_mem_nogoods, ?_⟩
  rintro ⟨L, hL, -⟩
  rw [label_eq_empty] at hL
  exact hL

end Examples.TwoRequirements

/-! ## Frozen laws -/

section Frozen

variable {X Y ι : Type} (Γ : Set X) (prem : ι → X → Prop) (ρ : X → Y) (K : Set ι)

/-- Frozen catalogue: the requirements outside `K`, read as before. The frozen carrier is
`fam Γ prem K`. -/
def frozenPrem : {i // i ∉ K} → X → Prop := fun i x => prem i.1 x

variable {Γ prem ρ K}

theorem J_frozen (S : Set {i // i ∉ K}) :
    fam (fam Γ prem K) (frozenPrem prem K) S = fam Γ prem (Subtype.val '' S ∪ K) := by
  ext x
  constructor
  · rintro ⟨⟨hx, hK⟩, hS⟩
    refine ⟨hx, ?_⟩
    rintro i (⟨j, hj, rfl⟩ | hi)
    · exact hS j hj
    · exact hK i hi
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun i hi => h i (Or.inr hi)⟩, fun j hj => h j.1 (Or.inl ⟨j, hj, rfl⟩)⟩

theorem frozen_excludes_iff (r : Y) (S : Set {i // i ∉ K}) :
    Excludes (fam Γ prem K) (frozenPrem prem K) ρ {r} S ↔
      Excludes Γ prem ρ {r} (Subtype.val '' S ∪ K) := by
  unfold Excludes
  rw [J_frozen]

theorem excludes_iff_exists_label_or_nogood {r : Y} (hc : MinComplete (Excluding Γ prem ρ {r}) Set.univ)
    (S : Set ι) :
    Excludes Γ prem ρ {r} S ↔
      ∃ T, (T ∈ Label Γ prem ρ r ∨ T ∈ Nogoods Γ prem) ∧ T ⊆ S := by
  constructor
  · intro h
    obtain ⟨T, hT, hTS⟩ := (excludes_sub_iff hc S.subset_univ).1 h
    rcases supports_subset r hT with hL | ⟨hN, -⟩
    · exact ⟨T, Or.inl hL, hTS⟩
    · exact ⟨T, Or.inr hN, hTS⟩
  · rintro ⟨T, hT, hTS⟩
    exact (excludes_of_mem_union hT).mono hTS

theorem val_image_preimage_diff (S : Set ι) :
    Subtype.val '' (Subtype.val ⁻¹' (S \ K) : Set {i // i ∉ K}) = S \ K := by
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hi; exact ⟨⟨i, hi.2⟩, hi, rfl⟩

theorem subset_val_image_diff {r : Y} {S' : Set {i // i ∉ K}}
    (hmin : ∀ T' : Set {i // i ∉ K}, Excludes Γ prem ρ {r} (Subtype.val '' T' ∪ K) →
      T' ⊆ S' → S' ⊆ T')
    {S : Set ι} (hS : Excludes Γ prem ρ {r} S) (hSK : S \ K ⊆ Subtype.val '' S') :
    Subtype.val '' S' ⊆ S \ K := by
  have hT' : (Subtype.val ⁻¹' (S \ K) : Set {i // i ∉ K}) ⊆ S' := by
    intro j hj
    obtain ⟨k, hk, hkj⟩ := hSK hj
    exact Subtype.val_injective hkj ▸ hk
  have hex : Excludes Γ prem ρ {r}
      (Subtype.val '' (Subtype.val ⁻¹' (S \ K) : Set {i // i ∉ K}) ∪ K) := by
    rw [val_image_preimage_diff]
    refine hS.mono fun i hi => ?_
    by_cases h : i ∈ K
    · exact Or.inr h
    · exact Or.inl ⟨hi, h⟩
  have := hmin _ hex hT'
  rw [← val_image_preimage_diff (K := K) S]
  exact Set.image_mono this

theorem mem_frozen_supports_iff {r : Y} (hc : MinComplete (Excluding Γ prem ρ {r}) Set.univ)
    (S' : Set {i // i ∉ K}) :
    IsSupport (fam Γ prem K) (frozenPrem prem K) ρ {r} Set.univ S' ↔
      Minimal (fun A => ∃ S, IsSupport Γ prem ρ {r} Set.univ S ∧ A = S \ K) (Subtype.val '' S') := by
  rw [isSupport_univ_iff_minimal]
  constructor
  · intro hS'
    have hex : Excludes Γ prem ρ {r} (Subtype.val '' S' ∪ K) := (frozen_excludes_iff r S').1 hS'.1
    have hmin : ∀ T' : Set {i // i ∉ K}, Excludes Γ prem ρ {r} (Subtype.val '' T' ∪ K) →
        T' ⊆ S' → S' ⊆ T' := fun T' hT' hTS => hS'.2 ((frozen_excludes_iff r T').2 hT') hTS
    obtain ⟨S, hS, hSsub⟩ := (excludes_sub_iff hc (Set.subset_univ _)).1 hex
    have hSK : S \ K ⊆ Subtype.val '' S' := by
      intro i hi
      rcases hSsub hi.1 with h | h
      · exact h
      · exact absurd h hi.2
    refine ⟨⟨S, hS, subset_antisymm (subset_val_image_diff hmin hS.2.1 hSK) hSK⟩, ?_⟩
    rintro A ⟨S₂, hS₂, rfl⟩ hA
    exact subset_val_image_diff hmin hS₂.2.1 hA
  · rintro ⟨⟨S, hS, hA⟩, hmin⟩
    have hex : Excludes Γ prem ρ {r} (Subtype.val '' S' ∪ K) := by
      rw [hA]
      refine hS.2.1.mono fun i hi => ?_
      by_cases h : i ∈ K
      · exact Or.inr h
      · exact Or.inl ⟨hi, h⟩
    refine ⟨(frozen_excludes_iff r S').2 hex, fun T' hT' hTS => ?_⟩
    have hT'ex := (frozen_excludes_iff r T').1 hT'
    obtain ⟨S₂, hS₂, hS₂sub⟩ := (excludes_sub_iff hc (Set.subset_univ _)).1 hT'ex
    have h₂ : S₂ \ K ⊆ Subtype.val '' T' := by
      intro i hi
      rcases hS₂sub hi.1 with h | h
      · exact h
      · exact absurd h hi.2
    have hle : S₂ \ K ⊆ Subtype.val '' S' := h₂.trans (Set.image_mono hTS)
    have := hmin ⟨S₂, hS₂, rfl⟩ hle
    exact (Set.image_subset_image_iff Subtype.val_injective).1 (this.trans h₂)

theorem frozen_supports_eq {r : Y} (hc : MinComplete (Excluding Γ prem ρ {r}) Set.univ) :
    (Set.image Subtype.val) '' {S' | IsSupport (fam Γ prem K) (frozenPrem prem K) ρ {r} Set.univ S'} =
      {A | Minimal (fun A => ∃ S, IsSupport Γ prem ρ {r} Set.univ S ∧ A = S \ K) A} := by
  ext A
  constructor
  · rintro ⟨S', hS', rfl⟩
    exact (mem_frozen_supports_iff hc S').1 hS'
  · intro hA
    obtain ⟨S, -, hAS⟩ := hA.1
    refine ⟨Subtype.val ⁻¹' A, (mem_frozen_supports_iff hc _).2 ?_, ?_⟩
    · rw [hAS, val_image_preimage_diff, ← hAS]; exact hA
    · rw [hAS, val_image_preimage_diff]

end Frozen

/-! ### Example: parity on permutations of `Fin 3`

Catalogue `Option (Fin 3)`: `none` is the parity requirement (`sign σ = 1`), `some i` the
placement requirement "σ fixes i". Carrier: all permutations.
Reading: the permutation itself. Target: `swap 0 1`. Freezing `K = {none}` gives the
carrier of even permutations with the placement requirements as catalogue. -/

namespace Examples.ThreeValues

open Equiv

def prem : Option (Fin 3) → Perm (Fin 3) → Prop
  | none, σ => Perm.sign σ = 1
  | some i, σ => σ i = i

def r : Perm (Fin 3) := swap 0 1

def K : Set (Option (Fin 3)) := {none}

theorem frozen_carrier : fam Set.univ prem K = {σ | Perm.sign σ = 1} := by
  ext σ; simp [fam, K, prem]

theorem prem_r (i : Option (Fin 3)) : prem i r ↔ i = some 2 := by
  rcases i with _ | i
  · simp [prem, r, Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide)]
  · fin_cases i <;> simp [prem, r] <;> decide

theorem admits_iff (S : Set (Option (Fin 3))) :
    ¬ Excludes Set.univ prem id {r} S ↔ S ⊆ {some 2} := by
  rw [excludes_singleton_iff]
  simp only [not_not, Set.image_id]
  constructor
  · rintro ⟨-, h⟩ i hi
    exact (prem_r i).1 (h i hi)
  · intro h
    exact ⟨Set.mem_univ _, fun i hi => (prem_r i).2 (h hi)⟩

theorem admitted_by_withdrawing_parity : ¬ Excludes Set.univ prem id {r} {some 2} :=
  (admits_iff _).2 le_rfl

theorem parity_retained_excludes (S : Set (Option (Fin 3))) (h : none ∈ S) :
    Excludes Set.univ prem id {r} S := by
  by_contra hS
  have := (admits_iff S).1 hS h
  simp at this

theorem frozen_always_excludes (S' : Set {i // i ∉ K}) :
    Excludes (fam Set.univ prem K) (frozenPrem prem K) id {r} S' :=
  (frozen_excludes_iff r S').2 (parity_retained_excludes _ (Or.inr rfl))

theorem frozen_supports :
    {S' | IsSupport (fam Set.univ prem K) (frozenPrem prem K) id {r} Set.univ S'} = {∅} := by
  rw [setOf_isSupport_univ]
  ext S'
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    exact Set.subset_empty_iff.1 (h.2 (frozen_always_excludes ∅) (Set.empty_subset _))
  · rintro rfl
    exact ⟨frozen_always_excludes ∅, fun _ _ _ => Set.empty_subset _⟩

end Examples.ThreeValues

/-! ## Parity locality -/

section Parity

open Equiv

variable {n : ℕ}

/-- `σ` extends the partial map `f` on `dom`. -/
def Extends (dom : Finset (Fin n)) (f : Fin n → Fin n) (σ : Perm (Fin n)) : Prop :=
  ∀ x ∈ dom, σ x = f x

theorem exists_extends (dom : Finset (Fin n)) (f : Fin n → Fin n) (hf : Set.InjOn f dom) :
    ∃ σ : Perm (Fin n), Extends dom f σ := by
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (t := (Finset.univ : Finset (Fin n))) (by simp) (Finset.subset_univ _) hf
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)), fun x hx => ?_⟩
  simpa using hg x hx

theorem extends_swap_mul {dom : Finset (Fin n)} {f : Fin n → Fin n} {σ : Perm (Fin n)}
    {a b : Fin n} (ha : a ∉ dom.image f) (hb : b ∉ dom.image f) (h : Extends dom f σ) :
    Extends dom f (swap a b * σ) := by
  intro x hx
  have hfx : f x ∈ dom.image f := Finset.mem_image_of_mem f hx
  have h1 : f x ≠ a := fun e => ha (e ▸ hfx)
  have h2 : f x ≠ b := fun e => hb (e ▸ hfx)
  rw [Perm.mul_apply, h x hx, swap_apply_of_ne_of_ne h1 h2]

theorem exists_two_targets {dom : Finset (Fin n)} (f : Fin n → Fin n) (hcard : dom.card + 2 ≤ n) :
    ∃ a b, a ∉ dom.image f ∧ b ∉ dom.image f ∧ a ≠ b := by
  have h1 : (dom.image f).card ≤ dom.card := Finset.card_image_le
  have h2 : 1 < ((dom.image f)ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  exact ⟨a, b, Finset.mem_compl.1 ha, Finset.mem_compl.1 hb, hab⟩

theorem sign_swap_mul {a b : Fin n} (hab : a ≠ b) (σ : Perm (Fin n)) :
    Perm.sign (swap a b * σ) = - Perm.sign σ := by
  rw [Perm.sign_mul, Perm.sign_swap hab]; simp

theorem exists_extends_both_signs (hn : 2 ≤ n) (dom : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : Set.InjOn f dom) (hcard : dom.card ≤ n - 2) :
    ∃ σ τ : Perm (Fin n), Extends dom f σ ∧ Extends dom f τ ∧
      Perm.sign σ = 1 ∧ Perm.sign τ = -1 := by
  obtain ⟨σ, hσ⟩ := exists_extends dom f hf
  obtain ⟨a, b, ha, hb, hab⟩ := exists_two_targets f (by omega : dom.card + 2 ≤ n)
  have hτ := extends_swap_mul ha hb hσ
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
  · exact ⟨σ, _, hσ, hτ, hs, by rw [sign_swap_mul hab, hs]⟩
  · exact ⟨_, σ, hτ, hσ, by rw [sign_swap_mul hab, hs]; simp, hs⟩

theorem ncard_even_eq_ncard_odd (dom : Finset (Fin n)) (f : Fin n → Fin n)
    (hcard : dom.card + 2 ≤ n) :
    {σ : Perm (Fin n) | Extends dom f σ ∧ Perm.sign σ = 1}.ncard =
      {σ : Perm (Fin n) | Extends dom f σ ∧ Perm.sign σ = -1}.ncard := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_two_targets f hcard
  have : {σ : Perm (Fin n) | Extends dom f σ ∧ Perm.sign σ = -1} =
      (fun σ => swap a b * σ) '' {σ | Extends dom f σ ∧ Perm.sign σ = 1} := by
    ext τ
    constructor
    · rintro ⟨hτ, hs⟩
      refine ⟨swap a b * τ, ⟨extends_swap_mul ha hb hτ, ?_⟩, swap_mul_self_mul a b τ⟩
      rw [sign_swap_mul hab, hs]; simp
    · rintro ⟨σ, ⟨hσ, hs⟩, rfl⟩
      exact ⟨extends_swap_mul ha hb hσ, by rw [sign_swap_mul hab, hs]⟩
  rw [this, Set.ncard_image_of_injective _ (mul_right_injective _)]

theorem ncard_extends_eq_two_mul (dom : Finset (Fin n)) (f : Fin n → Fin n)
    (hcard : dom.card + 2 ≤ n) :
    {σ : Perm (Fin n) | Extends dom f σ}.ncard =
      2 * {σ : Perm (Fin n) | Extends dom f σ ∧ Perm.sign σ = 1}.ncard := by
  have hsplit : {σ : Perm (Fin n) | Extends dom f σ} =
      {σ | Extends dom f σ ∧ Perm.sign σ = 1} ∪ {σ | Extends dom f σ ∧ Perm.sign σ = -1} := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_union]
    rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [hs]
  have hdisj : Disjoint {σ : Perm (Fin n) | Extends dom f σ ∧ Perm.sign σ = 1}
      {σ | Extends dom f σ ∧ Perm.sign σ = -1} := by
    rw [Set.disjoint_left]
    rintro σ ⟨-, h1⟩ ⟨-, h2⟩
    rw [h1] at h2
    exact absurd h2 (by decide)
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ← ncard_even_eq_ncard_odd dom f hcard]
  ring

theorem marginal_even_eq_marginal_all (hn : 2 ≤ n) (dom : Finset (Fin n)) (f : Fin n → Fin n)
    (hcard : dom.card ≤ n - 2) :
    ({σ : Perm (Fin n) | Extends dom f σ ∧ Perm.sign σ = 1}.ncard : ℚ) /
        {σ : Perm (Fin n) | Perm.sign σ = 1}.ncard =
      ({σ : Perm (Fin n) | Extends dom f σ}.ncard : ℚ) / (Set.univ : Set (Perm (Fin n))).ncard := by
  have h1 := ncard_extends_eq_two_mul dom f (by omega)
  have h0 := ncard_extends_eq_two_mul (∅ : Finset (Fin n)) f (by simp; omega)
  have e1 : {σ : Perm (Fin n) | Extends ∅ f σ} = Set.univ := by
    ext σ; simp [Extends]
  have e2 : {σ : Perm (Fin n) | Extends ∅ f σ ∧ Perm.sign σ = 1} = {σ | Perm.sign σ = 1} := by
    ext σ; simp [Extends]
  rw [e1, e2] at h0
  have hpos : ({σ : Perm (Fin n) | Perm.sign σ = 1}.ncard : ℚ) ≠ 0 := by
    have : 0 < {σ : Perm (Fin n) | Perm.sign σ = 1}.ncard :=
      Set.ncard_pos (Set.toFinite _) |>.2 ⟨1, by simp⟩
    exact_mod_cast this.ne'
  rw [h1, h0]
  push_cast
  field_simp

theorem realized_iff_realized_even (hn : 2 ≤ n) (dom : Finset (Fin n)) (f : Fin n → Fin n)
    (hcard : dom.card ≤ n - 2) :
    (∃ σ : Perm (Fin n), Extends dom f σ) ↔ ∃ σ : Perm (Fin n), Extends dom f σ ∧ Perm.sign σ = 1 := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hf : Set.InjOn f dom := by
      intro x hx y hy hxy
      exact σ.injective (by rw [hσ x hx, hσ y hy, hxy])
    obtain ⟨σ, -, hσ, -, hs, -⟩ := exists_extends_both_signs hn dom f hf hcard
    exact ⟨σ, hσ, hs⟩
  · rintro ⟨σ, hσ, -⟩; exact ⟨σ, hσ⟩

theorem perm_eq_of_eq_off {σ g : Perm (Fin n)} (a : Fin n) (h : ∀ x, x ≠ a → σ x = g x) :
    σ = g := by
  ext x
  by_cases hx : x = a
  · subst hx
    have hy : g (g.symm (σ x)) = σ x := g.apply_symm_apply _
    by_cases hya : g.symm (σ x) = x
    · rw [hya] at hy; exact congrArg Fin.val hy.symm
    · have := h _ hya
      rw [hy] at this
      exact absurd (σ.injective this) hya
  · rw [h x hx]

theorem exists_placement_odd_only (hn : 2 ≤ n) :
    ∃ (dom : Finset (Fin n)) (f : Fin n → Fin n), dom.card = n - 1 ∧ Set.InjOn f dom ∧
      {σ : Perm (Fin n) | Extends dom f σ}.ncard = 1 ∧
      {σ : Perm (Fin n) | Extends dom f σ ∧ Perm.sign σ = 1} = ∅ := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let g : Perm (Fin n) := swap a b
  have huniq : ∀ σ, Extends (Finset.univ.erase a) g σ ↔ σ = g := by
    intro σ
    constructor
    · intro h
      exact perm_eq_of_eq_off a fun x hx => h x (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)
    · rintro rfl x _; rfl
  refine ⟨Finset.univ.erase a, g, ?_, g.injective.injOn, ?_, ?_⟩
  · simp
  · have : {σ : Perm (Fin n) | Extends (Finset.univ.erase a) g σ} = {g} := by
      ext σ; simp [huniq σ]
    rw [this, Set.ncard_singleton]
  · ext σ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h
    rw [(huniq σ).1 h, Perm.sign_swap hab]
    decide

theorem no_odd_perm_fin_one : ∀ τ : Perm (Fin 1), Perm.sign τ = 1 := by
  intro τ
  rw [Subsingleton.elim τ 1, map_one]

end Parity

end Cascade.Withdrawal.Supports
