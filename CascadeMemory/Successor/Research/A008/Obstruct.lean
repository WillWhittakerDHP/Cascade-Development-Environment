import Mathlib
import Cascade.Support

/-!
# A008 Obstruct: supports, labels and nogoods; frozen laws; parity locality

The carrier cut out by a set of requirements is the release's `Cascade.Support.fam` (the points of
the carrier meeting every retained requirement).  Excluding a reading `r` is the release's
`Cascade.Support.Excludes` at the one-answer set `{r}`, and the supports of `r` are the release's
`Cascade.Support.IsSupport` at `{r}` within the whole catalogue `Set.univ`; both are used directly.
`excludes_singleton_iff` and `isSupport_univ_iff_minimal` give the forms this file works with: `r` is
not a reading of the cut-out carrier, and inclusion-minimal excluder.

* Part 1. Supports (minimal excluders) = Label ∪ {nogoods above no label}, under the hypothesis
  `LabelCovers` (every consistent excluder contains a minimal consistent excluder), which holds
  whenever `Set ι` is well-founded under `⊂`, in particular for finite `ι`
  (`labelCovers_of_wellFoundedLT`). Witness on `ι = ℕ` that the equation fails without it.
* Part 2. Freezing a set `K` of requirements into the carrier.
* Part 3. Parity locality on `Equiv.Perm (Fin n)`.
-/

namespace Research.A008.Obstruct

open Cascade.Support (fam fam_anti Excludes IsSupport conflict_excludes_everything)

/-! ## Part 1 -/

section Supports

variable {X Y ι : Type}

/-- `S` excludes the one reading `r` exactly when `r` is not a reading of the carrier `S` cuts
out. -/
theorem excludes_singleton_iff {Γ : Set X} {prem : ι → X → Prop} {ρ : X → Y} {r : Y} {S : Set ι} :
    Excludes Γ prem ρ {r} S ↔ r ∉ ρ '' fam Γ prem S := by
  constructor
  · rintro h ⟨m, hm, hq⟩
    exact h m hm hq
  · intro h m hm hq
    exact h ⟨m, hm, hq⟩

/-- Within the whole catalogue, the supports are the inclusion-minimal excluders (Mathlib's
`Minimal`). -/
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

/-- Label of `r`: inclusion-minimal consistent excluders. -/
def Label (Γ : Set X) (prem : ι → X → Prop) (ρ : X → Y) (r : Y) : Set (Set ι) :=
  {S | Minimal (fun T => Excludes Γ prem ρ {r} T ∧ (fam Γ prem T).Nonempty) S}

/-- Nogoods: inclusion-minimal inconsistent sets. -/
def Nogoods (Γ : Set X) (prem : ι → X → Prop) : Set (Set ι) :=
  {S | Minimal (Inconsistent Γ prem) S}

/-- The weaker-than-finiteness hypothesis: every consistent excluder of `r` contains a
member of the label of `r`. -/
def LabelCovers (Γ : Set X) (prem : ι → X → Prop) (ρ : X → Y) (r : Y) : Prop :=
  ∀ T, Excludes Γ prem ρ {r} T → (fam Γ prem T).Nonempty → ∃ L ∈ Label Γ prem ρ r, L ⊆ T

variable {Γ : Set X} {prem : ι → X → Prop} {ρ : X → Y}

/-- Every label member is a support (no finiteness). -/
theorem label_subset_supports (r : Y) :
    Label Γ prem ρ r ⊆ {S | IsSupport Γ prem ρ {r} Set.univ S} := by
  rw [setOf_isSupport_univ]
  exact fun _ hL => ⟨hL.1.1, fun _ hT hTL => hL.2 ⟨hT, hL.1.2.mono (fam_anti hTL)⟩ hTL⟩

/-- Every support is a label member or a nogood above no label member (no finiteness). -/
theorem supports_subset (r : Y) :
    {S | IsSupport Γ prem ρ {r} Set.univ S} ⊆
      Label Γ prem ρ r ∪ {N | N ∈ Nogoods Γ prem ∧ ¬ ∃ L ∈ Label Γ prem ρ r, L ⊆ N} := by
  rw [setOf_isSupport_univ]
  intro S hS
  by_cases hne : (fam Γ prem S).Nonempty
  · exact Or.inl ⟨⟨hS.1, hne⟩, fun _ hT hTS => hS.2 hT.1 hTS⟩
  · have hinc : Inconsistent Γ prem S := Set.not_nonempty_iff_eq_empty.mp hne
    refine Or.inr ⟨⟨hinc, fun _ hT hTS => hS.2 (conflict_excludes_everything hT {r}) hTS⟩, ?_⟩
    rintro ⟨L, hL, hLS⟩
    exact hne (hL.1.2.mono (fam_anti (hS.2 hL.1.1 hLS)))

/-- Under `LabelCovers`, every nogood above no label member is a support. -/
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

/-- Sharp form: Supports r = Label r ∪ {N ∈ Nogoods | no label member below N}. -/
theorem supports_eq {r : Y} (hcov : LabelCovers Γ prem ρ r) :
    {S | IsSupport Γ prem ρ {r} Set.univ S} =
      Label Γ prem ρ r ∪ {N | N ∈ Nogoods Γ prem ∧ ¬ ∃ L ∈ Label Γ prem ρ r, L ⊆ N} :=
  subset_antisymm (supports_subset r)
    (Set.union_subset (label_subset_supports r) (nogood_subset_supports hcov))

theorem excludes_of_mem_union {r : Y} {T : Set ι}
    (hT : T ∈ Label Γ prem ρ r ∨ T ∈ Nogoods Γ prem) : Excludes Γ prem ρ {r} T := by
  rcases hT with h | h
  · exact h.1.1
  · exact conflict_excludes_everything h.1 {r}

/-- Supports r = Minimal (Label r ∪ Nogoods). -/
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
      have := hL.1.2.mono (fam_anti hSL)
      rw [show fam Γ prem S = ∅ from hN.1] at this
      exact Set.not_nonempty_empty this

/-- `LabelCovers` holds whenever `Set ι` is well-founded under `⊂` (e.g. `ι` finite). -/
theorem labelCovers_of_wellFoundedLT [WellFoundedLT (Set ι)] (r : Y) :
    LabelCovers Γ prem ρ r := by
  intro T hT hne
  obtain ⟨L, hLT, hL⟩ := exists_minimal_le_of_wellFoundedLT
    (fun S => Excludes Γ prem ρ {r} S ∧ (fam Γ prem S).Nonempty) T ⟨hT, hne⟩
  exact ⟨L, hL, hLT⟩

end Supports

/-! ### Boundary witness on `ι = ℕ`

Carrier: all proper subsets `A ⊊ ℕ` (points are "which requirements hold"); requirement `i`
holds at `A` iff `i ∈ A`; reading `A ↦ A.Finite`; target reading `True`.
Excluders are exactly the infinite sets, consistent excluders the infinite proper subsets
(no minimal one), and `Set.univ` is the unique nogood. -/

namespace NatWitness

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
  have hinf : L.Infinite := (excludes_iff L).1 hL.1.1
  obtain ⟨a, ha⟩ := hinf.nonempty
  have hL' : Excludes Γ prem ρ {True} (L \ {a}) := (excludes_iff _).2 (hinf.diff (Set.finite_singleton a))
  have hsub : L ⊆ L \ {a} :=
    hL.2 ⟨hL', hL.1.2.mono (fam_anti Set.diff_subset)⟩ Set.diff_subset
  exact (hsub ha).2 rfl

theorem univ_not_mem_supports : ¬ IsSupport Γ prem ρ {True} Set.univ (Set.univ : Set ℕ) := by
  rw [isSupport_univ_iff_minimal]
  intro h
  have hE : Excludes Γ prem ρ {True} (Set.univ \ {0}) :=
    (excludes_iff _).2 (Set.infinite_univ.diff (Set.finite_singleton 0))
  have := h.2 hE Set.diff_subset
  exact (this (Set.mem_univ 0)).2 rfl

/-- No support at all: every excluder is infinite, and dropping a point keeps it excluding. -/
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

/-- The sharp equation fails on `ι = ℕ`. -/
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

/-- The `Minimal (Label ∪ Nogoods)` equation fails on `ι = ℕ`. -/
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

/-- The covering clause of the conjecture also fails on `ℕ`: `ℕ \ {0}` excludes, yet no label
member and no nogood lies below it. -/
theorem excludes_without_label_or_nogood_below :
    Excludes Γ prem ρ {True} (Set.univ \ {0}) ∧
      ¬ ∃ T, (T ∈ Label Γ prem ρ True ∨ T ∈ Nogoods Γ prem) ∧ T ⊆ Set.univ \ {0} := by
  refine ⟨(excludes_iff _).2 (Set.infinite_univ.diff (Set.finite_singleton 0)), ?_⟩
  rintro ⟨T, hT | hT, hTS⟩
  · rw [label_eq_empty] at hT; exact hT
  · rw [(mem_nogoods_iff T).1 hT] at hTS
    exact (hTS (Set.mem_univ 0)).2 rfl

end NatWitness

/-! ### Small hand-built example: a nogood that is a support

`ι = Fin 2`, points `Bool`, requirement 0 says `true`, requirement 1 says `false`, the reading
is constant. Nothing consistent excludes, so the label is empty and the only support is the
nogood `{0, 1}` -- obtained from `supports_eq` (with `labelCovers_of_wellFoundedLT`), not by hand. -/

namespace TwoReq

def prem : Fin 2 → Bool → Prop := fun i x => x = decide (i = 0)

def ρ : Bool → Unit := fun _ => ()

theorem label_eq_empty : Label Set.univ prem ρ () = ∅ := by
  ext L
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hex, x, hx⟩, -⟩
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

/-- The nogood `{0,1}` is a support, via the general theorem. -/
theorem univ_mem_supports : IsSupport Set.univ prem ρ {()} Set.univ (Set.univ : Set (Fin 2)) := by
  show Set.univ ∈ {S | IsSupport Set.univ prem ρ {()} Set.univ S}
  rw [supports_eq (labelCovers_of_wellFoundedLT _)]
  refine Or.inr ⟨univ_mem_nogoods, ?_⟩
  rintro ⟨L, hL, -⟩
  rw [label_eq_empty] at hL
  exact hL

end TwoReq

/-! ## Part 2: frozen laws -/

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

/-- `S ⊆ ι \ K` excludes `r` in the frozen presentation iff `S ∪ K` excludes `r` in the
original one (no finiteness). -/
theorem frozen_excludes_iff (r : Y) (S : Set {i // i ∉ K}) :
    Excludes (fam Γ prem K) (frozenPrem prem K) ρ {r} S ↔
      Excludes Γ prem ρ {r} (Subtype.val '' S ∪ K) := by
  unfold Excludes
  rw [J_frozen]

/-- "Every excluder contains a support"; holds for finite `ι`. -/
def SupportCovers (Γ : Set X) (prem : ι → X → Prop) (ρ : X → Y) (r : Y) : Prop :=
  ∀ T, Excludes Γ prem ρ {r} T → ∃ S, IsSupport Γ prem ρ {r} Set.univ S ∧ S ⊆ T

theorem supportCovers_of_wellFoundedLT [WellFoundedLT (Set ι)] (r : Y) :
    SupportCovers Γ prem ρ r := by
  intro T hT
  obtain ⟨S, hST, hS⟩ := exists_minimal_le_of_wellFoundedLT (Excludes Γ prem ρ {r}) T hT
  exact ⟨S, isSupport_univ_iff_minimal.2 hS, hST⟩

/-- The conjecture's first clause (record fa63nbjq): `S` excludes `r` iff some label member or
some nogood lies below `S`. Needs only that every excluder contains a support. -/
theorem excludes_iff_exists_label_or_nogood {r : Y} (hcov : SupportCovers Γ prem ρ r)
    (S : Set ι) :
    Excludes Γ prem ρ {r} S ↔
      ∃ T, (T ∈ Label Γ prem ρ r ∨ T ∈ Nogoods Γ prem) ∧ T ⊆ S := by
  constructor
  · intro h
    obtain ⟨T, hT, hTS⟩ := hcov S h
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

/-- Frozen supports, pointwise: `S'` is a frozen support iff its image in `ι` is minimal in
`{S \ K | S a support of r}`. Hypothesis: every excluder contains a support (finite `ι`). -/
theorem mem_frozen_supports_iff {r : Y} (hcov : SupportCovers Γ prem ρ r)
    (S' : Set {i // i ∉ K}) :
    IsSupport (fam Γ prem K) (frozenPrem prem K) ρ {r} Set.univ S' ↔
      Minimal (fun A => ∃ S, IsSupport Γ prem ρ {r} Set.univ S ∧ A = S \ K) (Subtype.val '' S') := by
  rw [isSupport_univ_iff_minimal]
  constructor
  · intro hS'
    have hex : Excludes Γ prem ρ {r} (Subtype.val '' S' ∪ K) := (frozen_excludes_iff r S').1 hS'.1
    have hmin : ∀ T' : Set {i // i ∉ K}, Excludes Γ prem ρ {r} (Subtype.val '' T' ∪ K) →
        T' ⊆ S' → S' ⊆ T' := fun T' hT' hTS => hS'.2 ((frozen_excludes_iff r T').2 hT') hTS
    obtain ⟨S, hS, hSsub⟩ := hcov _ hex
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
    obtain ⟨S₂, hS₂, hS₂sub⟩ := hcov _ hT'ex
    have h₂ : S₂ \ K ⊆ Subtype.val '' T' := by
      intro i hi
      rcases hS₂sub hi.1 with h | h
      · exact h
      · exact absurd h hi.2
    have hle : S₂ \ K ⊆ Subtype.val '' S' := h₂.trans (Set.image_mono hTS)
    have := hmin ⟨S₂, hS₂, rfl⟩ hle
    exact (Set.image_subset_image_iff Subtype.val_injective).1 (this.trans h₂)

/-- Frozen supports, as sets: transported to `ι`, they are exactly the minimal members of
`{S \ K | S a support of r}`. -/
theorem frozen_supports_eq {r : Y} (hcov : SupportCovers Γ prem ρ r) :
    (Set.image Subtype.val) '' {S' | IsSupport (fam Γ prem K) (frozenPrem prem K) ρ {r} Set.univ S'} =
      {A | Minimal (fun A => ∃ S, IsSupport Γ prem ρ {r} Set.univ S ∧ A = S \ K) A} := by
  ext A
  constructor
  · rintro ⟨S', hS', rfl⟩
    exact (mem_frozen_supports_iff hcov S').1 hS'
  · intro hA
    obtain ⟨S, -, hAS⟩ := hA.1
    refine ⟨Subtype.val ⁻¹' A, (mem_frozen_supports_iff hcov _).2 ?_, ?_⟩
    · rw [hAS, val_image_preimage_diff, ← hAS]; exact hA
    · rw [hAS, val_image_preimage_diff]

end Frozen

/-! ### Instance: parity on permutations of `Fin 3`

Catalogue `Option (Fin 3)`: `none` is the parity requirement (`sign σ = 1`), `some i` the
placement window "σ fixes i" (base pose the identity). Carrier: all permutations.
Reading: the permutation itself. Target: `swap 0 1`. Freezing `K = {none}` gives the
carrier of even permutations with the placement windows as catalogue. -/

namespace Fin3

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

/-- Unfrozen presentation: `swap 0 1` is admitted by `S` iff `S ⊆ {window 2}`; in particular
by withdrawing parity and windows 0 and 1, and never while parity is retained. -/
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

/-- Frozen presentation: no withdrawal of placement windows admits `swap 0 1`
(a corollary of `frozen_excludes_iff`). -/
theorem frozen_always_excludes (S' : Set {i // i ∉ K}) :
    Excludes (fam Set.univ prem K) (frozenPrem prem K) id {r} S' :=
  (frozen_excludes_iff r S').2 (parity_retained_excludes _ (Or.inr rfl))

/-- Hence the frozen supports of `swap 0 1` are just `{∅}`. -/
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

end Fin3

/-! ## Part 3: parity locality -/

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

/-- Parity locality: for `n ≥ 2` and a partial injection on at most `n - 2` points, extensions
of both signs exist. -/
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

/-- Counting form (no injectivity needed): on at most `n - 2` points, even and odd extenders
are equinumerous. -/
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

/-- Marginals coincide (k ≤ n - 2): under the uniform law on even permutations and on all
permutations, the probability that the placement `f` on `dom` occurs is the same. -/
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

/-- Support form (k ≤ n - 2): a placement occurs in some permutation iff in some even one. -/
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

/-- Two permutations agreeing off one point are equal. -/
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

/-- k = n - 1: a placement on `n - 1` points that occurs (in the transposition of the first two
points) but only in odd permutations; so the even and all-permutation marginals differ. -/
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

/-- `n ≥ 2` is needed: on `Fin 1` there is no odd permutation. -/
theorem no_odd_perm_fin_one : ∀ τ : Perm (Fin 1), Perm.sign τ = 1 := by
  intro τ
  rw [Subsingleton.elim τ 1, map_one]

end Parity

end Research.A008.Obstruct
