import Cascade.Support
import Organization.Incidence
import CascadeMemory.Inquiry.Issues.MentionSome
import CascadeMemory.Withdrawal.Resolution

open Cascade.Inquiry.Issues.MentionSome (up_subset_exImg up_antitone exImg_mono)

/-!
# Grounds of a demand, and what a shrinking family settles

A demand is a relation `R m a`: in situation `m` the response `a` is acceptable.  For a family `Γ` of situations,
`up R Γ` are the responses acceptable throughout it and `exImg R Γ` those acceptable somewhere in it; `T R Γ` are the
undecided ones.  `Γ_S = Cascade.Support.fam base prem S` is the family that the premise set `S` admits.

* **What shrinking settles.**  When `Γ` shrinks to a nonempty `Γ'`, the newly settled responses are the disjoint union
  of those that become uniformly acceptable and those that become acceptable nowhere (`T_sdiff`, `T_pieces_disjoint`,
  `T_pieces_subset`), and `T` shrinks properly exactly when one of the two parts changes (`T_ssubset_iff`).  An empty
  `Γ'` breaks the law, the first inclusion and the corollary (`T_sdiff_needs_nonempty`).  Being acceptable nowhere is
  being uniformly unacceptable (`compl_exImg`), so where nothing is uniformly acceptable on `Γ'` all that is newly
  settled is settled negatively, also for empty `Γ'` (`T_sdiff_of_up_empty`).
* **Families of premise sets.**  `Dset R base prem C a` are the subsets of the catalogue `C` that warrant `a`: the
  family `Cascade.Withdrawal.Warranting` cut down to `C` (`Dset_eq_cut_warranting`), which changes neither its grounds
  in `C` nor completeness there (`grounds_cut`, `minComplete_cut`).  Its grounds are the supports for excluding `False`
  from the question `m ↦ R m a` (`mem_min_Dset_iff_isSupport`).
* **Labels.**  The demand `Limits.Rflat` has the resolving sets of `Cascade.Withdrawal.LabelLoss.R` and keeps a response
  that `R` loses (`Limits.flat_keeps_both`), and no injective relabelling of responses carries it into `R`
  (`Limits.flat_not_relabelling`).  The resolving sets do not determine which premise sets warrant a common response
  (`common_warrant_not_of_resolving`).
-/

namespace Cascade.Support.Grounds

open _root_.Organization.Incidence Cascade.Support
open Cascade.Withdrawal (Grounds MinComplete Resolving Warrants resolving_eq_of_forall_iff warranting_eq_excluding
  warrants_iff_excludes grounds_excluding_iff LabelLoss.R)
open Cascade.Withdrawal.LabelLoss (Prem Resp prem)

/-! ## What a shrinking family settles -/

section Transition
variable {M A : Type} (R : M → A → Prop)

theorem mem_up (Γ : Set M) (a : A) : a ∈ up R Γ ↔ ∀ m ∈ Γ, R m a := Iff.rfl
theorem mem_exImg (Γ : Set M) (a : A) :
    a ∈ exImg R Γ ↔ ∃ m ∈ Γ, R m a := Iff.rfl

/-- The undecided responses: acceptable somewhere in `Γ`, but not throughout. -/
def T (Γ : Set M) : Set A := exImg R Γ \ up R Γ

theorem T_sdiff {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    T R Γ \ T R Γ' = (up R Γ' \ up R Γ) ∪ (exImg R Γ \ exImg R Γ') := by
  have h1 := up_antitone R hsub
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

theorem T_pieces_disjoint {Γ' : Set M} (Γ : Set M) (hne : Γ'.Nonempty) :
    Disjoint (up R Γ' \ up R Γ) (exImg R Γ \ exImg R Γ') :=
  Set.disjoint_left.2 fun _ h h' => h'.2 (up_subset_exImg R hne h.1)

theorem T_pieces_subset {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    up R Γ' \ up R Γ ⊆ T R Γ ∧ exImg R Γ \ exImg R Γ' ⊆ T R Γ := by
  have := T_sdiff R hsub hne
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h : a ∈ T R Γ \ T R Γ' := by rw [this]; exact Or.inl ha
    exact h.1
  · have h : a ∈ T R Γ \ T R Γ' := by rw [this]; exact Or.inr ha
    exact h.1

theorem T_mono {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) : T R Γ' ⊆ T R Γ :=
  fun _ ⟨hP, hW⟩ => ⟨exImg_mono R hsub hP, fun h => hW (up_antitone R hsub h)⟩

theorem ssub_iff {α : Type} {X Y : Set α} (h : X ⊆ Y) : X ⊂ Y ↔ (Y \ X).Nonempty := by
  rw [Set.ssubset_iff_of_subset h]
  exact ⟨fun ⟨x, hx, hx'⟩ => ⟨x, hx, hx'⟩, fun ⟨x, hx, hx'⟩ => ⟨x, hx, hx'⟩⟩

theorem T_ssubset_iff {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hne : Γ'.Nonempty) :
    T R Γ' ⊂ T R Γ ↔ up R Γ ⊂ up R Γ' ∨ exImg R Γ' ⊂ exImg R Γ := by
  rw [ssub_iff (T_mono R hsub), ssub_iff (up_antitone R hsub), ssub_iff (exImg_mono R hsub),
    T_sdiff R hsub hne, Set.union_nonempty]

theorem compl_exImg (Γ : Set M) : (exImg R Γ)ᶜ = up (fun m a => ¬ R m a) Γ := by
  ext a
  simp only [Set.mem_compl_iff, mem_exImg, mem_up, not_exists, not_and]

theorem T_sdiff_of_up_empty {Γ Γ' : Set M} (hsub : Γ' ⊆ Γ) (hW' : up R Γ' = ∅) :
    up R Γ = ∅ ∧
      T R Γ \ T R Γ' = up (fun m a => ¬ R m a) Γ' \ up (fun m a => ¬ R m a) Γ := by
  have hW : up R Γ = ∅ := Set.eq_empty_of_subset_empty (hW' ▸ up_antitone R hsub)
  refine ⟨hW, ?_⟩
  rw [← compl_exImg, ← compl_exImg]
  ext a
  simp only [T, hW, hW', Set.sdiff_empty, Set.mem_sdiff, Set.mem_compl_iff, not_not]
  tauto

end Transition

/-- One situation, one response, never acceptable. -/
def Rnone : Unit → Unit → Prop := fun _ _ => False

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

/-! ## Families of warranting premise sets -/

section Grounds
variable {M A P' : Type} (R : M → A → Prop) (base : Set M) (prem : P' → M → Prop) (C : Set P')

/-- Premise sets within `C` that warrant `a`: `a ∈ up R Γ_S`, `Γ_S = fam base prem S`. -/
def Dset (a : A) : Set (Set P') := {S | S ⊆ C ∧ a ∈ up R (fam base prem S)}

variable {R base prem C}

theorem mem_Dset {a : A} {S : Set P'} :
    S ∈ Dset R base prem C a ↔ S ⊆ C ∧ a ∈ up R (fam base prem S) := Iff.rfl

theorem Dset_eq_cut_warranting (a : A) :
    Dset R base prem C a = {S | S ⊆ C ∧ S ∈ Cascade.Withdrawal.Warranting R base prem a} := rfl

theorem grounds_cut (U : Set (Set P')) (C : Set P') :
    Grounds {S | S ⊆ C ∧ S ∈ U} C = Grounds U C := by
  ext S
  constructor
  · rintro ⟨hSC, ⟨-, hS⟩, hmin⟩
    exact ⟨hSC, hS, fun T hT hTU => hmin T hT ⟨hT.subset.trans hSC, hTU⟩⟩
  · rintro ⟨hSC, hS, hmin⟩
    exact ⟨hSC, ⟨hSC, hS⟩, fun T hT hTU => hmin T hT hTU.2⟩

theorem minComplete_cut (U : Set (Set P')) (C : Set P') :
    MinComplete {S | S ⊆ C ∧ S ∈ U} C ↔ MinComplete U C := by
  constructor
  · intro h T hT hTU
    obtain ⟨S, hST, ⟨-, hS⟩, hmin⟩ := h T hT ⟨hT, hTU⟩
    exact ⟨S, hST, hS, fun V hV hVU => hmin V hV ⟨(hV.subset.trans hST).trans hT, hVU⟩⟩
  · intro h T hT hTU
    obtain ⟨S, hST, hS, hmin⟩ := h T hT hTU.2
    exact ⟨S, hST, ⟨hST.trans hT, hS⟩, fun V hV hVU => hmin V hV hVU.2⟩

variable (R base prem C) in
theorem Dset_eq_excludes (a : A) :
    Dset R base prem C a = {S | S ⊆ C ∧ Excludes base prem (fun m => R m a) {False} S} := by
  ext S
  exact and_congr_right fun _ => warrants_iff_excludes a S

variable (R base prem C) in
theorem mem_min_Dset_iff_isSupport (a : A) (S : Set P') :
    S ∈ Grounds (Dset R base prem C a) C ↔ IsSupport base prem (fun m => R m a) {False} C S := by
  rw [Dset_eq_cut_warranting, grounds_cut, warranting_eq_excluding, grounds_excluding_iff]

theorem min_principal {α : Type} {K C : Set α} (hK : K ⊆ C) :
    Grounds {S | S ⊆ C ∧ K ⊆ S} C = {K} := by
  ext S
  constructor
  · rintro ⟨-, ⟨-, hKS⟩, hmin⟩
    by_contra hne
    exact hmin K (Set.ssubset_iff_subset_ne.2 ⟨hKS, fun h => hne h.symm⟩) ⟨hK, subset_rfl⟩
  · rintro rfl
    exact ⟨hK, ⟨hK, subset_rfl⟩, fun T hT hTD =>
      (Set.ssubset_iff_subset_ne.1 hT).2 (Set.Subset.antisymm hT.subset hTD.2)⟩

end Grounds

/-! ## The resolving sets do not carry the labels -/

/-- Both responses acceptable exactly where `p` holds. -/
def Limits.Rflat : Bool × Bool → Resp → Prop := fun m _ => m.1 = true

namespace Limits

theorem flat_sameIssue :
    ∀ Δ ⊆ (Set.univ : Set (Bool × Bool)),
      (∃ x, ∀ m ∈ Δ, LabelLoss.R m x) ↔ (∃ x, ∀ m ∈ Δ, Rflat m x) := by
  intro Δ _
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨.a, fun m hm => ?_⟩
    cases x
    · exact hx m hm
    · exact (hx m hm).1
  · rintro ⟨x, hx⟩
    exact ⟨.a, fun m hm => hx m hm⟩

theorem flat_keeps_both :
    Resolving LabelLoss.R Set.univ prem = Resolving Rflat Set.univ prem ∧
      Warrants Rflat Set.univ prem .b (Set.univ \ {Prem.q}) ∧
      ¬ Warrants LabelLoss.R Set.univ prem .b (Set.univ \ {Prem.q}) :=
  ⟨resolving_eq_of_forall_iff flat_sameIssue prem, fun _ hm => hm.2 .p ⟨trivial, by simp⟩,
    Withdrawal.LabelLoss.label_loss.2.2.1⟩

theorem flat_not_relabelling :
    ¬ ∃ σ : Resp → Resp, Function.Injective σ ∧ ∀ m x, Rflat m x → LabelLoss.R m (σ x) := by
  rintro ⟨σ, hσ, h⟩
  have ha := h (true, false) .a rfl
  have hb := h (true, false) .b rfl
  have hne : σ .a ≠ σ .b := fun e => by cases hσ e
  generalize σ .a = x at ha hne
  generalize σ .b = y at hb hne
  cases x <;> cases y <;> simp_all [LabelLoss.R]

end Limits

theorem common_warrant_not_of_resolving :
    let R₁ : Bool × Bool → Resp → Prop := fun m x => match x with
      | .a => m.1 = true
      | .b => m.2 = true
    let R₂ : Bool × Bool → Resp → Prop := fun m _ => m.1 = true ∨ m.2 = true
    Resolving R₁ Set.univ prem = Resolving R₂ Set.univ prem ∧
      (¬ ∃ x, Warrants R₁ Set.univ prem x {.p} ∧ Warrants R₁ Set.univ prem x (Set.univ \ {.p})) ∧
      ∃ x, Warrants R₂ Set.univ prem x {.p} ∧ Warrants R₂ Set.univ prem x (Set.univ \ {.p}) := by
  intro R₁ R₂
  refine ⟨Set.ext fun S => ⟨?_, ?_⟩, ?_, .a, fun m hm => .inl (hm.2 .p rfl),
    fun m hm => .inr (hm.2 .q ⟨trivial, nofun⟩)⟩
  · rintro ⟨x | x, hx⟩
    exacts [⟨.a, fun m hm => .inl (hx m hm)⟩, ⟨.a, fun m hm => .inr (hx m hm)⟩]
  · rintro ⟨x, hx⟩
    by_cases hp : Prem.p ∈ S
    · exact ⟨.a, fun m hm => hm.2 .p hp⟩
    by_cases hq : Prem.q ∈ S
    · exact ⟨.b, fun m hm => hm.2 .q hq⟩
    have : R₂ (false, false) x := hx _ ⟨trivial, fun r hr => by cases r <;> contradiction⟩
    simp [R₂] at this
  · rintro ⟨x | x, hp, hq⟩
    · have : R₁ (false, true) .a :=
        hq _ ⟨trivial, fun r hr => by cases r; exacts [(hr.2 rfl).elim, rfl]⟩
      simp [R₁] at this
    · have : R₁ (true, false) .b := hp _ ⟨trivial, fun r hr => by cases hr; rfl⟩
      simp [R₁] at this

end Cascade.Support.Grounds
