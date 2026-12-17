import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Logic.Equiv.Basic
import CascadeMemory.Corpus.Withdrawal.Generated

/-!
# A008: composing admission across a cut

Research Lean, commission A008 (formalizer-1). Not part of any release. Self-contained (Mathlib only).

A *side* is a type of witnesses `X` with a separator value `σ : X → T`, a reading `q : X → U` and a
violation set `v : X → Set C`. A side admits `(t, u)` under the withdrawal `D` when some witness with
separator value `t` and reading `u` violates only withdrawn requirements (`AdmS`).

* Item 1: the general model (`AdmW`: whole witnesses `W` with restrictions to both sides, violation
  set the union of the halves') is sound for the composed admission (`admW_sound`); the converse holds
  exactly under `GlueCond` (`complete_iff_glueCond`), and, with finite violation sets, exactly under
  its restriction to pointwise-minimal pairs (`glueCond_iff_on_minimal`). The glued
  model satisfies `GlueCond` (`compose_adm_shared`, `compose_adm` for disjoint catalogues).
  Boundary: `diagonal_overadmits`.
* Item 2: up-closure / minimal-member lemmas and the minimal form (`minimal_form_shared`,
  `minimal_form`); boundary `minimal_form_needs_finite`.
* Item 3: admission matrices, their product, associativity, up-set form, and paths
  (`pathMat_eq_chainMat`, `chainMat_succ`).
* Item 4: supports (`supports_iff`).
-/

namespace Research.A008.Compose

open Set
open Corpus.Withdrawal (Generated)

/-! ## Sides -/

section Side

variable {X T U C : Type*}

/-- One side's admission of separator value `t` and reading `u` under the withdrawal `D`. -/
def AdmS (σ : X → T) (q : X → U) (v : X → Set C) (t : T) (u : U) (D : Set C) : Prop :=
  ∃ x, σ x = t ∧ q x = u ∧ v x ⊆ D

/-- The violation sets of the witnesses at `(t, u)`. -/
def VS (σ : X → T) (q : X → U) (v : X → Set C) (t : T) (u : U) : Set (Set C) :=
  {A | ∃ x, σ x = t ∧ q x = u ∧ v x = A}

theorem admS_iff_VS (σ : X → T) (q : X → U) (v : X → Set C) (t : T) (u : U) (D : Set C) :
    AdmS σ q v t u D ↔ ∃ A ∈ VS σ q v t u, A ⊆ D := by
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    exact ⟨v x, ⟨x, h1, h2, rfl⟩, h3⟩
  · rintro ⟨_, ⟨x, h1, h2, rfl⟩, h3⟩
    exact ⟨x, h1, h2, h3⟩

/-- Exchanging the roles of separator and reading. -/
theorem admS_swap (σ : X → T) (q : X → U) (v : X → Set C) (t : T) (u : U) (D : Set C) :
    AdmS σ q v t u D ↔ AdmS q σ v u t D := by
  constructor <;> rintro ⟨x, h1, h2, h3⟩ <;> exact ⟨x, h2, h1, h3⟩

/-- Embedding a catalogue: admission with embedded violations is admission of the preimage. -/
theorem admS_image {C' : Type*} (f : C → C') (σ : X → T) (q : X → U) (v : X → Set C) (t : T)
    (u : U) (D : Set C') :
    AdmS σ q (fun x => f '' v x) t u D ↔ AdmS σ q v t u (f ⁻¹' D) := by
  simp only [AdmS, Set.image_subset_iff]

theorem admS_mono (σ : X → T) (q : X → U) (v : X → Set C) (t : T) (u : U) {D D' : Set C}
    (h : D ⊆ D') : AdmS σ q v t u D → AdmS σ q v t u D' := by
  rintro ⟨x, h1, h2, h3⟩
  exact ⟨x, h1, h2, h3.trans h⟩

end Side

/-! ## Up-closure and minimal members (item 2, key lemmas) -/

section Families

variable {α : Type*}

/-! The up-closure of a family of sets is `Corpus.Withdrawal.Generated`: the sets that contain a
member of the family. -/

/-- Inclusion-minimal members of a family (Mathlib's `Minimal`). -/
def minSet (F : Set (Set α)) : Set (Set α) := {A | Minimal (· ∈ F) A}

theorem minSet_subset (F : Set (Set α)) : minSet F ⊆ F := fun _ h => h.1

theorem subset_generated (F : Set (Set α)) : F ⊆ Generated F := fun A h => ⟨A, h, subset_rfl⟩

/-- **Minimal of the up-closure is Minimal** (no finiteness needed). -/
theorem minSet_generated (F : Set (Set α)) : minSet (Generated F) = minSet F := by
  ext A
  constructor
  · rintro ⟨⟨B, hB, hBA⟩, hmin⟩
    have hAB : A ⊆ B := hmin (subset_generated F hB) hBA
    have : A = B := Set.Subset.antisymm hAB hBA
    subst this
    exact ⟨hB, fun C hC hCA => hmin (subset_generated F hC) hCA⟩
  · rintro ⟨hA, hmin⟩
    refine ⟨subset_generated F hA, ?_⟩
    rintro D ⟨B, hB, hBD⟩ hDA
    exact (hmin hB (hBD.trans hDA)).trans hBD

/-- A finite member of a family lies above a minimal member. -/
theorem exists_minSet_subset {F : Set (Set α)} {A : Set α} (hA : A ∈ F) (hfin : A.Finite) :
    ∃ B ∈ minSet F, B ⊆ A := by
  have hs : {B | B ∈ F ∧ B ⊆ A}.Finite := hfin.finite_subsets.subset (fun B hB => hB.2)
  obtain ⟨B, hBA, hB⟩ := hs.exists_le_minimal (show A ∈ {B | B ∈ F ∧ B ⊆ A} from ⟨hA, subset_rfl⟩)
  exact ⟨B, ⟨hB.1.1, fun C hC hCB => hB.2 ⟨hC, hCB.trans hBA⟩ hCB⟩, hBA⟩

/-- **Up-closure of Minimal is the up-closure**, when members are finite. -/
theorem generated_minSet {F : Set (Set α)} (hfin : ∀ A ∈ F, A.Finite) :
    Generated (minSet F) = Generated F := by
  ext D
  constructor
  · rintro ⟨B, hB, h⟩
    exact ⟨B, hB.1, h⟩
  · rintro ⟨A, hA, h⟩
    obtain ⟨B, hB, hBA⟩ := exists_minSet_subset hA (hfin A hA)
    exact ⟨B, hB, hBA.trans h⟩

/-- Combining two indexed families by a monotone operation commutes with passing to minimal
members, up to up-closure, when members are finite. -/
theorem generated_comb {β γ ι : Type*} (f : Set α → Set β → Set γ)
    (hf : ∀ A A' B B', A ⊆ A' → B ⊆ B' → f A B ⊆ f A' B')
    (P : ι → Set (Set α)) (Q : ι → Set (Set β))
    (hP : ∀ t, ∀ A ∈ P t, A.Finite) (hQ : ∀ t, ∀ B ∈ Q t, B.Finite) :
    Generated {D | ∃ t, ∃ A ∈ P t, ∃ B ∈ Q t, f A B = D} =
      Generated {D | ∃ t, ∃ A ∈ minSet (P t), ∃ B ∈ minSet (Q t), f A B = D} := by
  ext D
  constructor
  · rintro ⟨_, ⟨t, A, hA, B, hB, rfl⟩, hD⟩
    obtain ⟨A', hA', hA'A⟩ := exists_minSet_subset hA (hP t A hA)
    obtain ⟨B', hB', hB'B⟩ := exists_minSet_subset hB (hQ t B hB)
    exact ⟨f A' B', ⟨t, A', hA', B', hB', rfl⟩, (hf _ _ _ _ hA'A hB'B).trans hD⟩
  · rintro ⟨_, ⟨t, A, hA, B, hB, rfl⟩, hD⟩
    exact ⟨_, ⟨t, A, hA.1, B, hB.1, rfl⟩, hD⟩

/-- Boundary: the tails `[n, ∞)` have no minimal member, though the family is nonempty (so its
up-closure, e.g. `univ`, is admitted). -/
theorem tails_no_minimal :
    minSet {A : Set ℕ | ∃ n, Ici n = A} = ∅ ∧
      (univ : Set ℕ) ∈ Generated {A : Set ℕ | ∃ n, Ici n = A} := by
  refine ⟨?_, ⟨Ici 0, ⟨0, rfl⟩, subset_univ _⟩⟩
  ext A
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨⟨n, rfl⟩, hmin⟩
  have h := hmin ⟨n + 1, rfl⟩ (Ici_subset_Ici.2 (Nat.le_succ n)) (mem_Ici.2 (le_refl n))
  exact Nat.not_succ_le_self n (mem_Ici.1 h)

end Families

/-! ## Item 1: the general model and the glued model (shared catalogue) -/

section General

variable {XL XR W T U V C : Type*}
variable (σL : XL → T) (qL : XL → U) (vL : XL → Set C)
variable (σR : XR → T) (qR : XR → V) (vR : XR → Set C)

/-- The composed admission: some separator value admitted by both sides. -/
def Composed (u : U) (v : V) (D : Set C) : Prop :=
  ∃ t, AdmS σL qL vL t u D ∧ AdmS σR qR vR t v D

/-- Whole admission in the general model: whole witnesses `W` with restrictions `rL`, `rR`; the
reading of `w` is `(qL (rL w), qR (rR w))` and its violation set is the union of its halves'. -/
def AdmW (rL : W → XL) (rR : W → XR) (u : U) (v : V) (D : Set C) : Prop :=
  ∃ w, qL (rL w) = u ∧ qR (rR w) = v ∧ vL (rL w) ∪ vR (rR w) ⊆ D

/-- **Soundness of exclusion, no gluing needed.** If the whole witnesses restrict to matching halves,
whole admission implies composed admission (so composed exclusion implies whole exclusion). -/
theorem admW_sound (rL : W → XL) (rR : W → XR) (hσ : ∀ w, σL (rL w) = σR (rR w))
    {u : U} {v : V} {D : Set C} :
    AdmW qL vL qR vR rL rR u v D → Composed σL qL vL σR qR vR u v D := by
  rintro ⟨w, rfl, rfl, h⟩
  exact ⟨σL (rL w), ⟨rL w, rfl, rfl, subset_union_left.trans h⟩,
    ⟨rR w, (hσ w).symm, rfl, subset_union_right.trans h⟩⟩

/-- The gluing condition: every matching pair of halves is dominated by a whole witness with the
same reading and no more violations. -/
def GlueCond (rL : W → XL) (rR : W → XR) : Prop :=
  ∀ x y, σL x = σR y → ∃ w, qL (rL w) = qL x ∧ qR (rR w) = qR y ∧
    vL (rL w) ∪ vR (rR w) ⊆ vL x ∪ vR y

/-- **Exact condition for the converse.** Composed admission implies whole admission for every
reading and withdrawal iff `GlueCond`. -/
theorem complete_iff_glueCond (rL : W → XL) (rR : W → XR) :
    (∀ u v D, Composed σL qL vL σR qR vR u v D → AdmW qL vL qR vR rL rR u v D) ↔
      GlueCond σL qL vL σR qR vR rL rR := by
  constructor
  · intro h x y hxy
    obtain ⟨w, h1, h2, h3⟩ := h (qL x) (qR y) (vL x ∪ vR y)
      ⟨σL x, ⟨x, rfl, rfl, subset_union_left⟩, ⟨y, hxy.symm, rfl, subset_union_right⟩⟩
    exact ⟨w, h1, h2, h3⟩
  · rintro hg u v D ⟨t, ⟨x, hx, rfl, hxD⟩, ⟨y, hy, rfl, hyD⟩⟩
    obtain ⟨w, h1, h2, h3⟩ := hg x y (hx.trans hy.symm)
    exact ⟨w, h1, h2, h3.trans (union_subset hxD hyD)⟩

/-- **compose_adm, general model.** Under matching restrictions and `GlueCond`, whole admission is
composed admission. -/
theorem admW_iff_composed (rL : W → XL) (rR : W → XR) (hσ : ∀ w, σL (rL w) = σR (rR w))
    (hg : GlueCond σL qL vL σR qR vR rL rR) (u : U) (v : V) (D : Set C) :
    AdmW qL vL qR vR rL rR u v D ↔ Composed σL qL vL σR qR vR u v D :=
  ⟨admW_sound σL qL vL σR qR vR rL rR hσ,
    (complete_iff_glueCond σL qL vL σR qR vR rL rR).2 hg u v D⟩

/-- **With finite violation sets, gluing need only hold on pointwise-minimal pairs**: `GlueCond`
is equivalent to its restriction to pairs whose halves are each inclusion-minimal at their own
`(separator, reading)`. -/
theorem glueCond_iff_on_minimal (rL : W → XL) (rR : W → XR)
    (hfL : ∀ x, (vL x).Finite) (hfR : ∀ y, (vR y).Finite) :
    GlueCond σL qL vL σR qR vR rL rR ↔
      ∀ x y, σL x = σR y → vL x ∈ minSet (VS σL qL vL (σL x) (qL x)) →
        vR y ∈ minSet (VS σR qR vR (σR y) (qR y)) →
        ∃ w, qL (rL w) = qL x ∧ qR (rR w) = qR y ∧ vL (rL w) ∪ vR (rR w) ⊆ vL x ∪ vR y := by
  constructor
  · intro h x y hxy _ _
    exact h x y hxy
  · intro h x y hxy
    obtain ⟨A, hA, hAx⟩ := exists_minSet_subset
      (F := VS σL qL vL (σL x) (qL x)) ⟨x, rfl, rfl, rfl⟩ (hfL x)
    obtain ⟨B, hB, hBy⟩ := exists_minSet_subset
      (F := VS σR qR vR (σR y) (qR y)) ⟨y, rfl, rfl, rfl⟩ (hfR y)
    obtain ⟨x', hx'σ, hx'q, rfl⟩ := hA.1
    obtain ⟨y', hy'σ, hy'q, rfl⟩ := hB.1
    obtain ⟨w, h1, h2, h3⟩ := h x' y' (hx'σ.trans (hxy.trans hy'σ.symm))
      (by rw [hx'σ, hx'q]; exact hA) (by rw [hy'σ, hy'q]; exact hB)
    exact ⟨w, h1.trans hx'q, h2.trans hy'q, h3.trans (union_subset_union hAx hBy)⟩

/-- The glued model's whole witnesses: matching pairs. -/
def Matched := {p : XL × XR // σL p.1 = σR p.2}

theorem glueCond_matched :
    GlueCond σL qL vL σR qR vR (W := Matched σL σR) (fun p => p.1.1) (fun p => p.1.2) :=
  fun x y hxy => ⟨⟨(x, y), hxy⟩, rfl, rfl, subset_rfl⟩

/-- **compose_adm, glued model, shared catalogue.** -/
theorem compose_adm_shared (u : U) (v : V) (D : Set C) :
    AdmW qL vL qR vR (W := Matched σL σR) (fun p => p.1.1) (fun p => p.1.2) u v D ↔
      Composed σL qL vL σR qR vR u v D :=
  admW_iff_composed σL qL vL σR qR vR _ _ (fun p => p.2) (glueCond_matched σL qL vL σR qR vR) u v D

end General

/-- **compose_adm, glued model, disjoint catalogues** `CL ⊕ CR`. Whole witnesses are matched pairs
violating `inl '' vL x ∪ inr '' vR y`; the left side sees the left part of `D`, the right side the
right part. -/
theorem compose_adm {XL XR T U V CL CR : Type*}
    (σL : XL → T) (qL : XL → U) (vL : XL → Set CL)
    (σR : XR → T) (qR : XR → V) (vR : XR → Set CR) (u : U) (v : V) (D : Set (CL ⊕ CR)) :
    AdmW qL (fun x => Sum.inl '' vL x) qR (fun y => Sum.inr '' vR y)
        (W := Matched σL σR) (fun p => p.1.1) (fun p => p.1.2) u v D ↔
      ∃ t, AdmS σL qL vL t u (Sum.inl ⁻¹' D) ∧ AdmS σR qR vR t v (Sum.inr ⁻¹' D) := by
  rw [compose_adm_shared]
  simp only [Composed, admS_image]

/-- **Boundary: without gluing, composition over-admits.** Two Boolean halves, trivial separator,
no requirements, whole witnesses only the diagonal (`W = Bool`, both restrictions the identity). The
reading `(false, true)` is admitted by the composition under the empty withdrawal but by no whole
witness under any withdrawal; `GlueCond` fails. -/
theorem diagonal_overadmits :
    let σ : Bool → Unit := fun _ => ()
    let v : Bool → Set Empty := fun _ => ∅
    Composed σ id v σ id v false true ∅ ∧
      (∀ D, ¬ AdmW id v id v (W := Bool) id id false true D) ∧
      ¬ GlueCond σ id v σ id v (W := Bool) id id := by
  intro σ v
  refine ⟨⟨(), ⟨false, rfl, rfl, subset_rfl⟩, ⟨true, rfl, rfl, subset_rfl⟩⟩, ?_, ?_⟩
  · rintro D ⟨w, h1, h2, -⟩
    simp only [id] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)
  · intro h
    obtain ⟨w, h1, h2, -⟩ := h false true rfl
    simp only [id] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)

/-! ## Item 2: minimal form -/

section Minimal

variable {XL XR W T U V C : Type*}
variable (σL : XL → T) (qL : XL → U) (vL : XL → Set C)
variable (σR : XR → T) (qR : XR → V) (vR : XR → Set C)

theorem composed_eq_generated (u : U) (v : V) :
    {D | Composed σL qL vL σR qR vR u v D} =
      Generated {D | ∃ t, ∃ A ∈ VS σL qL vL t u, ∃ B ∈ VS σR qR vR t v, A ∪ B = D} := by
  ext D
  constructor
  · rintro ⟨t, ⟨x, hx1, hx2, hx3⟩, ⟨y, hy1, hy2, hy3⟩⟩
    exact ⟨_, ⟨t, _, ⟨x, hx1, hx2, rfl⟩, _, ⟨y, hy1, hy2, rfl⟩, rfl⟩, union_subset hx3 hy3⟩
  · rintro ⟨_, ⟨t, _, ⟨x, hx1, hx2, rfl⟩, _, ⟨y, hy1, hy2, rfl⟩, rfl⟩, h⟩
    exact ⟨t, ⟨x, hx1, hx2, subset_union_left.trans h⟩, ⟨y, hy1, hy2, subset_union_right.trans h⟩⟩

/-- **Minimal form (general model under gluing, shared catalogue).** With finite violation sets,
the minimal admitting withdrawals of `(u, v)` are the minimal members of the unions `A ∪ B` of a
minimal left violation set at `(t, u)` and a minimal right one at `(t, v)`, over all `t`. -/
theorem minimal_form_shared (rL : W → XL) (rR : W → XR) (hσ : ∀ w, σL (rL w) = σR (rR w))
    (hg : GlueCond σL qL vL σR qR vR rL rR)
    (hfL : ∀ x, (vL x).Finite) (hfR : ∀ y, (vR y).Finite) (u : U) (v : V) :
    minSet {D | AdmW qL vL qR vR rL rR u v D} =
      minSet {D | ∃ t, ∃ A ∈ minSet (VS σL qL vL t u), ∃ B ∈ minSet (VS σR qR vR t v),
        A ∪ B = D} := by
  have h1 : {D | AdmW qL vL qR vR rL rR u v D} = {D | Composed σL qL vL σR qR vR u v D} := by
    ext D
    exact admW_iff_composed σL qL vL σR qR vR rL rR hσ hg u v D
  rw [h1, composed_eq_generated, generated_comb (· ∪ ·) (fun _ _ _ _ hA hB => union_subset_union hA hB)
    _ _ (by rintro t _ ⟨x, -, -, rfl⟩; exact hfL x) (by rintro t _ ⟨y, -, -, rfl⟩; exact hfR y),
    minSet_generated]

end Minimal

/-- **Minimal form, glued model, disjoint catalogues** (the form asked for). -/
theorem minimal_form {XL XR T U V CL CR : Type*}
    (σL : XL → T) (qL : XL → U) (vL : XL → Set CL)
    (σR : XR → T) (qR : XR → V) (vR : XR → Set CR)
    (hfL : ∀ x, (vL x).Finite) (hfR : ∀ y, (vR y).Finite) (u : U) (v : V) :
    minSet {D | AdmW qL (fun x => Sum.inl '' vL x) qR (fun y => Sum.inr '' vR y)
        (W := Matched σL σR) (fun p => p.1.1) (fun p => p.1.2) u v D} =
      minSet {D | ∃ t, ∃ A ∈ minSet (VS σL qL vL t u), ∃ B ∈ minSet (VS σR qR vR t v),
        Sum.inl '' A ∪ Sum.inr '' B = D} := by
  have h1 : {D | AdmW qL (fun x => Sum.inl '' vL x) qR (fun y => Sum.inr '' vR y)
        (W := Matched σL σR) (fun p => p.1.1) (fun p => p.1.2) u v D} =
      Generated {D | ∃ t, ∃ A ∈ VS σL qL vL t u, ∃ B ∈ VS σR qR vR t v,
        Sum.inl '' A ∪ Sum.inr '' B = D} := by
    ext D
    rw [mem_ofPred_eq, compose_adm]
    constructor
    · rintro ⟨t, ⟨x, hx1, hx2, hx3⟩, ⟨y, hy1, hy2, hy3⟩⟩
      exact ⟨_, ⟨t, _, ⟨x, hx1, hx2, rfl⟩, _, ⟨y, hy1, hy2, rfl⟩, rfl⟩,
        union_subset (image_subset_iff.2 hx3) (image_subset_iff.2 hy3)⟩
    · rintro ⟨_, ⟨t, _, ⟨x, hx1, hx2, rfl⟩, _, ⟨y, hy1, hy2, rfl⟩, rfl⟩, h⟩
      exact ⟨t, ⟨x, hx1, hx2, image_subset_iff.1 (subset_union_left.trans h)⟩,
        ⟨y, hy1, hy2, image_subset_iff.1 (subset_union_right.trans h)⟩⟩
  rw [h1, generated_comb (fun A B => Sum.inl '' A ∪ Sum.inr '' B)
    (fun _ _ _ _ hA hB => union_subset_union (image_mono hA) (image_mono hB))
    _ _ (by rintro t _ ⟨x, -, -, rfl⟩; exact hfL x) (by rintro t _ ⟨y, -, -, rfl⟩; exact hfR y),
    minSet_generated]

/-- **Boundary: the minimal form needs finite violation sets.** Shared catalogue `ℕ`, separator
values `Bool`. Left witness `n` has separator value `n = 0` and violates the tail `[n, ∞)`; right
witnesses `b : Bool` have separator value `b` and violate nothing; readings trivial. The reading is
admitted (by `univ`), yet there is no minimal admitting withdrawal, while the minimal-form right-hand
side contains `univ` (from the separator value `true`, whose only left violation set `[0, ∞)` is
minimal there). -/
theorem minimal_form_needs_finite :
    let σL : ℕ → Bool := fun n => decide (n = 0)
    let vL : ℕ → Set ℕ := fun n => Ici n
    let vR : Bool → Set ℕ := fun _ => ∅
    let qL : ℕ → Unit := fun _ => ()
    let qR : Bool → Unit := fun _ => ()
    AdmW qL vL qR vR (W := Matched σL id) (fun p => p.1.1) (fun p => p.1.2) () () univ ∧
    minSet {D | AdmW qL vL qR vR (W := Matched σL id) (fun p => p.1.1) (fun p => p.1.2) () () D}
      = ∅ ∧
    univ ∈ minSet {D | ∃ t, ∃ A ∈ minSet (VS σL qL vL t ()), ∃ B ∈ minSet (VS id qR vR t ()),
        A ∪ B = D} := by
  intro σL vL vR qL qR
  refine ⟨⟨⟨(0, true), rfl⟩, rfl, rfl, subset_univ _⟩, ?_, ?_⟩
  · ext D
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨⟨n, b⟩, hnb⟩, -, -, hD⟩, hmin⟩
    have hsub : Ici (n + 1) ∪ (∅ : Set ℕ) ⊆ D :=
      (union_subset_union_left _ (Ici_subset_Ici.2 (Nat.le_succ n))).trans hD
    have hadm : AdmW qL vL qR vR (W := Matched σL id) (fun p => p.1.1) (fun p => p.1.2) () ()
        (Ici (n + 1) ∪ ∅) :=
      ⟨⟨(n + 1, false), by simp [σL]⟩, rfl, rfl, subset_rfl⟩
    have h := hmin hadm hsub
    have hn : n ∈ D := hD (Or.inl (mem_Ici.2 (le_refl n)))
    have := h hn
    simp only [union_empty, mem_Ici] at this
    omega
  · have hA : ∀ t A, A ∈ minSet (VS σL qL vL t ()) → A = univ := by
      rintro t _ ⟨⟨n, hn, -, rfl⟩, hmin⟩
      rcases n with _ | n
      · exact eq_univ_of_forall (fun k => mem_Ici.2 (Nat.zero_le k))
      · exfalso
        have h := hmin ⟨n + 2, by simpa [σL] using hn, rfl, rfl⟩
          (Ici_subset_Ici.2 (Nat.le_succ _)) (mem_Ici.2 (le_refl (n + 1)))
        exact Nat.not_succ_le_self (n + 1) (mem_Ici.1 h)
    refine ⟨⟨true, univ, ⟨⟨0, rfl, rfl, eq_univ_of_forall (fun k => mem_Ici.2 (Nat.zero_le k))⟩, ?_⟩, ∅, ⟨⟨true, rfl, rfl, rfl⟩, ?_⟩,
      union_empty _⟩, ?_⟩
    · rintro A ⟨n, hn, -, rfl⟩ -
      have : n = 0 := by simpa [σL] using hn
      subst this
      intro k _
      exact mem_Ici.2 (Nat.zero_le k)
    · intro B _ _
      exact empty_subset B
    · rintro D ⟨t, A, hAm, B, -, rfl⟩ -
      rw [hA t A hAm]
      exact subset_union_left

/-! ## Item 4: supports (the dual) -/

section Support

variable {XL XR W T U V C : Type*}

/-- `S` supports `(t, u)` on a side: retaining `S` (withdrawing its complement) excludes it. -/
def SupportsS {X : Type*} (σ : X → T) (q : X → U) (v : X → Set C) (t : T) (u : U)
    (S : Set C) : Prop :=
  ¬ AdmS σ q v t u Sᶜ

/-- **Supports in the glued model, disjoint catalogues.** `S` supports `(u, v)` iff for every
separator value `t` one side blocks: the left part of `S` supports `(t, u)` on the left, or the
right part supports `(t, v)` on the right. -/
theorem supports_iff {CL CR : Type*}
    (σL : XL → T) (qL : XL → U) (vL : XL → Set CL)
    (σR : XR → T) (qR : XR → V) (vR : XR → Set CR) (u : U) (v : V) (S : Set (CL ⊕ CR)) :
    ¬ AdmW qL (fun x => Sum.inl '' vL x) qR (fun y => Sum.inr '' vR y)
        (W := Matched σL σR) (fun p => p.1.1) (fun p => p.1.2) u v Sᶜ ↔
      ∀ t, SupportsS σL qL vL t u (Sum.inl ⁻¹' S) ∨ SupportsS σR qR vR t v (Sum.inr ⁻¹' S) := by
  rw [compose_adm]
  simp only [SupportsS, preimage_compl, not_exists, not_and_or]

/-- Supports in the general model: a per-separator choice of blocking side is always a support of
the whole (soundness, no gluing); the converse holds under `GlueCond`. -/
theorem supports_of_blocking (σL : XL → T) (qL : XL → U) (vL : XL → Set C)
    (σR : XR → T) (qR : XR → V) (vR : XR → Set C) (rL : W → XL) (rR : W → XR)
    (hσ : ∀ w, σL (rL w) = σR (rR w)) (u : U) (v : V) (S : Set C)
    (h : ∀ t, SupportsS σL qL vL t u S ∨ SupportsS σR qR vR t v S) :
    ¬ AdmW qL vL qR vR rL rR u v Sᶜ := by
  intro hw
  obtain ⟨t, hl, hr⟩ := admW_sound σL qL vL σR qR vR rL rR hσ hw
  rcases h t with h' | h'
  · exact h' hl
  · exact h' hr

theorem supports_iff_general (σL : XL → T) (qL : XL → U) (vL : XL → Set C)
    (σR : XR → T) (qR : XR → V) (vR : XR → Set C) (rL : W → XL) (rR : W → XR)
    (hσ : ∀ w, σL (rL w) = σR (rR w)) (hg : GlueCond σL qL vL σR qR vR rL rR)
    (u : U) (v : V) (S : Set C) :
    ¬ AdmW qL vL qR vR rL rR u v Sᶜ ↔
      ∀ t, SupportsS σL qL vL t u S ∨ SupportsS σR qR vR t v S := by
  rw [admW_iff_composed σL qL vL σR qR vR rL rR hσ hg]
  simp only [Composed, SupportsS, not_exists, not_and_or]

end Support

/-! ## Item 3: admission matrices and the message property -/

section Matrix

variable {C : Type*}

/-- An admission matrix: for readings `u`, `v`, which withdrawals admit them. -/
abbrev Mat (U V C : Type*) := U → V → Set C → Prop

/-- Product over a shared catalogue: some middle value admitted by both under the same `D`. -/
def mul {U V W : Type*} (M : Mat U V C) (N : Mat V W C) : Mat U W C :=
  fun u w D => ∃ v, M u v D ∧ N v w D

/-- Product over disjoint catalogues: each factor sees its own part of `D`. -/
def mulDisj {U V W CL CR : Type*} (M : Mat U V CL) (N : Mat V W CR) : Mat U W (CL ⊕ CR) :=
  fun u w D => ∃ v, M u v (Sum.inl ⁻¹' D) ∧ N v w (Sum.inr ⁻¹' D)

theorem mul_assoc {U V W Y : Type*} (M : Mat U V C) (N : Mat V W C) (P : Mat W Y C) :
    mul (mul M N) P = mul M (mul N P) := by
  funext u y D
  apply propext
  constructor
  · rintro ⟨w, ⟨v, h1, h2⟩, h3⟩
    exact ⟨v, h1, w, h2, h3⟩
  · rintro ⟨v, h1, w, h2, h3⟩
    exact ⟨w, ⟨v, h1, h2⟩, h3⟩

theorem mulDisj_assoc {U V W Y C1 C2 C3 : Type*} (M : Mat U V C1) (N : Mat V W C2)
    (P : Mat W Y C3) (u : U) (y : Y) (D : Set ((C1 ⊕ C2) ⊕ C3)) :
    mulDisj (mulDisj M N) P u y D ↔
      mulDisj M (mulDisj N P) u y ((Equiv.sumAssoc C1 C2 C3).symm ⁻¹' D) := by
  constructor
  · rintro ⟨w, ⟨v, h1, h2⟩, h3⟩
    exact ⟨v, h1, w, h2, h3⟩
  · rintro ⟨v, h1, w, h2, h3⟩
    exact ⟨w, ⟨v, h1, h2⟩, h3⟩

/-- Monotone-up-set form: each entry is an up-set of withdrawals. -/
def IsUp {U V : Type*} (M : Mat U V C) : Prop := ∀ u v, ∀ D D' : Set C, D ⊆ D' → M u v D → M u v D'

theorem mul_isUp {U V W : Type*} {M : Mat U V C} {N : Mat V W C} (hM : IsUp M) (hN : IsUp N) :
    IsUp (mul M N) := by
  rintro u w D D' h ⟨v, h1, h2⟩
  exact ⟨v, hM u v D D' h h1, hN v w D D' h h2⟩

theorem mulDisj_isUp {U V W CL CR : Type*} {M : Mat U V CL} {N : Mat V W CR} (hM : IsUp M)
    (hN : IsUp N) : IsUp (mulDisj M N) := by
  rintro u w D D' h ⟨v, h1, h2⟩
  exact ⟨v, hM u v _ _ (preimage_mono h) h1, hN v w _ _ (preimage_mono h) h2⟩

/-- A side is a matrix in either orientation: `AdmS σ q v` from separator value to reading (the right
factor of a product), `AdmS q σ v` from reading to separator value (the left factor); the two are
transposes (`admS_swap`). Each entry is an up-set of withdrawals. -/
theorem admS_isUp {X T V : Type*} (σ : X → T) (q : X → V) (v : X → Set C) :
    IsUp (AdmS σ q v) := fun _ _ _ _ h => admS_mono σ q v _ _ h

/-- **compose_adm in matrix form** (glued model, shared catalogue). -/
theorem compose_mat {XL XR T U V : Type*} (σL : XL → T) (qL : XL → U) (vL : XL → Set C)
    (σR : XR → T) (qR : XR → V) (vR : XR → Set C) :
    (fun u v D => AdmW qL vL qR vR (W := Matched σL σR) (fun p => p.1.1) (fun p => p.1.2) u v D) =
      mul (AdmS qL σL vL) (AdmS σR qR vR) := by
  funext u v D
  refine propext ((compose_adm_shared σL qL vL σR qR vR u v D).trans ?_)
  simp only [Composed, mul, admS_swap σL qL]

/-- **compose_adm in matrix form, disjoint catalogues.** -/
theorem compose_matDisj {XL XR T U V CL CR : Type*}
    (σL : XL → T) (qL : XL → U) (vL : XL → Set CL)
    (σR : XR → T) (qR : XR → V) (vR : XR → Set CR) :
    (fun u v D => AdmW qL (fun x => Sum.inl '' vL x) qR (fun y => Sum.inr '' vR y)
        (W := Matched σL σR) (fun p => p.1.1) (fun p => p.1.2) u v D) =
      mulDisj (AdmS qL σL vL) (AdmS σR qR vR) := by
  funext u v D
  refine propext ((compose_adm σL qL vL σR qR vR u v D).trans ?_)
  simp only [mulDisj, admS_swap σL qL]

/-! ### Paths of cuts -/

/-- The `n`-fold product `M 0 ⊗ M 1 ⊗ … ⊗ M n` (a path with `n` cuts), folded from the left end. -/
def chainMat {V : Type*} (M : ℕ → Mat V V C) : ℕ → Mat V V C
  | 0 => M 0
  | n + 1 => mul (M 0) (chainMat (fun i => M (i + 1)) n)

/-- **Message property.** The product through cut `n` composed with the next segment is the product
through cut `n+1`: a composed result serves as the message at the next cut. -/
theorem chainMat_succ {V : Type*} (M : ℕ → Mat V V C) (n : ℕ) :
    chainMat M (n + 1) = mul (chainMat M n) (M (n + 1)) := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    show mul (M 0) (chainMat (fun i => M (i + 1)) (n + 1)) = _
    rw [ih (fun i => M (i + 1))]
    rw [← mul_assoc]
    rfl

theorem chainMat_isUp {V : Type*} (M : ℕ → Mat V V C) (hM : ∀ i, IsUp (M i)) (n : ℕ) :
    IsUp (chainMat M n) := by
  induction n generalizing M with
  | zero => exact hM 0
  | succ n ih => exact mul_isUp (hM 0) (ih _ (fun i => hM (i + 1)))

variable {X V : Type*}

/-- A sequence of segment witnesses matches across the first `n` cuts. -/
def Valid (inp out : ℕ → X → V) (n : ℕ) (xs : ℕ → X) : Prop :=
  ∀ i < n, out i (xs i) = inp (i + 1) (xs (i + 1))

/-- Whole witnesses of a path of `n + 1` segments (`n` cuts). -/
def PW (inp out : ℕ → X → V) (n : ℕ) := {xs : ℕ → X // Valid inp out n xs}

/-- Violations of a path witness: the union of its segments'. -/
def pviol (viol : ℕ → X → Set C) (n : ℕ) (xs : ℕ → X) : Set C :=
  {c | ∃ i ≤ n, c ∈ viol i (xs i)}

/-- The direct whole-path admission matrix: some valid path witness with the given end readings,
violating only withdrawn requirements. -/
def pathMat (inp out : ℕ → X → V) (viol : ℕ → X → Set C) (n : ℕ) : Mat V V C :=
  AdmS (fun xs : PW inp out n => inp 0 (xs.1 0)) (fun xs => out n (xs.1 n))
    (fun xs => pviol viol n xs.1)

/-- Segment matrices. -/
def segMat (inp out : ℕ → X → V) (viol : ℕ → X → Set C) (i : ℕ) : Mat V V C :=
  AdmS (inp i) (out i) (viol i)

theorem pviol_succ (viol : ℕ → X → Set C) (n : ℕ) (xs : ℕ → X) :
    pviol viol (n + 1) xs = viol 0 (xs 0) ∪ pviol (fun i => viol (i + 1)) n (fun i => xs (i + 1)) := by
  ext c
  constructor
  · rintro ⟨i, hi, hc⟩
    rcases i with _ | i
    · exact Or.inl hc
    · exact Or.inr ⟨i, by omega, hc⟩
  · rintro (hc | ⟨i, hi, hc⟩)
    · exact ⟨0, by omega, hc⟩
    · exact ⟨i + 1, by omega, hc⟩

/-- Prepend a segment witness. -/
def cons (x : X) (ys : ℕ → X) : ℕ → X
  | 0 => x
  | i + 1 => ys i

/-- **Paths: the whole-path matrix is the `n`-fold product of the segment matrices.** Each step is
the general-model `compose_adm` (`admW_iff_composed`) at the first cut, with left side the first
segment and right side the rest of the path. -/
theorem pathMat_eq_chainMat (n : ℕ) :
    ∀ (inp out : ℕ → X → V) (viol : ℕ → X → Set C),
      pathMat inp out viol n = chainMat (segMat inp out viol) n := by
  induction n with
  | zero =>
    intro inp out viol
    funext a b D
    apply propext
    constructor
    · rintro ⟨xs, h1, h2, h3⟩
      exact ⟨xs.1 0, h1, h2, fun c hc => h3 ⟨0, le_rfl, hc⟩⟩
    · rintro ⟨x, h1, h2, h3⟩
      refine ⟨⟨fun _ => x, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, h1, h2, ?_⟩
      rintro c ⟨i, hi, hc⟩
      obtain rfl : i = 0 := by omega
      exact h3 hc
  | succ n ih =>
    intro inp out viol
    -- the rest of the path, as the right side
    let inp' : ℕ → X → V := fun i => inp (i + 1)
    let out' : ℕ → X → V := fun i => out (i + 1)
    let viol' : ℕ → X → Set C := fun i => viol (i + 1)
    let rL : PW inp out (n + 1) → X := fun xs => xs.1 0
    let rR : PW inp out (n + 1) → PW inp' out' n :=
      fun xs => ⟨fun i => xs.1 (i + 1), fun i hi => xs.2 (i + 1) (by omega)⟩
    have hσ : ∀ w, out 0 (rL w) = inp' 0 ((rR w).1 0) := fun w => w.2 0 (by omega)
    have hg : GlueCond (out 0) (inp 0) (viol 0) (fun ys : PW inp' out' n => inp' 0 (ys.1 0))
        (fun ys => out' n (ys.1 n)) (fun ys => pviol viol' n ys.1) rL rR := by
      intro x ys hxy
      refine ⟨⟨cons x ys.1, ?_⟩, rfl, rfl, subset_rfl⟩
      intro i hi
      rcases i with _ | i
      · exact hxy
      · exact ys.2 i (by omega)
    have key : ∀ a b D, pathMat inp out viol (n + 1) a b D ↔
        AdmW (inp 0) (viol 0) (fun ys : PW inp' out' n => out' n (ys.1 n))
          (fun ys => pviol viol' n ys.1) rL rR a b D := by
      intro a b D
      unfold pathMat AdmS AdmW
      constructor
      · rintro ⟨xs, h1, h2, h3⟩
        exact ⟨xs, h1, h2, (pviol_succ viol n xs.1).symm.subset.trans h3⟩
      · rintro ⟨xs, h1, h2, h3⟩
        exact ⟨xs, h1, h2, (pviol_succ viol n xs.1).subset.trans h3⟩
    funext a b D
    apply propext
    rw [key, admW_iff_composed _ _ _ _ _ _ rL rR hσ hg]
    show _ ↔ mul (segMat inp out viol 0) (chainMat (fun i => segMat inp out viol (i + 1)) n) a b D
    have hseg : (fun i => segMat inp out viol (i + 1)) = segMat inp' out' viol' := rfl
    rw [hseg, ← ih inp' out' viol']
    unfold Composed mul segMat pathMat
    simp only [admS_swap (out 0) (inp 0)]

end Matrix

end Research.A008.Compose
