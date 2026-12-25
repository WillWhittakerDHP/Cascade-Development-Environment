import Cascade.Answer.Field
import Cascade.Family
import Cascade.Sufficiency
import CascadeMemory.Reference.Presentations.DependentCarrier
import CascadeMemory.Reference.Kinds.DegreesOfFreedom
import Mathlib.Logic.Equiv.Defs
import Cascade.Relational
import Organization.Lift
import CascadeMemory.Organization.Lift.Passage

/-!
# Transport of questions along correspondences between presentations

1. **Transport characterization** (`transport_iff`).  For a relation `ρ` between cases, every restriction of the source
family has the same labelled field as its `ρ`-image in the target family (`Organization.Lift.Passage.Arr`) exactly when
`ρ` is total on the source family and related admitted cases give the same answer.
2. **Composition** (`respects_comp`, `transport_comp`, with `Organization.Lift.cov_compVia` for totality).
Correspondences compose through the admitted middle cases.
3. **Relabelling** (`relabel_same_kernel`, `relabel_field`, `relabel_respects_id_iff`).  A permuted labelling has the
same kernel partition, and the same field whenever the permutation maps the field onto itself, while the identity
correspondence respects it only where the permutation fixes every realized answer.  Negation of a two-valued question
with both answers realized has the same partition and field and the opposite answer everywhere
(`crossed_same_field_opposite`).
4. **Common coarse presentation** (`common_coarsening_respects`, `common_coarsening_total`,
`whole_question_transport`). Two presentations with views to a common coarse presentation support the same whole
questions under the fibre-product correspondence, provided every whole value realized by the first is realized by the
second.  An internal question has a counterpart if and only if it factors through the view on the admitted cases
(`internal_counterpart_iff`, `FreeOf`).
5. **Partial correspondence** (`trStatus`, `trStatus_comp`, `field_trStatus`).  Transported questions are read as
*uninterpreted* outside the correspondence.  Transport composes as Kleisli composition.  The field after transport is
the old field on the matched old cases, to which *uninterpreted* is added exactly when some admitted new case has no
counterpart.
6. **Families of correspondences** (`transport_family_iff`, `field_post_family`).  Every member of a family transports
the answers exactly when each member covers the source and the union of the family respects the answers.  The field
along the union is the union of the fields along the members.
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Transfer.PresentationTransport

open Cascade.Answer Cascade.Family Cascade.Sufficiency
open Cascade.Organization.Lift.Passage (Arr)

section Transport
variable {M N L A : Type}

/-- `ρ` respects the labelled answers `p` and `q` on admitted cases. -/
def Respects (ρ : M → N → Prop) (Γ : Set M) (Δ : Set N) (p : M → A) (q : N → A) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Δ, ρ x y → p x = q y

theorem transport_iff (ρ : M → N → Prop) (Γ : Set M) (Δ : Set N) (p : M → A) (q : N → A) :
    (∀ S ⊆ Γ, Field S p = Field (Arr ρ S Δ) q) ↔ Organization.Lift.Cov ρ Γ Δ ∧ Respects ρ Γ Δ p q := by
  constructor
  · intro h
    have key : ∀ x ∈ Γ, ({p x} : Set A) = Field (Arr ρ {x} Δ) q := fun x hx => by
      rw [← h {x} (Set.singleton_subset_iff.2 hx)]; exact Set.image_singleton.symm
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · have hmem : p x ∈ Field (Arr ρ {x} Δ) q := by rw [← key x hx]; rfl
      obtain ⟨y, ⟨hyΔ, x', hx', hr⟩, -⟩ := hmem
      rw [Set.mem_singleton_iff] at hx'
      exact ⟨y, hyΔ, hx' ▸ hr⟩
    · have : q y ∈ Field (Arr ρ {x} Δ) q := ⟨y, ⟨hy, x, rfl, hxy⟩, rfl⟩
      rw [← key x hx] at this
      exact this.symm
  · rintro ⟨ht, hr⟩ S hS
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := ht x (hS hx)
      exact ⟨y, ⟨hy, x, hx, hxy⟩, (hr x (hS hx) y hy hxy).symm⟩
    · rintro ⟨y, ⟨hy, x, hx, hxy⟩, rfl⟩
      exact ⟨x, hx, hr x (hS hx) y hy hxy⟩

theorem respects_family_iff {ι : Type} (ρ : ι → M → N → Prop) (Γ : Set M) (Δ : Set N) (p : M → A) (q : N → A) :
    (∀ i, Respects (ρ i) Γ Δ p q) ↔ Respects (fun x y => ∃ i, ρ i x y) Γ Δ p q :=
  ⟨fun h x hx y hy ⟨i, r⟩ => h i x hx y hy r, fun h i x hx y hy r => h x hx y hy ⟨i, r⟩⟩

theorem transport_family_iff {ι : Type} (ρ : ι → M → N → Prop) (Γ : Set M) (Δ : Set N) (p : M → A) (q : N → A) :
    (∀ i, ∀ S ⊆ Γ, Field S p = Field (Arr (ρ i) S Δ) q) ↔
      (∀ i, Organization.Lift.Cov (ρ i) Γ Δ) ∧ Respects (fun x y => ∃ i, ρ i x y) Γ Δ p q := by
  rw [← respects_family_iff, ← forall_and]
  exact forall_congr' fun i => transport_iff (ρ i) Γ Δ p q

theorem field_post_family {ι : Type} (ρ : ι → M → N → Prop) (Δ : Set N) (S : Set M) (q : N → A) :
    Field (Arr (fun x y => ∃ i, ρ i x y) S Δ) q = ⋃ i, Field (Arr (ρ i) S Δ) q := by
  ext a
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨y, ⟨hy, x, hx, i, r⟩, e⟩ => ⟨i, y, ⟨hy, x, hx, r⟩, e⟩,
    fun ⟨i, y, ⟨hy, x, hx, r⟩, e⟩ => ⟨y, ⟨hy, x, hx, i, r⟩, e⟩⟩

theorem respects_comp {ρ : M → N → Prop} {σ : N → L → Prop} {Γ : Set M} {Δ : Set N} {Θ : Set L}
    {p : M → A} {q : N → A} {r : L → A} (h₁ : Respects ρ Γ Δ p q) (h₂ : Respects σ Δ Θ q r) :
    Respects (fun x z => ∃ y ∈ Δ, ρ x y ∧ σ y z) Γ Θ p r := by
  rintro x hx z hz ⟨y, hy, hxy, hyz⟩
  exact (h₁ x hx y hy hxy).trans (h₂ y hy z hz hyz)

theorem transport_comp {ρ : M → N → Prop} {σ : N → L → Prop} {Γ : Set M} {Δ : Set N} {Θ : Set L}
    {p : M → A} {q : N → A} {r : L → A} (h₁ : Organization.Lift.Cov ρ Γ Δ ∧ Respects ρ Γ Δ p q)
    (h₂ : Organization.Lift.Cov σ Δ Θ ∧ Respects σ Δ Θ q r) :
    ∀ S ⊆ Γ, Field S p = Field (Arr (fun x z => ∃ y ∈ Δ, ρ x y ∧ σ y z) S Θ) r := by
  refine (transport_iff _ Γ Θ p r).2 ⟨fun x hx => ?_, respects_comp h₁.2 h₂.2⟩
  obtain ⟨y, hy, hxy⟩ := h₁.1 x hx
  obtain ⟨z, hz, hyz⟩ := h₂.1 y hy
  exact ⟨z, hz, y, hy, hxy, hyz⟩

end Transport

/-! ## Equal partitions, opposite meanings -/

section Relabel
variable {M A : Type}

theorem relabel_same_kernel (q : M → A) (π : A ≃ A) :
    Cascade.Relational.ker (π ∘ q) = Cascade.Relational.ker q := by
  funext m m'
  simp only [Cascade.Relational.ker, Function.comp_apply, π.apply_eq_iff_eq]

theorem relabel_field (Γ : Set M) (q : M → A) (π : A ≃ A) : Field Γ (π ∘ q) = π '' Field Γ q :=
  (Set.image_comp π q Γ)

theorem relabel_respects_id_iff (Γ : Set M) (q : M → A) (π : A ≃ A) :
    Respects (fun x y => x = y) Γ Γ q (π ∘ q) ↔ ∀ a ∈ Field Γ q, π a = a := by
  constructor
  · rintro h _ ⟨m, hm, rfl⟩
    exact (h m hm m hm rfl).symm
  · rintro h x hx y _ rfl
    exact (h (q x) ⟨x, hx, rfl⟩).symm

theorem crossed_same_field_opposite (Γ : Set M) (q : M → Bool) (hall : Field Γ q = Set.univ) :
    Cascade.Relational.ker (fun m => !q m) = Cascade.Relational.ker q ∧
      Field Γ (fun m => !q m) = Field Γ q ∧ ∀ m, (!q m) ≠ q m := by
  refine ⟨?_, ?_, fun m => by cases q m <;> decide⟩
  · funext m m'; simp only [Cascade.Relational.ker, Bool.not_inj_iff]
  · rw [show (fun m => !q m) = (fun b => !b) ∘ q from rfl, Field.comp Γ q (fun b => !b)]
    show (fun b => !b) '' Field Γ q = Field Γ q
    rw [hall]
    ext b; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨!b, by simp⟩

end Relabel

/-! ## Whole questions across different internal organizations -/

section Coarsening
variable {M M' W A : Type}

/-- The fibre-product correspondence of two views onto a common coarse presentation. -/
def fibre (v : M → W) (v' : M' → W) : M → M' → Prop := fun x x' => v x = v' x'

theorem common_coarsening_respects (v : M → W) (v' : M' → W) (Γ : Set M) (Γ' : Set M') (qw : W → A) :
    Respects (fibre v v') Γ Γ' (qw ∘ v) (qw ∘ v') := fun _ _ _ _ h => congrArg qw h

theorem common_coarsening_total (v : M → W) (v' : M' → W) (Γ : Set M) (Γ' : Set M') (hcov : v '' Γ ⊆ v' '' Γ') :
    Organization.Lift.Cov (fibre v v') Γ Γ' := by
  intro x hx
  obtain ⟨x', hx', e⟩ := hcov ⟨x, hx, rfl⟩
  exact ⟨x', hx', e.symm⟩

theorem whole_question_transport (v : M → W) (v' : M' → W) (Γ : Set M) (Γ' : Set M')
    (hcov : v '' Γ ⊆ v' '' Γ') (qw : W → A) :
    ∀ S ⊆ Γ, Field S (qw ∘ v) = Field (Arr (fibre v v') S Γ') (qw ∘ v') :=
  (transport_iff _ Γ Γ' _ _).2 ⟨common_coarsening_total v v' Γ Γ' hcov, common_coarsening_respects v v' Γ Γ' qw⟩

theorem internal_counterpart_iff [Nonempty A] (v : M → W) (Γ : Set M) (q : M → A) :
    (∃ qw : W → A, ∀ m ∈ Γ, q m = qw (v m)) ↔ ¬ Reference.Kinds.DegreesOfFreedom.FreeOf Γ q v := by
  rw [Reference.Kinds.DegreesOfFreedom.freeOf_iff_not_resolves, not_not]
  exact Cascade.Observation.resolves_iff_factor.symm

end Coarsening

/-! ## Reorganization with partial correspondence -/

section Partial
variable {M N L A : Type}

/-- Transport a status-valued question along a partial correspondence from new to old cases; an unmatched new case is
read as *uninterpreted*. -/
def trStatus (τ : N → Option M) (g : M → Reference.Presentations.DependentCarrier.Status A) (y : N) :
    Reference.Presentations.DependentCarrier.Status A :=
  match τ y with
  | none => .uninterpreted
  | some x => g x

/-- Kleisli composition of partial correspondences. -/
def kcomp (τ₂ : L → Option N) (τ₁ : N → Option M) : L → Option M := fun z => (τ₂ z).bind τ₁

theorem trStatus_comp (τ₂ : L → Option N) (τ₁ : N → Option M)
    (g : M → Reference.Presentations.DependentCarrier.Status A) :
    trStatus τ₂ (trStatus τ₁ g) = trStatus (kcomp τ₂ τ₁) g := by
  funext z
  unfold trStatus kcomp
  cases τ₂ z with
  | none => rfl
  | some y => simp only [Option.bind_some]

theorem field_trStatus (τ : N → Option M) (g : M → Reference.Presentations.DependentCarrier.Status A) (Δ : Set N) :
    Field Δ (trStatus τ g) =
      Field {x | ∃ y ∈ Δ, τ y = some x} g ∪ {s | s = .uninterpreted ∧ ∃ y ∈ Δ, τ y = none} := by
  ext s
  constructor
  · rintro ⟨y, hy, rfl⟩
    unfold trStatus
    cases h : τ y with
    | none => exact Or.inr ⟨rfl, y, hy, h⟩
    | some x => exact Or.inl ⟨x, ⟨y, hy, h⟩, rfl⟩
  · rintro (⟨x, ⟨y, hy, h⟩, rfl⟩ | ⟨rfl, y, hy, h⟩)
    · exact ⟨y, hy, by simp [trStatus, h]⟩
    · exact ⟨y, hy, by simp [trStatus, h]⟩

end Partial

end Cascade.Correspondence.Transfer.PresentationTransport
