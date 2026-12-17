import Cascade.Answer.Field
import Cascade.Family
import Cascade.Sufficiency
import COMMISSIONS.«B3-A07».attribution.Presentations
import COMMISSIONS.«B3-A07».attribution.Kinds
import Mathlib.Logic.Equiv.Defs

/-!
# The same question across presentations: correspondences, transport and their failed converses

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

Two presentations of one proposed subject can have different cases and different internal coordinates.  When
is a question put to one "the same question" as a question put to the other?  The answer in this module is
that a transport theorem needs, and needs only, a supplied **correspondence** that is total on the source
family and **respects** the labelled answers.

1. **Transport characterization** (`transport_iff`).  For a relation `ρ` between cases, every restriction of
   the source family has the same labelled field as its `ρ`-image exactly when `ρ` is total on the source
   family and related admitted cases give the same answer.  The two hypotheses are therefore exactly what a
   claimed transport theorem assumes.
2. **Composition** (`respects_comp`, `total_comp`, `transport_comp`): correspondences compose, so question
   identity across a chain of presentations is the composite of supplied correspondences, not something
   recovered from the presentations alone.
3. **Equal partitions, opposite meanings** (`relabel_same_kernel`, `relabel_respects_id_iff`).  A permuted
   labelling has the same kernel partition, and the same field whenever the field is closed under the
   permutation, while the identity correspondence respects it only where the permutation fixes the realized
   answers.  Equality of partitions, answer sets or verdict classes never establishes that two questions mean
   the same thing.
4. **Whole questions across different internal organizations** (`common_coarsening_respects`,
   `common_coarsening_total`).  Two presentations with views to a common coarse presentation support the same
   whole questions under the fibre-product correspondence, provided coverage holds.  An internal question has
   a counterpart only if it factors through the view (`internal_counterpart_iff`); otherwise the finer
   presentation carries a distinction the coarser lacks (`FreeOf`).
5. **Reorganization with partial correspondence** (`trStatus`, `trStatus_comp`, `field_trStatus`).  When new
   cases correspond to old cases only partially, transported questions become *uninterpreted* outside the
   correspondence.  Transport composes as Kleisli composition, and *uninterpreted* is absorbing.
-/

set_option autoImplicit false

namespace CascadeResearch.A07

open Cascade.Answer Cascade.Family Cascade.Sufficiency

section Transport
variable {M N L A : Type}

/-- The `ρ`-image of a set of source cases inside the target family. -/
def post (ρ : M → N → Prop) (Δ : Set N) (S : Set M) : Set N := {y | y ∈ Δ ∧ ∃ x ∈ S, ρ x y}

/-- `ρ` is total from `Γ` into `Δ`. -/
def Total (ρ : M → N → Prop) (Γ : Set M) (Δ : Set N) : Prop := ∀ x ∈ Γ, ∃ y ∈ Δ, ρ x y

/-- `ρ` respects the labelled answers `p` and `q` on admitted cases. -/
def Respects (ρ : M → N → Prop) (Γ : Set M) (Δ : Set N) (p : M → A) (q : N → A) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Δ, ρ x y → p x = q y

/-- **Transport characterization.** -/
theorem transport_iff (ρ : M → N → Prop) (Γ : Set M) (Δ : Set N) (p : M → A) (q : N → A) :
    (∀ S ⊆ Γ, Field S p = Field (post ρ Δ S) q) ↔ Total ρ Γ Δ ∧ Respects ρ Γ Δ p q := by
  constructor
  · intro h
    have key : ∀ x ∈ Γ, ({p x} : Set A) = Field (post ρ Δ {x}) q := fun x hx => by
      rw [← h {x} (Set.singleton_subset_iff.2 hx)]; exact Set.image_singleton.symm
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · have hmem : p x ∈ Field (post ρ Δ {x}) q := by rw [← key x hx]; rfl
      obtain ⟨y, ⟨hyΔ, x', hx', hr⟩, -⟩ := hmem
      rw [Set.mem_singleton_iff] at hx'
      exact ⟨y, hyΔ, hx' ▸ hr⟩
    · have : q y ∈ Field (post ρ Δ {x}) q := ⟨y, ⟨hy, x, rfl, hxy⟩, rfl⟩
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

/-- Relational composition. -/
def rcomp (ρ : M → N → Prop) (σ : N → L → Prop) : M → L → Prop := fun x z => ∃ y, ρ x y ∧ σ y z

/-- Totality composes. -/
theorem total_comp {ρ : M → N → Prop} {σ : N → L → Prop} {Γ : Set M} {Δ : Set N} {Θ : Set L}
    (h₁ : Total ρ Γ Δ) (h₂ : Total σ Δ Θ) : Total (rcomp ρ σ) Γ Θ := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := h₁ x hx
  obtain ⟨z, hz, hyz⟩ := h₂ y hy
  exact ⟨z, hz, y, hxy, hyz⟩

/-- Respect composes **through the middle family**: the middle case must itself be admitted. -/
theorem respects_comp {ρ : M → N → Prop} {σ : N → L → Prop} {Γ : Set M} {Δ : Set N} {Θ : Set L}
    {p : M → A} {q : N → A} {r : L → A} (h₁ : Respects ρ Γ Δ p q) (h₂ : Respects σ Δ Θ q r) :
    Respects (fun x z => ∃ y ∈ Δ, ρ x y ∧ σ y z) Γ Θ p r := by
  rintro x hx z hz ⟨y, hy, hxy, hyz⟩
  exact (h₁ x hx y hy hxy).trans (h₂ y hy z hz hyz)

/-- **Transport composes.** -/
theorem transport_comp {ρ : M → N → Prop} {σ : N → L → Prop} {Γ : Set M} {Δ : Set N} {Θ : Set L}
    {p : M → A} {q : N → A} {r : L → A} (h₁ : Total ρ Γ Δ ∧ Respects ρ Γ Δ p q)
    (h₂ : Total σ Δ Θ ∧ Respects σ Δ Θ q r) :
    ∀ S ⊆ Γ, Field S p = Field (post (fun x z => ∃ y ∈ Δ, ρ x y ∧ σ y z) Θ S) r := by
  refine (transport_iff _ Γ Θ p r).2 ⟨fun x hx => ?_, respects_comp h₁.2 h₂.2⟩
  obtain ⟨y, hy, hxy⟩ := h₁.1 x hx
  obtain ⟨z, hz, hyz⟩ := h₂.1 y hy
  exact ⟨z, hz, y, hy, hxy, hyz⟩

end Transport

/-! ## Equal partitions, opposite meanings -/

section Relabel
variable {M A : Type}

/-- The kernel partition of a question. -/
def Kernel (q : M → A) : M → M → Prop := fun m m' => q m = q m'

/-- A relabelled question has the same kernel. -/
theorem relabel_same_kernel (q : M → A) (π : A ≃ A) : Kernel (π ∘ q) = Kernel q := by
  funext m m'
  simp only [Kernel, Function.comp_apply, π.apply_eq_iff_eq]

/-- Its field is the relabelled field; so it is the same field exactly when the field is closed under `π`. -/
theorem relabel_field (Γ : Set M) (q : M → A) (π : A ≃ A) : Field Γ (π ∘ q) = π '' Field Γ q :=
  (Set.image_comp π q Γ)

/-- **The identity correspondence respects a relabelling only where the permutation fixes the realized
answers.** -/
theorem relabel_respects_id_iff (Γ : Set M) (q : M → A) (π : A ≃ A) :
    Respects (fun x y => x = y) Γ Γ q (π ∘ q) ↔ ∀ a ∈ Field Γ q, π a = a := by
  constructor
  · rintro h _ ⟨m, hm, rfl⟩
    exact (h m hm m hm rfl).symm
  · rintro h x hx y _ rfl
    exact (h (q x) ⟨x, hx, rfl⟩).symm

/-- **Same partition and same field, opposite answers everywhere.**  Negation on a two-valued question whose
field is all of `Bool`. -/
theorem crossed_same_field_opposite (Γ : Set M) (q : M → Bool) (hall : Field Γ q = Set.univ) :
    Kernel (fun m => !q m) = Kernel q ∧ Field Γ (fun m => !q m) = Field Γ q ∧ ∀ m, (!q m) ≠ q m := by
  refine ⟨?_, ?_, fun m => by cases q m <;> decide⟩
  · funext m m'; simp only [Kernel, Bool.not_inj_iff]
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

/-- **Every whole question is respected** by the fibre-product correspondence. -/
theorem common_coarsening_respects (v : M → W) (v' : M' → W) (Γ : Set M) (Γ' : Set M') (qw : W → A) :
    Respects (fibre v v') Γ Γ' (qw ∘ v) (qw ∘ v') := fun _ _ _ _ h => congrArg qw h

/-- **It is total under coverage**: every whole value realized by `Γ` is realized by `Γ'`. -/
theorem common_coarsening_total (v : M → W) (v' : M' → W) (Γ : Set M) (Γ' : Set M') (hcov : v '' Γ ⊆ v' '' Γ') :
    Total (fibre v v') Γ Γ' := by
  intro x hx
  obtain ⟨x', hx', e⟩ := hcov ⟨x, hx, rfl⟩
  exact ⟨x', hx', e.symm⟩

/-- **Whole answers agree on every restriction** of two differently organized presentations with a common
coarsening, under coverage. -/
theorem whole_question_transport (v : M → W) (v' : M' → W) (Γ : Set M) (Γ' : Set M')
    (hcov : v '' Γ ⊆ v' '' Γ') (qw : W → A) :
    ∀ S ⊆ Γ, Field S (qw ∘ v) = Field (post (fibre v v') Γ' S) (qw ∘ v') :=
  (transport_iff _ Γ Γ' _ _).2 ⟨common_coarsening_total v v' Γ Γ' hcov, common_coarsening_respects v v' Γ Γ' qw⟩

/-- **An internal question has a counterpart at the coarse level exactly when it factors through the view.** -/
theorem internal_counterpart_iff [Nonempty A] (v : M → W) (Γ : Set M) (q : M → A) :
    (∃ qw : W → A, ∀ m ∈ Γ, q m = qw (v m)) ↔ ¬ FreeOf Γ q v := by
  rw [freeOf_iff_not_derivable, not_not]; rfl

end Coarsening

/-! ## Reorganization with partial correspondence -/

section Partial
variable {M N L A : Type}

/-- Transport a status-valued question along a partial correspondence from new to old cases. -/
def trStatus (τ : N → Option M) (g : M → Status A) (y : N) : Status A :=
  match τ y with
  | none => .uninterpreted
  | some x => g x

/-- Kleisli composition of partial correspondences. -/
def kcomp (τ₂ : L → Option N) (τ₁ : N → Option M) : L → Option M := fun z => (τ₂ z).bind τ₁

/-- **Transport composes**, with *uninterpreted* absorbing. -/
theorem trStatus_comp (τ₂ : L → Option N) (τ₁ : N → Option M) (g : M → Status A) :
    trStatus τ₂ (trStatus τ₁ g) = trStatus (kcomp τ₂ τ₁) g := by
  funext z
  unfold trStatus kcomp
  cases τ₂ z with
  | none => rfl
  | some y => simp only [Option.bind_some]

/-- **The field after reorganization**: transported answers of matched cases, together with *uninterpreted*
exactly when some admitted new case has no counterpart. -/
theorem field_trStatus (τ : N → Option M) (g : M → Status A) (Δ : Set N) :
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

end CascadeResearch.A07
