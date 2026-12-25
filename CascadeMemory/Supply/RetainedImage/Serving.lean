import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Family.Hull
import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations

open Cascade.Inquiry.RestrictionFutures (Γ₁ restrictWord restrictWord_eq)

/-!
# What an image description retains

Situations `M`, a domain `D : Set M`, a demand `ρ : M → V` (so `ρ '' Γ` is the answer field of `Γ`),
an evidence repertoire `𝓔 : Set (M → Prop)`, and an image description `α : M → W`, which retains
`α '' Γ` of a family `Γ ⊆ D`.

* `resolves_iff_image_factor`: the answer field is a function of the retained image on every `Γ ⊆ D` iff `α` resolves
  `ρ` on `D` (`Cascade.Observation.Resolves`), i.e. iff `ker α ⊆ ker ρ` on `D`; this is
  `Cascade.Sufficiency.PointDetermination.ext_factor_iff` for the contributions `{ρ m}`.  An exact image update
  along `e` exists iff `Cascade.Sufficiency.Recognizes D α e` (`Cascade.Sufficiency.image_update_iff`).
* `serves_iff`, `serves_word`, `serves_iff_ker_joint`, `joint_serves`: serving images are those whose kernel on `D` lies
  inside the kernel of the joint map `m ↦ (ρ m, (e m)_{e ∈ 𝓔})`, so the joint map is the coarsest of them in the kernel
  order; updates compose along finite words of restrictions to the sets `{m | e m}`.
* `fieldUpdates_iff`: the updated answer field is a function of the retained image iff `e` is fibre-uniform for `α` on
  `D` **and** `ρ` is constant on the `e`-part of each `α`-fibre.  Hence `fieldUpdates_recognizes`: recovering the
  updated field for all `Γ ⊆ D`, empty survivor sets included, forces an exact image update.  Without the families that
  have no survivors it need not (`fieldUpdatesNE_not_exact`).
* An example on `Bool × Bool`: the first coordinate cannot be updated by evidence about the second (`i4_no_update`),
  and the pair serves (`i4_joint_serves`).
* `hull_lossy`: two families of sets have the same hull, and only one of them has a member containing both values.
-/

namespace Cascade.Supply.RetainedImage.Serving
open Cascade.Family Cascade.Sufficiency
open Cascade.Observation (Resolves)
open Cascade.Sufficiency.PointDetermination (ext_factor_iff field_eq_ext resolves_singleton_iff)

variable {M V W : Type}

/-! ## Answering -/

theorem resolves_iff_image_factor (D : Set M) (α : M → W) (ρ : M → V) :
    Resolves D α ρ ↔ ∃ f : Set W → Set V, ∀ Γ ⊆ D, f (α '' Γ) = ρ '' Γ := by
  rw [← resolves_singleton_iff, ← ext_factor_iff]
  simp only [← field_eq_ext, Cascade.Answer.Field]

/-! ## Serving images -/

/-- `α` serves `(ρ, 𝓔)` on `D`: it answers `ρ` and updates exactly along every `e ∈ 𝓔`. -/
def Serves (D : Set M) (α : M → W) (ρ : M → V) (𝓔 : Set (M → Prop)) : Prop :=
  Resolves D α ρ ∧ ∀ e ∈ 𝓔, Recognizes D α e

theorem serves_iff {D : Set M} {α : M → W} {ρ : M → V} {𝓔 : Set (M → Prop)} :
    Serves D α ρ 𝓔 ↔
      ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → ρ m = ρ m' ∧ ∀ e ∈ 𝓔, (e m ↔ e m') := by
  unfold Serves
  simp only [Resolves, Recognizes]
  constructor
  · rintro ⟨h1, h2⟩ m hm m' hm' hα
    exact ⟨h1 m hm m' hm' hα, fun e he => h2 e he m hm m' hm' hα⟩
  · intro h
    exact ⟨fun m hm m' hm' hα => (h m hm m' hm' hα).1,
      fun e he m hm m' hm' hα => (h m hm m' hm' hα).2 e he⟩

theorem serves_word {D : Set M} {α : M → W} {ρ : M → V} {𝓔 : Set (M → Prop)}
    (h : Serves D α ρ 𝓔) (w : List (M → Prop)) (hw : ∀ e ∈ w, e ∈ 𝓔) :
    (∃ Φ : Set W → Set W, ∀ Γ ⊆ D, Φ (α '' Γ) = α '' restrictWord (w.map setOf) Γ) ∧
      (∃ Ψ : Set W → Set V, ∀ Γ ⊆ D, Ψ (α '' Γ) = ρ '' restrictWord (w.map setOf) Γ) := by
  have hΦ : ∃ Φ : Set W → Set W, ∀ Γ ⊆ D, Φ (α '' Γ) = α '' restrictWord (w.map setOf) Γ := by
    induction w with
    | nil => exact ⟨id, fun _ _ => rfl⟩
    | cons e w ih =>
      obtain ⟨Φe, hΦe⟩ := (image_update_iff D α e).2 (h.2 e (hw e (List.mem_cons_self ..)))
      obtain ⟨Φw, hΦw⟩ := ih (fun e' he' => hw e' (List.mem_cons_of_mem _ he'))
      refine ⟨Φw ∘ Φe, fun Γ hΓ => ?_⟩
      simp only [Function.comp, hΦe Γ hΓ]
      exact hΦw (restrict Γ e) (fun m hm => hΓ hm.1)
  obtain ⟨Φ, hΦ⟩ := hΦ
  obtain ⟨f, hf⟩ := (resolves_iff_image_factor D α ρ).1 h.1
  refine ⟨⟨Φ, hΦ⟩, f ∘ Φ, fun Γ hΓ => ?_⟩
  simp only [Function.comp, hΦ Γ hΓ]
  exact hf _ (((restrictWord_eq _ Γ).trans_subset Set.inter_subset_left).trans hΓ)

/-- The joint map: the demand together with every evidence verdict. -/
def joint (ρ : M → V) (𝓔 : Set (M → Prop)) (m : M) : V × (𝓔 → Prop) := (ρ m, fun e => e.1 m)

theorem serves_iff_ker_joint {D : Set M} {α : M → W} {ρ : M → V} {𝓔 : Set (M → Prop)} :
    Serves D α ρ 𝓔 ↔ ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → joint ρ 𝓔 m = joint ρ 𝓔 m' := by
  rw [serves_iff]
  have key : ∀ m m' : M, joint ρ 𝓔 m = joint ρ 𝓔 m' ↔ (ρ m = ρ m' ∧ ∀ e ∈ 𝓔, (e m ↔ e m')) := by
    intro m m'
    simp only [joint, Prod.mk.injEq, funext_iff, eq_iff_iff, Subtype.forall]
  simp only [key]

theorem joint_serves (D : Set M) (ρ : M → V) (𝓔 : Set (M → Prop)) :
    Serves D (joint ρ 𝓔) ρ 𝓔 :=
  serves_iff_ker_joint.2 fun _ _ _ _ h => h

/-! ## Updating the answer field from the image -/

/-- The updated answer field `ρ '' restrict Γ e` is a function of the retained image `α '' Γ`, for
the families `Γ` of the class `𝒢`: every subfamily of `D` (`𝒫 D`), or the subfamilies of `D` whose survivors are
nonempty, `{Γ | Γ ⊆ D ∧ (restrict Γ e).Nonempty}`, where the empty field is not asked for. -/
def FieldUpdates (𝒢 : Set (Set M)) (α : M → W) (ρ : M → V) (e : M → Prop) : Prop :=
  ∃ Φ : Set W → Set V, ∀ Γ ∈ 𝒢, Φ (α '' Γ) = ρ '' restrict Γ e

theorem fieldUpdates_iff (D : Set M) (α : M → W) (ρ : M → V) (e : M → Prop) :
    FieldUpdates (𝒫 D) α ρ e ↔
      ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → (e m ↔ e m') ∧ (e m → ρ m = ρ m') := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    have key : ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → e m → e m' ∧ ρ m = ρ m' := by
      intro m hm m' hm' hα he
      have h1 := hΦ {m} (Set.singleton_subset_iff.2 hm)
      have h2 := hΦ {m'} (Set.singleton_subset_iff.2 hm')
      rw [Set.image_singleton] at h1 h2
      rw [hα, h2] at h1
      have hmem : ρ m ∈ ρ '' restrict {m} e := ⟨m, ⟨rfl, he⟩, rfl⟩
      rw [← h1] at hmem
      obtain ⟨x, ⟨hx, hex⟩, hρ⟩ := hmem
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨hex, hρ.symm⟩
    intro m hm m' hm' hα
    exact ⟨⟨fun he => (key m hm m' hm' hα he).1, fun he => (key m' hm' m hm hα.symm he).1⟩,
      fun he => (key m hm m' hm' hα he).2⟩
  · intro h
    refine ⟨fun S => {v | ∃ m ∈ D, α m ∈ S ∧ e m ∧ ρ m = v}, fun Γ hΓ => ?_⟩
    ext v; constructor
    · rintro ⟨m, hm, ⟨m0, hm0, hα⟩, he, rfl⟩
      have hh := h m0 (hΓ hm0) m hm hα
      exact ⟨m0, ⟨hm0, hh.1.2 he⟩, hh.2 (hh.1.2 he)⟩
    · rintro ⟨m, ⟨hm, he⟩, rfl⟩
      exact ⟨m, hΓ hm, ⟨m, hm, rfl⟩, he, rfl⟩

theorem fieldUpdates_recognizes {D : Set M} {α : M → W} {ρ : M → V} {e : M → Prop}
    (h : FieldUpdates (𝒫 D) α ρ e) : Recognizes D α e :=
  fun m hm m' hm' hα => ((fieldUpdates_iff D α ρ e).1 h m hm m' hm' hα).1

theorem fieldUpdates_iff_recognizes_of_resolves {D : Set M} {α : M → W} {ρ : M → V}
    {e : M → Prop} (ha : Resolves D α ρ) : FieldUpdates (𝒫 D) α ρ e ↔ Recognizes D α e := by
  refine ⟨fieldUpdates_recognizes, fun hr => ?_⟩
  exact (fieldUpdates_iff D α ρ e).2 fun m hm m' hm' hα =>
    ⟨hr m hm m' hm' hα, fun _ => ha m hm m' hm' hα⟩

theorem fieldUpdatesNE_not_exact :
    let α : Fin 3 → Bool := fun m => decide (m = 2)
    let ρ : Fin 3 → Unit := fun _ => ()
    let e : Fin 3 → Prop := fun m => m ≠ 1
    (∀ m m', α m = α m' → ρ m = ρ m') ∧ (∃ m m', ρ m = ρ m' ∧ α m ≠ α m') ∧
      FieldUpdates {Γ | Γ ⊆ Set.univ ∧ (restrict Γ e).Nonempty} α ρ e ∧
      ¬ Recognizes Set.univ α e ∧ ¬ FieldUpdates (𝒫 Set.univ) α ρ e := by
  intro α ρ e
  have hnx : ¬ Recognizes Set.univ α e := by
    intro hx
    have := hx 0 trivial 1 trivial (by decide)
    simp [e] at this
  refine ⟨fun _ _ _ => rfl, ⟨0, 2, rfl, by decide⟩, ⟨fun _ => {()}, fun Γ ⟨_, hne⟩ => ?_⟩, hnx,
    fun h => hnx (fieldUpdates_recognizes h)⟩
  exact (hne.image_const ()).symm

/-! ## An example on pairs of bits -/

/-- Evidence `e_c`: the second coordinate is `c`. -/
def eC (c : Bool) : Bool × Bool → Prop := fun m => m.2 = c

theorem i4_same_image : Prod.fst '' Γ₁ = Prod.fst '' (Set.univ : Set (Bool × Bool)) := by
  ext b; cases b <;> simp [Γ₁]

theorem i4_fields (c : Bool) :
    Prod.fst '' restrict Γ₁ (eC c) = {c} ∧
      Prod.fst '' restrict (Set.univ : Set (Bool × Bool)) (eC c) = Set.univ := by
  constructor
  · ext b; cases b <;> cases c <;> simp [Γ₁, restrict, eC]
  · ext b; cases b <;> cases c <;> simp [restrict, eC]

theorem i4_not_recognizes (c : Bool) : ¬ Recognizes Set.univ Prod.fst (eC c) := by
  intro h
  have := h (c, c) trivial (c, !c) trivial rfl
  cases c <;> simp [eC] at this

theorem i4_no_update (c : Bool) :
    ¬ ∃ Φ : Set Bool → Set Bool,
      ∀ Γ ⊆ (Set.univ : Set (Bool × Bool)), Φ (Prod.fst '' Γ) = Prod.fst '' restrict Γ (eC c) :=
  fun h => i4_not_recognizes c ((image_update_iff Set.univ Prod.fst (eC c)).1 h)

theorem i4_joint_serves :
    Serves Set.univ (fun m : Bool × Bool => (m.1, m.2)) Prod.fst (Set.range eC) := by
  refine serves_iff.2 fun m _ m' _ h => ?_
  have : m = m' := by simpa using h
  subst this
  exact ⟨rfl, fun _ _ => Iff.rfl⟩

/-! ## The hull is lossy -/

theorem hull_lossy :
    let F₁ : Set (Set Bool) := {{false}, {true}, {false, true}}
    let F₂ : Set (Set Bool) := {{false}, {true}}
    hull F₁ = hull F₂ ∧ (∃ X ∈ F₁, false ∈ X ∧ true ∈ X) ∧ ¬ ∃ X ∈ F₂, false ∈ X ∧ true ∈ X := by
  intro F₁ F₂
  refine ⟨?_, ⟨{false, true}, by simp [F₁], by simp, by simp⟩, ?_⟩
  · simp only [hull, Prod.mk.injEq]
    constructor
    · congr 1; ext b; cases b <;> simp [F₁, F₂]
    · ext b; cases b <;> simp [F₁, F₂]
  · rintro ⟨X, hX, h0, h1⟩
    simp only [F₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl <;> simp at h0 h1

end Cascade.Supply.RetainedImage.Serving
