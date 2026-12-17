import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Family.Hull
import Research.B005.RestrictionFutures

open B005.RestrictionFutures (Γ₁)


/-!
# B005 — what an image description retains

Situations `M`, a domain `D : Set M`, a demand `ρ : M → V` (so `ρ '' Γ` is the answer field of `Γ`),
an evidence repertoire `𝓔 : Set (M → Prop)`, and an image description `α : M → W`, which retains
`α '' Γ` of a family `Γ ⊆ D`.

* I1 `resolves_iff_image_factor`: the answer field is a function of the retained image on every
  `Γ ⊆ D` iff `ker α ⊆ ker ρ` on `D`, i.e. iff `α` resolves `ρ` on `D` (the release's
  `Cascade.Observation.Resolves`, which is the definition used for "the image answers the demand").
  An exact image update along `e` is likewise the release's `Cascade.Sufficiency.Recognizes D α e`
  (`Cascade.Sufficiency.image_update_iff`).
* I2 `serves_iff`, `serves_word`, `serves_iff_ker_joint`, `joint_serves`: serving images are those
  whose kernel on `D` lies inside the kernel of the joint map `m ↦ (ρ m, (e m)_{e ∈ 𝓔})`;
  updates compose along finite restriction words.
* I3 `fieldUpdates_iff`: the updated answer field is a function of the retained image iff `e` is
  fibre-uniform for `α` on `D` **and** `ρ` is constant on the `e`-part of each `α`-fibre.  Hence
  `fieldUpdates_recognizes`: recovering the updated field (for all `Γ ⊆ D`) forces an exact image
  update; the requested separating witness does not exist at family level.  The separation reappears
  once empty survivor sets are excluded: `FieldUpdates` takes the class of families as its first
  argument, `𝒫 D` in I3 and the subfamilies with nonempty survivors in `fieldUpdatesNE_not_exact`.
* I4: the brief's `Bool × Bool` example.
* I5 `hull_lossy`: the hull forgets which sets are members.
-/

namespace B005.ImageRetention
open Cascade.Family Cascade.Sufficiency
open Cascade.Observation (Resolves)

variable {M V W : Type}

/-! ## I1 Answering -/

/-- **I1.** The image answers the demand — the answer field `ρ '' Γ` is a function of the retained
image `α '' Γ`, for every `Γ ⊆ D` — iff `ker α ⊆ ker ρ` on `D`, that is, iff `α` resolves `ρ` on
`D`. -/
theorem resolves_iff_image_factor (D : Set M) (α : M → W) (ρ : M → V) :
    Resolves D α ρ ↔ ∃ f : Set W → Set V, ∀ Γ ⊆ D, f (α '' Γ) = ρ '' Γ := by
  constructor
  · intro h
    refine ⟨fun S => {v | ∃ m ∈ D, α m ∈ S ∧ ρ m = v}, fun Γ hΓ => ?_⟩
    ext v; constructor
    · rintro ⟨m, hm, ⟨m0, hm0, hα⟩, rfl⟩
      exact ⟨m0, hm0, h m0 (hΓ hm0) m hm hα⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m, hΓ hm, ⟨m, hm, rfl⟩, rfl⟩
  · rintro ⟨f, hf⟩ m hm m' hm' hα
    have h1 := hf {m} (Set.singleton_subset_iff.2 hm)
    have h2 := hf {m'} (Set.singleton_subset_iff.2 hm')
    simp only [Set.image_singleton] at h1 h2
    rw [hα, h2] at h1
    exact (Set.singleton_eq_singleton_iff.1 h1).symm

/-! ## I2 Serving images -/

/-! The image update along `restrict · e` is exact on `D` — some `Φ` has
`Φ (α '' Γ) = α '' restrict Γ e` for every `Γ ⊆ D` — iff `Recognizes D α e`
(the release's `image_update_iff`); `Recognizes` is the definition used. -/

/-- `α` serves `(ρ, 𝓔)` on `D`: it answers `ρ` and updates exactly along every `e ∈ 𝓔`. -/
def Serves (D : Set M) (α : M → W) (ρ : M → V) (𝓔 : Set (M → Prop)) : Prop :=
  Resolves D α ρ ∧ ∀ e ∈ 𝓔, Recognizes D α e

/-- **I2.** Serving is the pointwise kernel condition. -/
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

/-- A finite restriction word: accept `e₁`, then `e₂`, … -/
def restrictWord (Γ : Set M) (w : List (M → Prop)) : Set M := w.foldl restrict Γ

theorem restrictWord_subset (Γ : Set M) (w : List (M → Prop)) : restrictWord Γ w ⊆ Γ := by
  induction w generalizing Γ with
  | nil => exact fun _ h => h
  | cons e w ih => exact fun m hm => (ih (restrict Γ e) hm).1

/-- **I2, closure under words.** A serving image updates exactly along every finite word over `𝓔`,
and the answer field after the word is a function of the image before it. -/
theorem serves_word {D : Set M} {α : M → W} {ρ : M → V} {𝓔 : Set (M → Prop)}
    (h : Serves D α ρ 𝓔) (w : List (M → Prop)) (hw : ∀ e ∈ w, e ∈ 𝓔) :
    (∃ Φ : Set W → Set W, ∀ Γ ⊆ D, Φ (α '' Γ) = α '' restrictWord Γ w) ∧
      (∃ Ψ : Set W → Set V, ∀ Γ ⊆ D, Ψ (α '' Γ) = ρ '' restrictWord Γ w) := by
  have hΦ : ∃ Φ : Set W → Set W, ∀ Γ ⊆ D, Φ (α '' Γ) = α '' restrictWord Γ w := by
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
  exact hf _ ((restrictWord_subset Γ w).trans hΓ)

/-- The joint map: the demand together with every evidence verdict. -/
def joint (ρ : M → V) (𝓔 : Set (M → Prop)) (m : M) : V × (𝓔 → Prop) := (ρ m, fun e => e.1 m)

/-- **I2, kernel form.** `α` serves iff `ker α ⊆ ker (joint ρ 𝓔)` on `D`. -/
theorem serves_iff_ker_joint {D : Set M} {α : M → W} {ρ : M → V} {𝓔 : Set (M → Prop)} :
    Serves D α ρ 𝓔 ↔ ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → joint ρ 𝓔 m = joint ρ 𝓔 m' := by
  rw [serves_iff]
  have key : ∀ m m' : M, joint ρ 𝓔 m = joint ρ 𝓔 m' ↔ (ρ m = ρ m' ∧ ∀ e ∈ 𝓔, (e m ↔ e m')) := by
    intro m m'
    simp only [joint, Prod.mk.injEq, funext_iff, eq_iff_iff, Subtype.forall]
  simp only [key]

/-- **I2, the joint map serves** (and by `serves_iff_ker_joint` it is the coarsest such, in the
kernel order). -/
theorem joint_serves (D : Set M) (ρ : M → V) (𝓔 : Set (M → Prop)) :
    Serves D (joint ρ 𝓔) ρ 𝓔 :=
  serves_iff_ker_joint.2 fun _ _ _ _ h => h

/-! ## I3 Updating the answer field from the image -/

/-- The updated answer field `ρ '' restrict Γ e` is a function of the retained image `α '' Γ`, for
the families `Γ` of the class `𝒢`.  Two classes are used: every subfamily of `D` (`𝒫 D`, I3), and
the subfamilies of `D` whose survivors are nonempty, `{Γ | Γ ⊆ D ∧ (restrict Γ e).Nonempty}`, where
the empty field is not asked for (`fieldUpdatesNE_not_exact`; this class is introduced here and is
not in the release). -/
def FieldUpdates (𝒢 : Set (Set M)) (α : M → W) (ρ : M → V) (e : M → Prop) : Prop :=
  ∃ Φ : Set W → Set V, ∀ Γ ∈ 𝒢, Φ (α '' Γ) = ρ '' restrict Γ e

/-- **I3.** Field update iff, on `D`, `α`-equal situations agree on `e`, and agree on `ρ` when
they satisfy `e`. -/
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

/-- **I3, consequence.** Recovering the updated field forces fibre-uniformity of `e`, hence
(`image_update_iff`) an exact image update: at family level (all `Γ ⊆ D`, empty survivor sets
included) there is no `α` with a field update for `e` but no exact image update. -/
theorem fieldUpdates_recognizes {D : Set M} {α : M → W} {ρ : M → V} {e : M → Prop}
    (h : FieldUpdates (𝒫 D) α ρ e) : Recognizes D α e :=
  fun m hm m' hm' hα => ((fieldUpdates_iff D α ρ e).1 h m hm m' hm' hα).1

/-- When `α` answers `ρ` (in particular when `α` refines `ρ`), field update and exact image update
coincide. -/
theorem fieldUpdates_iff_recognizes_of_resolves {D : Set M} {α : M → W} {ρ : M → V}
    {e : M → Prop} (ha : Resolves D α ρ) : FieldUpdates (𝒫 D) α ρ e ↔ Recognizes D α e := by
  refine ⟨fieldUpdates_recognizes, fun hr => ?_⟩
  exact (fieldUpdates_iff D α ρ e).2 fun m hm m' hm' hα =>
    ⟨hr m hm m' hm' hα, fun _ => ha m hm m' hm' hα⟩

/-- For `α = ρ` the field update is, as a statement, the exact image update. -/
theorem fieldUpdates_self (D : Set M) (ρ : M → V) (e : M → Prop) :
    FieldUpdates (𝒫 D) ρ ρ e ↔ Recognizes D ρ e := image_update_iff D ρ e

/-- **I3, separating witness for the nonempty-survivor variant** (the family-level analogue of
A09's `fut_not_self_of_refines`, with a constant demand as there): `α` strictly refines `ρ`,
the nonempty-survivor field update exists, the image update along `e` is not exact, and therefore
the full field update fails. -/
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

/-! ## I4 The brief's example -/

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

/-- `e_c` is not constant on `Prod.fst`-fibres. -/
theorem i4_not_recognizes (c : Bool) : ¬ Recognizes Set.univ Prod.fst (eC c) := by
  intro h
  have := h (c, c) trivial (c, !c) trivial rfl
  cases c <;> simp [eC] at this

/-- **I4.** No update of `ρ`-images along `e_c` exists (via `image_update_iff`). -/
theorem i4_no_update (c : Bool) :
    ¬ ∃ Φ : Set Bool → Set Bool,
      ∀ Γ ⊆ (Set.univ : Set (Bool × Bool)), Φ (Prod.fst '' Γ) = Prod.fst '' restrict Γ (eC c) :=
  fun h => i4_not_recognizes c ((image_update_iff Set.univ Prod.fst (eC c)).1 h)

/-- **I4.** The joint image `(ρ, snd)` serves `(fst, {e_c})`. -/
theorem i4_joint_serves :
    Serves Set.univ (fun m : Bool × Bool => (m.1, m.2)) Prod.fst (Set.range eC) := by
  refine serves_iff.2 fun m _ m' _ h => ?_
  have : m = m' := by simpa using h
  subst this
  exact ⟨rfl, fun _ _ => Iff.rfl⟩

/-- And the generic joint map of I2 serves here too. -/
theorem i4_generic_joint_serves :
    Serves Set.univ (joint Prod.fst (Set.range eC)) Prod.fst (Set.range eC) :=
  joint_serves _ _ _

/-! ## I5 The hull is lossy -/

/-- **I5.** `{{a},{b},{a,b}}` and `{{a},{b}}` have the same hull (meet `∅`, join `univ`), but only
the first has a member containing both `a` and `b`. -/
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

end B005.ImageRetention
