import Cascade.Abstraction
import Cascade.Family

/-!
# Cascade.Sufficiency — three sufficiencies of a view: answering, recognizing evidence, updating

Fix a domain `D` of source situations, a view `α : M → V` and admitted evidence `e : M → Prop`.

1. **Answering sufficiency is hereditary** under restriction (`suffOn_mono`, list form
   `sufficient_sublist`); the failure `Cascade.Abstraction.one_shot_not_update_stable` is a
   revision, not a restriction
   (`one_shot_is_revision`, `one_shot_hereditary`).
2. **Recognizing evidence.**  The survivors' image is a function of the retained image, for every
   family in `D`, iff `e` is fibre-uniform on `D` (`image_update_iff`), iff `e` is a predicate of the
   view (`recognizes_iff_factor`); witness of failure `same_image_different_survivors`.
3. **Updating the field without the survivors.**  The survivors' image lies between two sets
   computed from the retained image (`survivors_between`), both attained (`lower_attained`,
   `upper_attained`); the updated field is recoverable iff the question agrees on the bounds
   (`updated_field_recoverable_iff`, `updated_field_of_bounds`); the answer can be recoverable when
   the survivors are not (`recover_field_not_survivors`).
4. **Caches** (`cache_sound_iff`).

`Recognizes` is the kernel inclusion `ker α ⊆ ker e` on `D`; `cache_sound_iff` is the same
factorization for a key.  The domain `D`, the view `α` and the evidence `e` are premises of every
statement.  Nothing here is a cheap constructive check: the bounds need the fibre classification of `e` over
`D`, a semantic property of `e` and `α`.
-/

namespace Cascade.Sufficiency
open Cascade.Answer Cascade.Family

variable {M V A : Type}

/-! ## 1. Answering sufficiency -/

/-- The question factors through the view on the family. -/
def SuffOn (Γ : Set M) (q : M → A) (α : M → V) (q' : V → A) : Prop := ∀ m ∈ Γ, q m = q' (α m)

theorem suffOn_mono {Γ Γ' : Set M} {q : M → A} {α : M → V} {q' : V → A} (h : Γ' ⊆ Γ)
    (hs : SuffOn Γ q α q') : SuffOn Γ' q α q' := fun m hm => hs m (h hm)

theorem sufficient_sublist [DecidableEq A] {ws ws' : List M} {q : M → A} {α : M → V} {q' : V → A}
    (h : ∀ w ∈ ws', w ∈ ws) (hs : Cascade.Abstraction.Sufficient ws q α q') :
    Cascade.Abstraction.Sufficient ws' q α q' := fun w hw => hs w (h w hw)

/-- `Cascade.Abstraction.one_shot_not_update_stable` replaces `[1,3]` by `[2,3]`: a revision admitting
a situation absent from the old family, not a restriction. -/
theorem one_shot_is_revision : ¬ ∀ w ∈ ([2, 3] : List (Fin 4)), w ∈ ([1, 3] : List (Fin 4)) := by
  decide

/-- The same view stays sufficient on every subfamily of the old family. -/
theorem one_shot_hereditary (ws : List (Fin 4)) (h : ∀ w ∈ ws, w ∈ ([1, 3] : List (Fin 4))) :
    Cascade.Abstraction.Sufficient ws Cascade.Abstraction.q6 Cascade.Abstraction.α6
      (fun v => v == 1 || v == 3) := by
  intro w hw
  have := h w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl <;> decide

/-! ## 2. Recognizing evidence from the view -/

/-- `e` is **fibre-uniform** on `D`: the view never separates an `e`-situation from a non-`e` one. -/
def Recognizes (D : Set M) (α : M → V) (e : M → Prop) : Prop :=
  ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → (e m ↔ e m')

-- REUSE whole-goal probe: Cascade.Sufficiency.recognizes_iff_factor
set_option maxHeartbeats 80000 in
#time example {D : Set M} {α : M → V} {e : M → Prop} :
    Recognizes D α e ↔ ∃ ē : V → Prop, ∀ m ∈ D, (e m ↔ ē (α m)) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Sufficiency.recognizes_iff_factor
theorem recognizes_iff_factor {D : Set M} {α : M → V} {e : M → Prop} :
    Recognizes D α e ↔ ∃ ē : V → Prop, ∀ m ∈ D, (e m ↔ ē (α m)) := by
  constructor
  · intro h
    refine ⟨fun v => ∃ m ∈ D, α m = v ∧ e m, fun m hm => ⟨fun he => ⟨m, hm, rfl, he⟩, ?_⟩⟩
    rintro ⟨m', hm', hα, he'⟩; exact (h m' hm' m hm hα).1 he'
  · rintro ⟨ē, hē⟩ m hm m' hm' hα
    rw [hē m hm, hē m' hm', hα]

/-- The survivors' image computed from the retained image when `e` is recognized. -/
def imgAdmit (D : Set M) (α : M → V) (e : M → Prop) (S : Set V) : Set V :=
  {v | v ∈ S ∧ ∃ m ∈ D, α m = v ∧ e m}

/-- **Exact image update iff fibre-uniform.** -/
theorem image_update_iff (D : Set M) (α : M → V) (e : M → Prop) :
    (∃ Φ : Set V → Set V, ∀ Γ ⊆ D, Φ (α '' Γ) = α '' restrict Γ e) ↔ Recognizes D α e := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    have key : ∀ m ∈ D, ∀ m' ∈ D, α m = α m' → e m → e m' := by
      intro m hm m' hm' hα he
      have h1 := hΦ {m} (Set.singleton_subset_iff.2 hm)
      have h2 := hΦ {m'} (Set.singleton_subset_iff.2 hm')
      rw [Set.image_singleton, hα] at h1
      rw [Set.image_singleton, h1] at h2
      have : α m ∈ α '' restrict {m} e := ⟨m, ⟨rfl, he⟩, rfl⟩
      rw [h2] at this
      obtain ⟨x, ⟨hx, hex⟩, -⟩ := this
      rw [Set.mem_singleton_iff] at hx; subst hx; exact hex
    exact fun m hm m' hm' hα => ⟨key m hm m' hm' hα, key m' hm' m hm hα.symm⟩
  · intro h
    refine ⟨imgAdmit D α e, fun Γ hΓ => ?_⟩
    ext v; constructor
    · rintro ⟨⟨m0, hm0, rfl⟩, m, hm, hα, he⟩
      exact ⟨m0, ⟨hm0, (h m hm m0 (hΓ hm0) hα).1 he⟩, rfl⟩
    · rintro ⟨m, ⟨hm, he⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, m, hΓ hm, rfl, he⟩

-- REUSE whole-goal probe: Cascade.Sufficiency.same_image_different_survivors
set_option maxHeartbeats 80000 in
#time example {α : M → V} {e : M → Prop} {m m' : M}
    (hα : α m = α m') (he : e m) (hne : ¬ e m') :
    α '' {m} = α '' {m'} ∧ (restrict {m} e).Nonempty ∧ restrict {m'} e = ∅ := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Sufficiency.same_image_different_survivors
/-- **U2 witness**: a fibre that mixes `e` and non-`e` gives two families with one image, one with
survivors and one with none. -/
theorem same_image_different_survivors {α : M → V} {e : M → Prop} {m m' : M}
    (hα : α m = α m') (he : e m) (hne : ¬ e m') :
    α '' {m} = α '' {m'} ∧ (restrict {m} e).Nonempty ∧ restrict {m'} e = ∅ := by
  refine ⟨by simp [hα], ⟨m, rfl, he⟩, ?_⟩
  ext x; simp only [restrict, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro rfl; exact hne

/-! ## 3. Updating the field without reconstructing the survivors -/

/-- Views all of whose `D`-preimages satisfy `e`. -/
def lowerS (D : Set M) (α : M → V) (e : M → Prop) (S : Set V) : Set V :=
  {v | v ∈ S ∧ ∀ m ∈ D, α m = v → e m}

/-- Views some of whose `D`-preimages satisfy `e`. -/
def upperS (D : Set M) (α : M → V) (e : M → Prop) (S : Set V) : Set V := imgAdmit D α e S

theorem lower_sub_upper {D : Set M} {α : M → V} {e : M → Prop} {S : Set V} (hS : S ⊆ α '' D) :
    lowerS D α e S ⊆ upperS D α e S := by
  rintro v ⟨hv, hall⟩
  obtain ⟨m, hm, rfl⟩ := hS hv
  exact ⟨hv, m, hm, rfl, hall m hm rfl⟩

/-- **The survivors' image is bracketed by two sets computed from the retained image.** -/
theorem survivors_between {D Γ : Set M} {α : M → V} {e : M → Prop} (hΓ : Γ ⊆ D) :
    lowerS D α e (α '' Γ) ⊆ α '' restrict Γ e ∧ α '' restrict Γ e ⊆ upperS D α e (α '' Γ) := by
  refine ⟨?_, ?_⟩
  · rintro v ⟨⟨m, hm, rfl⟩, hall⟩
    exact ⟨m, ⟨hm, hall m (hΓ hm) rfl⟩, rfl⟩
  · rintro v ⟨m, ⟨hm, he⟩, rfl⟩
    exact ⟨⟨m, hm, rfl⟩, m, hΓ hm, rfl, he⟩

/-- The upper bound is attained: take every `D`-preimage of the image. -/
theorem upper_attained {D : Set M} {α : M → V} {e : M → Prop} {S : Set V} (hS : S ⊆ α '' D) :
    ∃ Γ ⊆ D, α '' Γ = S ∧ α '' restrict Γ e = upperS D α e S := by
  refine ⟨{m | m ∈ D ∧ α m ∈ S}, fun m hm => hm.1, ?_, ?_⟩
  · ext v; constructor
    · rintro ⟨m, ⟨-, hv⟩, rfl⟩; exact hv
    · intro hv; obtain ⟨m, hm, rfl⟩ := hS hv; exact ⟨m, ⟨hm, hv⟩, rfl⟩
  · ext v; constructor
    · rintro ⟨m, ⟨⟨hm, hv⟩, he⟩, rfl⟩; exact ⟨hv, m, hm, rfl, he⟩
    · rintro ⟨hv, m, hm, rfl, he⟩; exact ⟨m, ⟨⟨hm, hv⟩, he⟩, rfl⟩

/-- The lower bound is attained: in every mixed fibre keep only a non-`e` preimage. -/
theorem lower_attained {D : Set M} {α : M → V} {e : M → Prop} {S : Set V} (hS : S ⊆ α '' D) :
    ∃ Γ ⊆ D, α '' Γ = S ∧ α '' restrict Γ e = lowerS D α e S := by
  let Γ : Set M := {m | m ∈ D ∧ α m ∈ S ∧ ((∃ m' ∈ D, α m' = α m ∧ ¬ e m') → ¬ e m)}
  refine ⟨Γ, fun m hm => hm.1, ?_, ?_⟩
  · ext v; constructor
    · rintro ⟨m, ⟨-, hv, -⟩, rfl⟩; exact hv
    · intro hv
      obtain ⟨m0, hm0, rfl⟩ := hS hv
      by_cases hmix : ∃ m' ∈ D, α m' = α m0 ∧ ¬ e m'
      · obtain ⟨m', hm', hα, hne⟩ := hmix
        exact ⟨m', ⟨hm', hα ▸ hv, fun _ => hne⟩, hα⟩
      · exact ⟨m0, ⟨hm0, hv, fun h => absurd h hmix⟩, rfl⟩
  · ext v; constructor
    · rintro ⟨m, ⟨⟨hm, hv, hcond⟩, he⟩, rfl⟩
      refine ⟨hv, fun m' hm' hα => ?_⟩
      by_contra hne; exact hcond ⟨m', hm', hα, hne⟩ he
    · rintro ⟨hv, hall⟩
      obtain ⟨m0, hm0, rfl⟩ := hS hv
      have hnomix : ¬ ∃ m' ∈ D, α m' = α m0 ∧ ¬ e m' := by
        rintro ⟨m', hm', hα, hne⟩; exact hne (hall m' hm' hα)
      exact ⟨m0, ⟨⟨hm0, hv, fun h => absurd h hnomix⟩, hall m0 hm0 rfl⟩, rfl⟩

/-- The updated field through a sufficient view. -/
theorem updated_field_view {D Γ : Set M} {q : M → A} {α : M → V} {q' : V → A} {e : M → Prop}
    (hq : SuffOn D q α q') (hΓ : Γ ⊆ D) : Field (restrict Γ e) q = q' '' (α '' restrict Γ e) := by
  rw [field_view (Γ := restrict Γ e) (fun m hm => hq m (hΓ hm.1))]; rfl

/-- **The updated field from the bounds**, when the question agrees on them. -/
theorem updated_field_of_bounds {D Γ : Set M} {q : M → A} {α : M → V} {q' : V → A} {e : M → Prop}
    (hq : SuffOn D q α q') (hΓ : Γ ⊆ D)
    (hb : q' '' lowerS D α e (α '' Γ) = q' '' upperS D α e (α '' Γ)) :
    Field (restrict Γ e) q = q' '' upperS D α e (α '' Γ) := by
  rw [updated_field_view hq hΓ]
  obtain ⟨h1, h2⟩ := survivors_between (e := e) (α := α) hΓ
  exact le_antisymm (Set.image_mono h2) (hb ▸ Set.image_mono h1)

-- REUSE whole-goal probe: Cascade.Sufficiency.updated_field_recoverable_iff
set_option maxHeartbeats 80000 in
#time example {D : Set M} {q : M → A} {α : M → V} {q' : V → A}
    {e : M → Prop} (hq : SuffOn D q α q') {S : Set V} (hS : S ⊆ α '' D) :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = S → α '' Γ₂ = S →
        Field (restrict Γ₁ e) q = Field (restrict Γ₂ e) q) ↔
      q' '' lowerS D α e S = q' '' upperS D α e S := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Sufficiency.updated_field_recoverable_iff
/-- **Exact criterion**: the updated field is the same for every family with a given retained
image iff the question takes the same values on the two bounds. -/
theorem updated_field_recoverable_iff {D : Set M} {q : M → A} {α : M → V} {q' : V → A}
    {e : M → Prop} (hq : SuffOn D q α q') {S : Set V} (hS : S ⊆ α '' D) :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = S → α '' Γ₂ = S →
        Field (restrict Γ₁ e) q = Field (restrict Γ₂ e) q) ↔
      q' '' lowerS D α e S = q' '' upperS D α e S := by
  constructor
  · intro h
    obtain ⟨Γl, hl, hli, hls⟩ := lower_attained (e := e) hS
    obtain ⟨Γu, hu, hui, hus⟩ := upper_attained (e := e) hS
    have := h Γl hl Γu hu hli hui
    rw [updated_field_view hq hl, updated_field_view hq hu, hls, hus] at this
    exact this
  · intro hb Γ₁ h₁ Γ₂ h₂ e₁ e₂
    rw [updated_field_of_bounds hq h₁ (e₁ ▸ hb), updated_field_of_bounds hq h₂ (e₂ ▸ hb), e₁, e₂]

/-- **The answer can be recoverable when the survivors are not**, for a non-constant question.
View `0` has preimages `0` (evidence) and `1` (not); views `1`, `2` are pure evidence.  The
survivors' image is not determined (view `0` may or may not survive), the updated field is. -/
theorem recover_field_not_survivors :
    let D : Set (Fin 4) := Set.univ
    let α : Fin 4 → Fin 3 := fun m => if m = 3 then 2 else if m = 2 then 1 else 0
    let e : Fin 4 → Prop := fun m => m ≠ 1
    let q' : Fin 3 → Bool := fun v => v ≠ 2
    let S : Set (Fin 3) := Set.univ
    lowerS D α e S ≠ upperS D α e S ∧ q' '' lowerS D α e S = q' '' upperS D α e S ∧
      (∃ v w, q' v ≠ q' w) := by
  intro D α e q' S
  have hS : S ⊆ α '' D := fun v _ => ⟨if v = 2 then 3 else if v = 1 then 2 else 0, Set.mem_univ _,
    by fin_cases v <;> simp [α]⟩
  have hl1 : (1 : Fin 3) ∈ lowerS D α e S := ⟨trivial, fun m _ h => by
    revert h; fin_cases m <;> simp [α, e]⟩
  have hl2 : (2 : Fin 3) ∈ lowerS D α e S := ⟨trivial, fun m _ h => by
    revert h; fin_cases m <;> simp [α, e]⟩
  have hu0 : (0 : Fin 3) ∈ upperS D α e S := ⟨trivial, 0, trivial, by simp [α], by simp [e]⟩
  have hl0 : (0 : Fin 3) ∉ lowerS D α e S := fun h => h.2 1 trivial (by simp [α]) rfl
  refine ⟨fun h => hl0 (h ▸ hu0), ?_, ⟨0, 2, by simp [q']⟩⟩
  ext b; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, lower_sub_upper (D := D) (α := α) (e := e) hS hv, rfl⟩
  · rintro ⟨v, -, rfl⟩
    fin_cases v
    · exact ⟨1, hl1, by simp [q']⟩
    · exact ⟨1, hl1, rfl⟩
    · exact ⟨2, hl2, rfl⟩


/-! ## 4. Caches: a stored value is sound for a key iff it factors through the key -/

/-- **Cache soundness**: a cache keyed by `κ` returns `val` for every input iff `val` is constant on
the fibres of `κ`. -/
theorem cache_sound_iff {K X W : Type} [Nonempty W] (κ : X → K) (val : X → W) :
    (∃ c : K → W, ∀ x, c (κ x) = val x) ↔ ∀ x y, κ x = κ y → val x = val y := by
  classical
  constructor
  · rintro ⟨c, hc⟩ x y h; rw [← hc x, ← hc y, h]
  · intro h
    refine ⟨fun k => if hk : ∃ x, κ x = k then val (Classical.choose hk)
      else Classical.choice inferInstance, fun x => ?_⟩
    have hk : ∃ y, κ y = κ x := ⟨x, rfl⟩
    simp only [dif_pos hk]
    exact h _ _ (Classical.choose_spec hk)

end Cascade.Sufficiency
