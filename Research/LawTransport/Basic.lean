import Mathlib

/-!
# Transporting a law along a change of description

`Γ : Set X` is a background family, `f : X → Y` a change of description, `L : Set X` a law.
`Ω = f '' Γ` is the coarse family, `K = f '' (Γ ∩ L)` the lawful coarse family.

* `may` / `must`: existential and universal reading of the law over a coarse case's fibre.
* `descends`: some coarse predicate decides the law throughout `Γ` (truth descent).
* `descends_iff_*`: truth descent ⇔ `Γ ∩ f⁻¹ K ⊆ L` ⇔ `may = must` on `Ω`.
* `Local`, `hull`: conjunctions of predicates each factoring through one of a family of
  views `π u : Y → Z u` (windows of coordinates are the special case of restrictions),
  and the local hull `⋂ u, π u ⁻¹' (π u '' K)`.
* `localDescends_iff`: a law has a truth-preserving translation into the local language iff
  it descends and `Ω ∩ hull K = K`.
* conjunction, negation and restriction-by-evidence results.
-/

namespace LawTransport

open Set

variable {X Y : Type*}

/-- The lawful coarse family. -/
def lawImage (Γ : Set X) (f : X → Y) (L : Set X) : Set Y := f '' (Γ ∩ L)

/-- Existential reading over the fibre in `Γ`. -/
def may (Γ : Set X) (f : X → Y) (L : Set X) (y : Y) : Prop := ∃ x ∈ Γ, f x = y ∧ x ∈ L

/-- Universal reading over the fibre in `Γ`. -/
def must (Γ : Set X) (f : X → Y) (L : Set X) (y : Y) : Prop := ∀ x ∈ Γ, f x = y → x ∈ L

/-- Truth descent: some coarse predicate decides the law at every case of the background. -/
def Descends (Γ : Set X) (f : X → Y) (L : Set X) : Prop :=
  ∃ L' : Set Y, ∀ x ∈ Γ, x ∈ L ↔ f x ∈ L'

theorem may_iff_mem_lawImage (Γ : Set X) (f : X → Y) (L : Set X) (y : Y) :
    may Γ f L y ↔ y ∈ lawImage Γ f L := by
  constructor
  · rintro ⟨x, hx, rfl, hL⟩; exact ⟨x, ⟨hx, hL⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hL⟩, rfl⟩; exact ⟨x, hx, rfl, hL⟩

/-- Negation exchanges the two readings. -/
theorem may_compl_iff (Γ : Set X) (f : X → Y) (L : Set X) (y : Y) :
    may Γ f Lᶜ y ↔ ¬ must Γ f L y := by
  unfold may must; push Not; rfl

theorem descends_iff_preimage (Γ : Set X) (f : X → Y) (L : Set X) :
    Descends Γ f L ↔ Γ ∩ f ⁻¹' lawImage Γ f L ⊆ L := by
  constructor
  · rintro ⟨L', hL'⟩ x ⟨hx, x', ⟨hx', hL⟩, hfx⟩
    exact (hL' x hx).2 (hfx ▸ (hL' x' hx').1 hL)
  · intro h
    refine ⟨lawImage Γ f L, fun x hx => ⟨fun hL => ⟨x, ⟨hx, hL⟩, rfl⟩, fun hy => h ⟨hx, hy⟩⟩⟩

theorem descends_iff_may_eq_must (Γ : Set X) (f : X → Y) (L : Set X) :
    Descends Γ f L ↔ ∀ x ∈ Γ, may Γ f L (f x) → must Γ f L (f x) := by
  rw [descends_iff_preimage]
  constructor
  · rintro h x hx hmay x' hx' hfx
    rw [may_iff_mem_lawImage] at hmay
    exact h ⟨hx', by rw [Set.mem_preimage, hfx]; exact hmay⟩
  · rintro h x ⟨hx, hy⟩
    exact h x hx ((may_iff_mem_lawImage _ _ _ _).2 hy) x hx rfl

/-- When the law descends, the lawful coarse family is its canonical translation. -/
theorem descends_lawImage {Γ : Set X} {f : X → Y} {L : Set X} (h : Descends Γ f L) :
    ∀ x ∈ Γ, x ∈ L ↔ f x ∈ lawImage Γ f L := by
  intro x hx
  exact ⟨fun hL => ⟨x, ⟨hx, hL⟩, rfl⟩,
    fun hy => (descends_iff_preimage Γ f L).1 h ⟨hx, hy⟩⟩

/-- Any truth-preserving translation, restricted to `Ω`, is the lawful coarse family. -/
theorem lawImage_eq_of_translation {Γ : Set X} {f : X → Y} {L : Set X} {L' : Set Y}
    (h : ∀ x ∈ Γ, x ∈ L ↔ f x ∈ L') : lawImage Γ f L = f '' Γ ∩ L' := by
  ext y; constructor
  · rintro ⟨x, ⟨hx, hL⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (h x hx).1 hL⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, (h x hx).2 hy⟩, rfl⟩

/-- The existentially transported restriction is always available with the unrestricted
target language: `f '' (Γ ∩ L) = f '' Γ ∩ lawImage Γ f L`, whether or not the law descends. -/
theorem lawImage_eq_inter (Γ : Set X) (f : X → Y) (L : Set X) :
    lawImage Γ f L = f '' Γ ∩ lawImage Γ f L := by
  ext y; constructor
  · intro hy; exact ⟨image_mono inter_subset_left hy, hy⟩
  · exact fun h => h.2

/-! ## Conjunction -/

theorem lawImage_inter_subset (Γ : Set X) (f : X → Y) (L M : Set X) :
    lawImage Γ f (L ∩ M) ⊆ lawImage Γ f L ∩ lawImage Γ f M := by
  rintro y ⟨x, ⟨hx, hL, hM⟩, rfl⟩
  exact ⟨⟨x, ⟨hx, hL⟩, rfl⟩, ⟨x, ⟨hx, hM⟩, rfl⟩⟩

/-- If one conjunct descends, images commute with the conjunction: its lawful
representatives are all the representatives of a fibre. -/
theorem lawImage_inter_of_descends {Γ : Set X} {f : X → Y} {L M : Set X}
    (hL : Descends Γ f L) :
    lawImage Γ f (L ∩ M) = lawImage Γ f L ∩ lawImage Γ f M := by
  refine subset_antisymm (lawImage_inter_subset Γ f L M) ?_
  rintro y ⟨hyL, x, ⟨hx, hM⟩, rfl⟩
  exact ⟨x, ⟨hx, (descends_lawImage hL x hx).2 hyL, hM⟩, rfl⟩

/-- Two cases collapsed to one coarse case, each satisfying a different law:
each image contains the coarse case, the image of the conjunction is empty. -/
theorem collapse_conjunction_failure :
    let Γ : Set Bool := univ
    let f : Bool → Unit := fun _ => ()
    lawImage Γ f {true} ∩ lawImage Γ f {false} = univ ∧
      lawImage Γ f ({true} ∩ {false}) = ∅ := by
  refine ⟨?_, ?_⟩
  · ext u; simp [lawImage]
  · ext u; simp [lawImage]

/-! ## Evidence -/

/-- A fixed translation is correct after every restriction of the background iff it
decides the law case by case. (The proof uses only singleton restrictions.) -/
theorem forall_restrict_iff {Γ : Set X} {f : X → Y} {L : Set X} {L' : Set Y} :
    (∀ E ⊆ Γ, f '' (E ∩ L) = f '' E ∩ L') ↔ ∀ x ∈ Γ, x ∈ L ↔ f x ∈ L' := by
  constructor
  · intro h x hx
    have := h {x} (singleton_subset_iff.2 hx)
    constructor
    · intro hL
      have : f x ∈ f '' ({x} ∩ L) := ⟨x, ⟨rfl, hL⟩, rfl⟩
      rw [h {x} (singleton_subset_iff.2 hx)] at this; exact this.2
    · intro hy
      have hm : f x ∈ f '' {x} ∩ L' := ⟨⟨x, rfl, rfl⟩, hy⟩
      rw [← this] at hm
      obtain ⟨x', ⟨rfl, hL⟩, _⟩ := hm; exact hL
  · intro h E hE
    exact lawImage_eq_of_translation (fun x hx => h x (hE hx))

/-- For one restriction `E`, the existentially transported law stays exact iff every coarse
fibre meeting the evidence and the law separately meets them jointly. -/
theorem restrict_common_witness_iff (Γ : Set X) (f : X → Y) (L E : Set X) (hE : E ⊆ Γ) :
    f '' (E ∩ L) = f '' E ∩ lawImage Γ f L ↔
      ∀ x ∈ E, ∀ x' ∈ Γ ∩ L, f x = f x' → ∃ z ∈ E ∩ L, f z = f x := by
  constructor
  · intro h x hx x' hx' hfx
    have : f x ∈ f '' E ∩ lawImage Γ f L := ⟨⟨x, hx, rfl⟩, ⟨x', hx', hfx.symm⟩⟩
    rw [← h] at this
    obtain ⟨z, hz, hfz⟩ := this; exact ⟨z, hz, hfz⟩
  · intro h
    ext y; constructor
    · rintro ⟨x, ⟨hx, hL⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, x, ⟨hE hx, hL⟩, rfl⟩
    · rintro ⟨⟨x, hx, rfl⟩, x', hx', hfx⟩
      obtain ⟨z, hz, hfz⟩ := h x hx x' hx' hfx.symm
      exact ⟨z, hz, hfz⟩

/-- Evidence visible through the description (a union of whole fibres of `Γ`) keeps the
existentially transported law exact. -/
theorem restrict_saturated (Γ : Set X) (f : X → Y) (L : Set X) (B : Set Y) :
    f '' (Γ ∩ f ⁻¹' B ∩ L) = f '' (Γ ∩ f ⁻¹' B) ∩ lawImage Γ f L := by
  rw [restrict_common_witness_iff Γ f L _ inter_subset_left]
  rintro x ⟨hx, hB⟩ x' ⟨hx', hL⟩ hfx
  exact ⟨x', ⟨⟨hx', by rw [Set.mem_preimage, ← hfx]; exact hB⟩, hL⟩, hfx.symm⟩

/-- An invisible contribution: a law can shrink the detailed family while leaving the coarse
family unchanged. Then the answer field `q '' (Γ ∩ L)` of any question `q = q' ∘ f` equals
`q '' Γ` (the law does not shrink any such field); answers that are not functions of the coarse
family, such as counts of detailed cases, can still change. -/
theorem invisible_iff (Γ : Set X) (f : X → Y) (L : Set X) :
    lawImage Γ f L = f '' Γ ↔ ∀ x ∈ Γ, ∃ x' ∈ Γ ∩ L, f x' = f x := by
  constructor
  · intro h x hx
    have : f x ∈ lawImage Γ f L := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', e⟩ := this; exact ⟨x', hx', e⟩
  · intro h
    refine (image_mono inter_subset_left).antisymm ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', e⟩ := h x hx; exact ⟨x', hx', e⟩

/-! ## Local expression through a family of views -/

variable {ι : Type*} {Z : ι → Type*}

/-- A conjunction of predicates each read through one view. -/
def Local (π : ∀ u, Y → Z u) (S : Set Y) : Prop :=
  ∃ A : ∀ u, Set (Z u), S = ⋂ u, π u ⁻¹' A u

/-- The local hull. -/
def hull (π : ∀ u, Y → Z u) (K : Set Y) : Set Y := ⋂ u, π u ⁻¹' (π u '' K)

theorem subset_hull (π : ∀ u, Y → Z u) (K : Set Y) : K ⊆ hull π K :=
  fun y hy => mem_iInter.2 fun u => ⟨y, hy, rfl⟩

theorem hull_local (π : ∀ u, Y → Z u) (K : Set Y) : Local π (hull π K) := ⟨_, rfl⟩

theorem hull_least (π : ∀ u, Y → Z u) {K S : Set Y} (hS : Local π S) (hK : K ⊆ S) :
    hull π K ⊆ S := by
  obtain ⟨A, rfl⟩ := hS
  intro y hy
  refine mem_iInter.2 fun u => ?_
  obtain ⟨y', hy', e⟩ := mem_iInter.1 hy u
  have := mem_iInter.1 (hK hy') u
  simpa [Set.mem_preimage, e] using this

/-- **Composition.** A law has a translation into the local language deciding it throughout
the background iff (i) it descends and (ii) the lawful coarse family is cut out of the coarse
family by its local hull. -/
theorem localDescends_iff (π : ∀ u, Y → Z u) (Γ : Set X) (f : X → Y) (L : Set X) :
    (∃ L' : Set Y, Local π L' ∧ ∀ x ∈ Γ, x ∈ L ↔ f x ∈ L') ↔
      Descends Γ f L ∧ f '' Γ ∩ hull π (lawImage Γ f L) = lawImage Γ f L := by
  constructor
  · rintro ⟨L', hloc, hL'⟩
    have hK := lawImage_eq_of_translation hL'
    refine ⟨⟨L', hL'⟩, ?_⟩
    apply subset_antisymm
    · have hsub : lawImage Γ f L ⊆ L' := by rw [hK]; exact inter_subset_right
      rintro y ⟨hΩ, hh⟩
      rw [hK]; exact ⟨hΩ, hull_least π hloc hsub hh⟩
    · exact subset_inter (image_mono inter_subset_left) (subset_hull π _)
  · rintro ⟨hd, heq⟩
    refine ⟨hull π (lawImage Γ f L), hull_local π _, fun x hx => ⟨fun hL => ?_, fun hy => ?_⟩⟩
    · exact subset_hull π _ ⟨x, ⟨hx, hL⟩, rfl⟩
    · have : f x ∈ lawImage Γ f L := heq ▸ ⟨⟨x, hx, rfl⟩, hy⟩
      exact (descends_lawImage hd x hx).2 this

/-- Existential transport alone: the lawful coarse family is locally expressible relative to
`Ω` iff `Ω ∩ hull K = K`. -/
theorem relLocal_iff (π : ∀ u, Y → Z u) (Ω K : Set Y) (hK : K ⊆ Ω) :
    (∃ L' : Set Y, Local π L' ∧ Ω ∩ L' = K) ↔ Ω ∩ hull π K = K := by
  constructor
  · rintro ⟨L', hloc, h⟩
    apply subset_antisymm
    · rw [← h]; exact inter_subset_inter_right _ (hull_least π hloc inter_subset_right)
    · exact subset_inter hK (subset_hull π K)
  · intro h; exact ⟨_, hull_local π K, h⟩

/-- The two conditions are independent.
(a) Truth descends along the identity, yet the coupled law `x 0 = x 2` on `Bool³` is not a
conjunction of predicates on the windows `{0,1}` and `{1,2}` (both projections are full). -/
def overlapWindows : Fin 2 → (Fin 3 → Bool) → (Fin 2 → Bool) :=
  fun u x => if u = 0 then ![x 0, x 1] else ![x 1, x 2]

def endsAgree : Set (Fin 3 → Bool) := {x | x 0 = x 2}

theorem descent_without_locality :
    Descends univ id endsAgree ∧
      ¬ (univ ∩ hull overlapWindows (lawImage univ id endsAgree) = lawImage univ id endsAgree) := by
  refine ⟨⟨endsAgree, fun x _ => Iff.rfl⟩, fun h => ?_⟩
  -- the assignment (true,false,false) lies in the hull but violates the law
  have hm : (![true, false, false] : Fin 3 → Bool) ∈
      univ ∩ hull overlapWindows (lawImage univ id endsAgree) := by
    refine ⟨trivial, mem_iInter.2 fun u => ?_⟩
    fin_cases u
    · exact ⟨![true, false, true], ⟨![true, false, true], ⟨trivial, rfl⟩, rfl⟩, by decide⟩
    · exact ⟨![false, false, false], ⟨![false, false, false], ⟨trivial, rfl⟩, rfl⟩, by decide⟩
  rw [h] at hm
  obtain ⟨x, ⟨_, hx⟩, e⟩ := hm
  have h0 : x 0 = true := congrFun e 0
  have h2 : x 2 = false := congrFun e 2
  have hx' : x 0 = x 2 := hx
  rw [h0, h2] at hx'; exact Bool.noConfusion hx'

/-- (b) A constant description makes the lawful image trivially local while the law does
not descend: one fibre holds lawful and unlawful cases. -/
theorem locality_without_descent :
    let f : Bool → Unit := fun _ => ()
    let π : Unit → Unit → Unit := fun _ _ => ()
    -- one view, constant
    ¬ Descends univ f {true} ∧ univ ∩ hull π (lawImage univ f {true}) = lawImage univ f {true} := by
  intro f π
  refine ⟨fun h => ?_, ?_⟩
  · have := (descends_lawImage h false trivial).2 ⟨true, ⟨trivial, rfl⟩, rfl⟩
    simp at this
  · ext u; simp [hull, lawImage, f]

end LawTransport
