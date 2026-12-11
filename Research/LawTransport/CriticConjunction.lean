import Research.LawTransport.Basic

/-!
# Critic notes on `LawTransport` (B025, critic-1)

* `localConj_iff_local`: the window-local conjunctions of `RR18.LocalHull` (complete assignments,
  coordinate windows `u j`) are exactly `LawTransport.Local` for the restriction views
  `proj (u j)`. (RR18's definitions are restated here verbatim, since that file lives at another
  commit.)
* `lawImage_inter_iff`: images commute with a conjunction iff every coarse case reached by an
  `L`-case and by an `M`-case of `Γ` is reached by an `L ∩ M`-case (per-fibre common witness).
* `descends_iff_forall_inter`: descent of `L` is exactly "images commute with every conjunction
  `L ∩ M`" (singletons `M` suffice): the hypothesis of `lawImage_inter_of_descends` is necessary
  uniformly in the other conjunct, not for one fixed `M`.
* `inter_commutes_without_descent`: for one fixed `M`, commutation without either conjunct descending.
* `localDescends_iff_relLocal`: the composition theorem is descent plus `relLocal_iff` on `Ω`.
* `invisible_field`: the unformalized half of `invisible_iff`'s docstring, for fields.
-/

namespace LawTransport.Critic

open Set LawTransport

section Windows

variable {ι J : Type} {X : ι → Type} (u : J → Set ι)

def AgreeOn (s : Set ι) (x y : ∀ i, X i) : Prop := ∀ i ∈ s, x i = y i

def proj (s : Set ι) (x : ∀ i, X i) : ∀ i : s, X i := fun i => x i

def ReadsOnly (s : Set ι) (P : (∀ i, X i) → Prop) : Prop := ∀ x y, AgreeOn s x y → (P x ↔ P y)

def LocalConj (E : Set (∀ i, X i)) : Prop :=
  ∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x, x ∈ E ↔ ∀ j, P j x

theorem proj_eq_iff (s : Set ι) (x y : ∀ i, X i) : proj s x = proj s y ↔ AgreeOn s x y := by
  constructor
  · intro h i hi; exact congrFun h ⟨i, hi⟩
  · intro h; funext i; exact h i i.2

/-- **Exactness of the formalization**: RR18's window-local conjunctions are `Local` for the
restriction views. -/
theorem localConj_iff_local (E : Set (∀ i, X i)) :
    LocalConj u E ↔ Local (fun j => proj (X := X) (u j)) E := by
  constructor
  · rintro ⟨P, hP, hEq⟩
    refine ⟨fun j => {z | ∃ x, proj (u j) x = z ∧ P j x}, ?_⟩
    ext x
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
    rw [hEq x]
    constructor
    · intro h j; exact ⟨x, rfl, h j⟩
    · intro h j
      obtain ⟨x', e, hx'⟩ := h j
      exact (hP j x' x ((proj_eq_iff _ _ _).1 e)).1 hx'
  · rintro ⟨A, rfl⟩
    refine ⟨fun j x => proj (u j) x ∈ A j, fun j x y hxy => ?_, fun x => ?_⟩
    · show proj (u j) x ∈ A j ↔ proj (u j) y ∈ A j
      rw [(proj_eq_iff _ _ _).2 hxy]
    · simp only [mem_iInter, mem_preimage]

end Windows

variable {X Y : Type*}

/-- **Per-fibre common witness**: the exact condition for images to commute with a conjunction. -/
theorem lawImage_inter_iff (Γ : Set X) (f : X → Y) (L M : Set X) :
    lawImage Γ f (L ∩ M) = lawImage Γ f L ∩ lawImage Γ f M ↔
      ∀ x ∈ Γ ∩ L, ∀ x' ∈ Γ ∩ M, f x = f x' → ∃ z ∈ Γ ∩ (L ∩ M), f z = f x := by
  constructor
  · intro h x hx x' hx' e
    have : f x ∈ lawImage Γ f L ∩ lawImage Γ f M := ⟨⟨x, hx, rfl⟩, ⟨x', hx', e.symm⟩⟩
    rw [← h] at this
    obtain ⟨z, hz, hfz⟩ := this
    exact ⟨z, hz, hfz⟩
  · intro h
    refine subset_antisymm (lawImage_inter_subset Γ f L M) ?_
    rintro y ⟨⟨x, hx, rfl⟩, x', hx', e⟩
    obtain ⟨z, hz, hfz⟩ := h x hx x' hx' e.symm
    exact ⟨z, hz, hfz⟩

/-- **Descent is necessary uniformly in the other conjunct** (singletons suffice). -/
theorem descends_iff_forall_inter (Γ : Set X) (f : X → Y) (L : Set X) :
    Descends Γ f L ↔ ∀ M : Set X, lawImage Γ f (L ∩ M) = lawImage Γ f L ∩ lawImage Γ f M := by
  constructor
  · intro h M; exact lawImage_inter_of_descends h
  · intro h
    rw [descends_iff_preimage]
    rintro x ⟨hx, hy⟩
    have hm : f x ∈ lawImage Γ f L ∩ lawImage Γ f {x} := ⟨hy, ⟨x, ⟨hx, rfl⟩, rfl⟩⟩
    rw [← h {x}] at hm
    obtain ⟨z, ⟨_, hzL, hzx⟩, _⟩ := hm
    rw [mem_singleton_iff] at hzx
    exact hzx ▸ hzL

/-- For one fixed `M`, commutation does not need either conjunct to descend. -/
theorem inter_commutes_without_descent :
    let f : Bool → Unit := fun _ => ()
    lawImage univ f ({true} ∩ {true}) = lawImage univ f {true} ∩ lawImage univ f {true} ∧
      ¬ Descends univ f {true} := by
  intro f
  refine ⟨by rw [inter_self, inter_self], fun h => ?_⟩
  have := (descends_lawImage h false trivial).2 ⟨true, ⟨trivial, rfl⟩, rfl⟩
  simp at this

/-- **Rival**: a descending law is a saturated piece `Γ ∩ f⁻¹ K` of the background, so
`lawImage_inter_of_descends` is Mathlib's projection formula `Set.image_inter_preimage`. -/
theorem inter_eq_preimage_of_descends {Γ : Set X} {f : X → Y} {L : Set X}
    (h : Descends Γ f L) : Γ ∩ L = Γ ∩ f ⁻¹' lawImage Γ f L := by
  ext x; exact ⟨fun ⟨hx, hL⟩ => ⟨hx, (descends_lawImage h x hx).1 hL⟩,
    fun ⟨hx, hy⟩ => ⟨hx, (descends_lawImage h x hx).2 hy⟩⟩

theorem lawImage_inter_of_descends' {Γ : Set X} {f : X → Y} {L M : Set X}
    (hL : Descends Γ f L) :
    lawImage Γ f (L ∩ M) = lawImage Γ f L ∩ lawImage Γ f M := by
  have e : Γ ∩ (L ∩ M) = (Γ ∩ M) ∩ f ⁻¹' lawImage Γ f L := by
    rw [← inter_assoc, inter_eq_preimage_of_descends hL]
    ext x; simp only [mem_inter_iff, mem_preimage]; tauto
  unfold lawImage at *
  rw [e, image_inter_preimage, inter_comm]

/-- **Rival**: `restrict_saturated` is the projection formula applied twice. -/
theorem restrict_saturated' (Γ : Set X) (f : X → Y) (L : Set X) (B : Set Y) :
    f '' (Γ ∩ f ⁻¹' B ∩ L) = f '' (Γ ∩ f ⁻¹' B) ∩ lawImage Γ f L := by
  have e : Γ ∩ f ⁻¹' B ∩ L = (Γ ∩ L) ∩ f ⁻¹' B := by
    ext x; simp only [mem_inter_iff, mem_preimage]; tauto
  rw [e, image_inter_preimage, image_inter_preimage]
  unfold lawImage
  ext y; simp only [mem_inter_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨image_mono inter_subset_left h1, h2⟩, h1⟩,
    fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩

variable {ι : Type*} {Z : ι → Type*}

/-- The composition theorem factors as descent plus relative locality on `Ω`. -/
theorem localDescends_iff_relLocal (π : ∀ u, Y → Z u) (Γ : Set X) (f : X → Y) (L : Set X) :
    (∃ L' : Set Y, Local π L' ∧ ∀ x ∈ Γ, x ∈ L ↔ f x ∈ L') ↔
      Descends Γ f L ∧ ∃ L' : Set Y, Local π L' ∧ f '' Γ ∩ L' = lawImage Γ f L := by
  rw [localDescends_iff, relLocal_iff π (f '' Γ) (lawImage Γ f L) (image_mono inter_subset_left)]

/-- `invisible_iff`'s docstring, for fields: an invisible law leaves the field of every
question factoring through `f` unchanged. -/
theorem invisible_field {A : Type*} (Γ : Set X) (f : X → Y) (L : Set X) (q' : Y → A)
    (h : lawImage Γ f L = f '' Γ) : (q' ∘ f) '' (Γ ∩ L) = (q' ∘ f) '' Γ := by
  rw [image_comp, image_comp]
  exact congrArg _ h

end LawTransport.Critic
