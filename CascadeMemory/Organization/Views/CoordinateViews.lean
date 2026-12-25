import CascadeMemory.Form.Glue.CommutingInterfaces
import CascadeMemory.Organization.Views.Separation

/-!
# When two views glue, and the two coordinate views

* Two views glue for every compatible pair of attributions exactly when every two conditions with matching interface
  values are matched by one (`glue_two_iff`; for a commuting square, a weak pullback).
* The two coordinate views on two Boolean constituents glue on an admissible class `S` iff any two members have the
  first coordinate of one and the second of the other in common with a third (`coordGlue_iff`), that is, iff `S` is
  the product of its coordinate projections (`coordGlue_iff_rectangle`).
* The coordinate views neither separate nor glue on `{00, 01, 10}`; on the free product they glue but do not separate;
  under the law `g 0 = g 1` they separate but do not glue; on `{00, 01}` they do both (`coord_boundaries`).  No family
  of proper windows separates `{00, 01, 10}` (`Examples.NonProduct.proper_windows_not_separate`).
* Two partitions of three points have a co-occurrence that is not difunctional, and no commuting interface glues them
  (`partitions_not_difunctional`); the coordinates under `g 0 = g 1` have a difunctional one and glue through their
  common value (`coupled_gluesThrough`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views

open Agreement.Rejoining.Reconstruction (Realized)

variable {W : Type}

/-! ## Two views and an interface -/

theorem glue_two_iff {L₁ L₂ L₀ : Type} (S : Set W) (v₁ : W → L₁) (v₂ : W → L₂) (f₁ : L₁ → L₀)
    (f₂ : L₂ → L₀) :
    (∀ (e₁ : Set L₁) (e₂ : Set L₂), e₁ ⊆ v₁ '' S → e₂ ⊆ v₂ '' S → f₁ '' e₁ = f₂ '' e₂ →
        ∃ G ⊆ S, v₁ '' G = e₁ ∧ v₂ '' G = e₂) ↔
      (∀ x ∈ S, ∀ y ∈ S, f₁ (v₁ x) = f₂ (v₂ y) → ∃ z ∈ S, v₁ z = v₁ x ∧ v₂ z = v₂ y) := by
  constructor
  · intro h x hx y hy hxy
    obtain ⟨G, hG, h1, h2⟩ := h {v₁ x} {v₂ y} (by simpa using ⟨x, hx, rfl⟩)
      (by simpa using ⟨y, hy, rfl⟩) (by simp [hxy])
    have : v₁ x ∈ v₁ '' G := h1 ▸ rfl
    obtain ⟨z, hz, hzx⟩ := this
    have : v₂ z ∈ ({v₂ y} : Set L₂) := h2 ▸ ⟨z, hz, rfl⟩
    exact ⟨z, hG hz, hzx, this⟩
  · intro h e₁ e₂ h1 h2 hc
    refine ⟨{z | z ∈ S ∧ v₁ z ∈ e₁ ∧ v₂ z ∈ e₂}, fun z hz => hz.1, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact hz.2.1
      · intro l hl
        obtain ⟨x, hx, rfl⟩ := h1 hl
        have : f₁ (v₁ x) ∈ f₂ '' e₂ := hc ▸ ⟨v₁ x, hl, rfl⟩
        obtain ⟨m, hm, hfm⟩ := this
        obtain ⟨y, hy, rfl⟩ := h2 hm
        obtain ⟨z, hz, hzx, hzy⟩ := h x hx y hy hfm.symm
        exact ⟨z, ⟨hz, hzx ▸ hl, hzy ▸ hm⟩, hzx⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact hz.2.2
      · intro m hm
        obtain ⟨y, hy, rfl⟩ := h2 hm
        have : f₂ (v₂ y) ∈ f₁ '' e₁ := hc.symm ▸ ⟨v₂ y, hm, rfl⟩
        obtain ⟨l, hl, hfl⟩ := this
        obtain ⟨x, hx, rfl⟩ := h1 hl
        obtain ⟨z, hz, hzx, hzy⟩ := h x hx y hy hfl
        exact ⟨z, ⟨hz, hzx ▸ hl, hzy ▸ hm⟩, hzy⟩

open Form.Glue.JoinInterface Assembly in
theorem partitions_not_difunctional :
    ¬ Difunctional (K (L := fun _ => Bool) (fun i (s : Fin 3) => decide (s = if i then 0 else 2)) false true) ∧
      ¬ ∃ (β : Type) (f g : Bool → β), (∀ s : Fin 3, f (decide (s = 2)) = g (decide (s = 0))) ∧
        GluesThrough (L := fun _ => Bool) (fun i (s : Fin 3) => decide (s = if i then 0 else 2)) false true f g := by
  have h : ¬ Difunctional
      (K (L := fun _ => Bool) (fun i (s : Fin 3) => decide (s = if i then 0 else 2)) false true) := by
    simp only [Difunctional, K]; decide
  exact ⟨h, fun hg => h (exists_gluesThrough_iff.1 hg)⟩

open Form.Glue.JoinInterface Assembly in
theorem coupled_gluesThrough :
    Difunctional (K (fun i (g : {g : Fin 2 → Bool | g 0 = g 1}) => g.1 i) 0 1) ∧
      GluesThrough (fun i (g : {g : Fin 2 → Bool | g 0 = g 1}) => g.1 i) 0 1 id id := by
  have hK (a b : Bool) : K (fun i (g : {g : Fin 2 → Bool | g 0 = g 1}) => g.1 i) 0 1 a b ↔ a = b :=
    ⟨fun ⟨g, h1, h2⟩ => h1.symm.trans (g.2.trans h2), fun h => ⟨⟨fun _ => a, rfl⟩, rfl, h⟩⟩
  have hd : Difunctional (K (fun i (g : {g : Fin 2 → Bool | g 0 = g 1}) => g.1 i) 0 1) := by
    simp only [Difunctional, hK]; decide
  refine ⟨hd, (gluesThrough_iff fun g => g.2).2 ⟨hd, fun s t => ⟨fun h => ?_, sound_interface_of_join fun g => g.2⟩⟩⟩
  obtain ⟨u, hs, ht⟩ := (hK _ _).2 h
  exact (joinSetoid _ 0 1).trans' (joinSetoid_of_left hs.symm) (joinSetoid_of_right ht)

/-! ## Coordinate views -/

/-- The two coordinate (singleton-window) views on two Boolean constituents. -/
def coord (i : Fin 2) (g : Fin 2 → Bool) : Bool := g i

/-- Every pair of attributions attainable in the two coordinates that agree on the empty overlap, i.e. are both empty or
both nonempty, is the pair of images of some admissible attribution. -/
def CoordGlue (S : Set (Fin 2 → Bool)) : Prop :=
  ∀ e : ∀ _ : Fin 2, Set Bool, (∀ i, e i ⊆ coord i '' S) →
    ((e 0).Nonempty ↔ (e 1).Nonempty) → ∃ G, Realized S coord e G

theorem coordGlue_iff (S : Set (Fin 2 → Bool)) :
    CoordGlue S ↔ ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z 0 = x 0 ∧ z 1 = y 1 := by
  have h := glue_two_iff S (coord 0) (coord 1) (fun _ => ()) fun _ => ()
  simp only [true_imp_iff, coord] at h
  rw [← h]
  have hc (A B : Set Bool) : (fun _ => ()) '' A = (fun _ => ()) '' B ↔ (A.Nonempty ↔ B.Nonempty) := by
    simp [Set.ext_iff, Set.Nonempty]
  constructor
  · intro H e₁ e₂ h1 h2 he
    obtain ⟨G, hG, hE⟩ := H ![e₁, e₂] (by simpa [Fin.forall_fin_two, coord] using ⟨h1, h2⟩) ((hc _ _).1 he)
    exact ⟨G, hG, hE 0, hE 1⟩
  · intro H e he hne
    obtain ⟨G, hG, h0, h1⟩ := H (e 0) (e 1) (he 0) (he 1) ((hc _ _).2 hne)
    exact ⟨G, hG, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩

theorem coordGlue_iff_rectangle (S : Set (Fin 2 → Bool)) :
    CoordGlue S ↔ ∀ g : Fin 2 → Bool, g 0 ∈ coord 0 '' S → g 1 ∈ coord 1 '' S → g ∈ S := by
  rw [coordGlue_iff]
  constructor
  · rintro h g ⟨x, hx, hx0⟩ ⟨y, hy, hy1⟩
    obtain ⟨z, hz, h0, h1⟩ := h x hx y hy
    have : z = g := by
      funext i; fin_cases i
      · simp only [coord] at hx0; exact h0.trans hx0
      · simp only [coord] at hy1; exact h1.trans hy1
    exact this ▸ hz
  · intro h x hx y hy
    refine ⟨![x 0, y 1], h _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩, rfl, rfl⟩

/-! ### The non-product class `S = {00, 01, 10}` -/

namespace Examples.NonProduct

/-- Two Boolean constituents, not both `true`. -/
def S : Set (Fin 2 → Bool) := {g | ¬ (g 0 = true ∧ g 1 = true)}

theorem not_isolates_zero : ¬ Isolates S coord (fun _ => false) := by
  rintro ⟨i, hi⟩
  fin_cases i
  · have := congrFun (hi ![false, true] (by simp [S]) rfl) 1
    simp at this
  · have := congrFun (hi ![true, false] (by simp [S]) rfl) 0
    simp at this

theorem proper_windows_not_separate :
    ¬ Separates S (fun (U : {U : Set (Fin 2) // U ≠ Set.univ}) (g : Fin 2 → Bool) =>
      Form.Glue.Windows.JoinDependency.res (V := fun _ => Bool) U.1 g) := by
  rw [separates_iff_isolating]
  intro h
  obtain ⟨⟨U, hU⟩, hiso⟩ := h (fun _ => false) (by simp [S])
  obtain ⟨p, hp⟩ : ∃ p, p ∉ U := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hU (Set.eq_univ_of_forall hc)
  have hS : Function.update (fun _ : Fin 2 => false) p true ∈ S := by
    fin_cases p <;> simp [S]
  have hres : Form.Glue.Windows.JoinDependency.res (V := fun _ => Bool) U
      (Function.update (fun _ : Fin 2 => false) p true) =
      Form.Glue.Windows.JoinDependency.res (V := fun _ => Bool) U (fun _ => false) := by
    funext q
    simp only [Form.Glue.Windows.JoinDependency.res]
    rw [Function.update_of_ne]
    rintro rfl; exact hp q.2
  have := congrFun (hiso _ hS hres) p
  simp at this

theorem not_coordGlue : ¬ CoordGlue S := by
  rw [coordGlue_iff]
  intro h
  obtain ⟨z, hz, h0, h1⟩ := h ![true, false] (by simp [S]) ![false, true] (by simp [S])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact hz ⟨h0, h1⟩

end Examples.NonProduct

/-! ### The free product, the coupled law and a fixed coordinate -/

namespace Examples.Free

theorem coordGlue : CoordGlue Set.univ := by
  rw [coordGlue_iff]
  intro x _ y _
  exact ⟨![x 0, y 1], trivial, rfl, rfl⟩

end Examples.Free

namespace Examples.Coupled

theorem not_coordGlue : ¬ CoordGlue S := by
  rw [coordGlue_iff]
  intro h
  obtain ⟨z, hz, h0, h1⟩ := h (fun _ => true) rfl (fun _ => false) rfl
  simp only [S, Set.mem_ofPred_eq] at hz
  rw [hz, h1] at h0
  exact Bool.false_ne_true h0

end Examples.Coupled

namespace Examples.Pinned

/-- Constituent 0 is fixed `false`: `S = {00, 01}`. -/
def S : Set (Fin 2 → Bool) := {g | g 0 = false}

theorem coords_separate : Separates S coord := by
  rw [separates_iff_isolating]
  intro g hg
  refine ⟨1, fun g' hg' he => ?_⟩
  funext i
  fin_cases i
  · simp only [S, Set.mem_ofPred_eq] at hg hg'
    show g' 0 = g 0
    rw [hg, hg']
  · exact he

theorem coordGlue : CoordGlue S := by
  rw [coordGlue_iff]
  intro x hx y hy
  refine ⟨y, hy, ?_, rfl⟩
  simp only [S, Set.mem_ofPred_eq] at hx hy
  rw [hx, hy]

end Examples.Pinned

theorem coord_boundaries :
    (¬ Separates Set.univ coord ∧ CoordGlue Set.univ) ∧
      (¬ Separates Examples.NonProduct.S coord ∧ ¬ CoordGlue Examples.NonProduct.S) ∧
      (Separates Examples.Coupled.S coord ∧ ¬ CoordGlue Examples.Coupled.S) ∧
      (Separates Examples.Pinned.S coord ∧ CoordGlue Examples.Pinned.S) :=
  have h : ¬ Separates Examples.NonProduct.S coord := fun h =>
    Examples.NonProduct.not_isolates_zero ((separates_iff_isolating _ _).1 h _ (by simp [Examples.NonProduct.S]))
  ⟨⟨fun h' => h (separates_of_factor (Set.subset_univ _) id (fun _ => id) (fun _ _ _ => rfl) h'),
      Examples.Free.coordGlue⟩,
    ⟨h, Examples.NonProduct.not_coordGlue⟩,
    ⟨separates_of_factor subset_rfl (fun _ => 0) (fun _ => id) (fun _ _ _ => rfl) Examples.Coupled.separates,
      Examples.Coupled.not_coordGlue⟩,
    ⟨Examples.Pinned.coords_separate, Examples.Pinned.coordGlue⟩⟩

end Cascade.Organization.Views
