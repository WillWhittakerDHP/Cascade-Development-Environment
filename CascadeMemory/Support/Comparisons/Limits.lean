import CascadeMemory.Support.Comparisons.Menus

/-!
# Limits of the results on comparison menus

That only `K₀` itself settles `K₀ ∈ U` (`settles_upper_mem_iff`) needs antisymmetry (`preorder_witness`) and the class
of all upper sets: under the boundary conditions `⊤ ∈ U`, `⊥ ∉ U` the extremes are settled by the empty menu
(`settles_proper_mem_iff`).  The finite whole-source comparisons `retEx` are those of `wholeSource srcEx`
(`coe_retEx`).
-/

namespace Cascade.Support.Comparisons.Limits

open Comparisons

/-! ## 1. Antisymmetry is needed in `settles_upper_mem_iff` -/

theorem settles_upper_mem_of_equiv {X : Type} [Preorder X] {K₀ K₁ : X}
    (h₁ : K₀ ≤ K₁) (h₂ : K₁ ≤ K₀) :
    Settles {U : Set X | IsUpperSet U} {K₁} (fun U => K₀ ∈ U) := by
  intro U hU V hV hA
  have := hA K₁ rfl
  apply propext
  exact ⟨fun h => hV h₂ (this.1 (hU h₁ h)), fun h => hU h₂ (this.2 (hV h₁ h))⟩

/-- A two-point preorder in which both points are equivalent. -/
def Chaotic : Type := Bool

instance : Preorder Chaotic := Preorder.lift (fun _ : Chaotic => ())

theorem preorder_witness :
    ∃ (K₀ : Chaotic) (M : Set Chaotic), K₀ ∉ M ∧
      Settles {U : Set Chaotic | IsUpperSet U} M (fun U => K₀ ∈ U) :=
  ⟨(true : Bool), {(false : Bool)}, by
    intro h; exact Bool.noConfusion (Set.mem_singleton_iff.1 h),
    settles_upper_mem_of_equiv (X := Chaotic) (le_refl ()) (le_refl ())⟩

/-! ## 2. Boundary conditions change which menus settle -/

/-- Rivals that warrant at the full comparison and fail at the empty one. -/
def Proper (X : Type) [PartialOrder X] [BoundedOrder X] : Set (Set X) :=
  {U | IsUpperSet U ∧ (⊤ : X) ∈ U ∧ (⊥ : X) ∉ U}

theorem settles_proper_mem_iff {X : Type} [PartialOrder X] [BoundedOrder X]
    (M : Set X) (K₀ : X) :
    Settles (Proper X) M (fun U => K₀ ∈ U) ↔ K₀ ∈ M ∨ K₀ = ⊤ ∨ K₀ = ⊥ := by
  constructor
  · intro H
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨hM, htop, hbot⟩ := hc
    have hA : Agree M {T | K₀ ≤ T} {T | K₀ < T} :=
      Agree.mono (M := {K | K ≠ K₀}) (M' := M)
        (fun K hK => show K ≠ K₀ from fun hKe => hM (hKe ▸ hK)) (witness_agree K₀)
    have h1 : {T | K₀ ≤ T} ∈ Proper X :=
      ⟨(witness_upper K₀).1, le_top, fun h => hbot (le_bot_iff.1 h)⟩
    have h2 : {T | K₀ < T} ∈ Proper X :=
      ⟨(witness_upper K₀).2, lt_top_iff_ne_top.2 htop, fun h => not_lt_bot h⟩
    have := H _ h1 _ h2 hA
    have hK : K₀ ∈ ({T | K₀ ≤ T} : Set X) := le_refl K₀
    have hK' : K₀ ∈ ({T | K₀ < T} : Set X) := cast this hK
    exact lt_irrefl _ hK'
  · rintro (hK | rfl | rfl)
    · exact settles_mem_of_mem hK
    · intro U hU V hV _
      exact propext (iff_of_true hU.2.1 hV.2.1)
    · intro U hU V hV _
      exact propext (iff_of_false hU.2.2 hV.2.2)

/-! ## 3. Bridges for the finite examples -/

theorem coe_retEx (T : Finset (Fin 2)) :
    ((retEx T : F3) : Set (Fin 3)) = wholeSource srcEx (T : Set (Fin 2)) := by
  ext c; simp [retEx, wholeSource]

theorem agree_image_iff {X Y : Type} (f : X → Y) {M : Set X} {U V : Set Y} :
    Agree (f '' M) U V ↔ Agree M (f ⁻¹' U) (f ⁻¹' V) := by
  constructor
  · intro h K hK; exact h (f K) ⟨K, hK, rfl⟩
  · rintro h _ ⟨K, hK, rfl⟩; exact h K hK

end Cascade.Support.Comparisons.Limits
