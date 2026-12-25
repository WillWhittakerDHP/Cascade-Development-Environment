import CascadeMemory.Inquiry.WarrantedDates.Limits

/-!
# Convexity over the dates at which a regime occurs

A claim scoped to a regime `R` is the condition `R h t → C h t`, and the block equivalence `Limits.blocks_iff_unions`
holds for it.  Measuring gaps only over the dates at which the regime occurs in the family loses the equivalence,
because that set of dates grows with the family (`regimeGapFree_not_union`); it is kept when every block has the same
regime dates (`regimeGapFree_blocks_iff_unions`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.WarrantedDates

variable {Η T : Type*}

/-- Dates at which the regime holds in some history of `G`. -/
def regimeDates (G : Set Η) (R : Η → T → Prop) : Set T := {t | ∃ h ∈ G, R h t}

/-- The scoped claim is warranted at every regime date of `G` lying between two regime dates of `G`
at which it is warranted. -/
def RegimeGapFree [Preorder T] (G : Set Η) (R C : Η → T → Prop) : Prop :=
  ∀ a ∈ regimeDates G R, ∀ b ∈ regimeDates G R, ∀ t ∈ regimeDates G R, a ≤ t → t ≤ b →
    a ∈ warranted G (fun h t => R h t → C h t) → b ∈ warranted G (fun h t => R h t → C h t) →
      t ∈ warranted G (fun h t => R h t → C h t)

theorem regimeGapFree_blocks_iff_unions [Preorder T] {ι : Type*} (B : ι → Set Η)
    (R C : Η → T → Prop) (D : Set T) (hD : ∀ i, regimeDates (B i) R = D) :
    (∀ i, RegimeGapFree (B i) R C) ↔ ∀ J : Set ι, RegimeGapFree (⋃ i ∈ J, B i) R C := by
  constructor
  · intro hB J a ha b hb t ht hat htb haw hbw h hh
    have mem : ∀ {s}, s ∈ regimeDates (⋃ i ∈ J, B i) R → s ∈ D := by
      rintro s ⟨k, hk, hR⟩
      simp only [Set.mem_iUnion] at hk
      obtain ⟨j, -, hk⟩ := hk
      exact hD j ▸ ⟨k, hk, hR⟩
    simp only [Set.mem_iUnion] at hh
    obtain ⟨i, hi, hh⟩ := hh
    have hsub : B i ⊆ ⋃ i ∈ J, B i := Set.subset_biUnion_of_mem hi
    exact hB i a (hD i ▸ mem ha) b (hD i ▸ mem hb) t (hD i ▸ mem ht) hat htb
      (warranted_anti hsub _ haw) (warranted_anti hsub _ hbw) h hh
  · intro H i
    simpa using H {i}

theorem regimeGapFree_not_union :
    let R : Bool → Fin 3 → Prop := fun h t => (t = 1) ↔ h = false
    let C : Bool → Fin 3 → Prop := fun h _ => h = true
    (∀ h, RegimeGapFree {h} R C) ∧ ¬ RegimeGapFree Set.univ R C := by
  intro R C
  refine ⟨fun h a ha b _ t _ _ _ haw _ => ?_, fun H => ?_⟩
  · obtain ⟨_, rfl, ha⟩ := ha
    rintro _ rfl _
    exact haw _ rfl ha
  · have := H 0 ⟨true, trivial, by simp [R]⟩ 2 ⟨true, trivial, by simp [R]⟩ 1
      ⟨false, trivial, by simp [R]⟩ (by decide) (by decide)
      (fun h _ hR => by cases h <;> simp_all [R, C]) (fun h _ hR => by cases h <;> simp_all [R, C])
      false trivial (by simp [R])
    simp [C] at this

end Cascade.Inquiry.WarrantedDates
