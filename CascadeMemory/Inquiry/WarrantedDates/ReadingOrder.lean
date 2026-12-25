import CascadeMemory.Inquiry.WarrantedDates.Warranted

/-!
# Comparing readings, now or later

A reading settles a question at a history exactly when the question or its negation is warranted on the history's
observation cell (`mem_resolvedBy_iff_warranted`).  The comparison of readings by the histories they settle extends to
readings taken at different stages, where the compatible family has shrunk and the question may have changed.

* One question asked at both stages: the exact conditions for the later or for the earlier reading to be at least as
  good for every question (`later_reading_dominates_iff`, `earlier_reading_dominates_iff`).  The earlier reading must
  also tell every history that remains from those that have been removed.
* One reading used at both stages: whatever settles the first question settles the second exactly when, on the later
  family, the first answer determines the second (`settling_carries_over_iff`).
* Both change: a sufficient condition for the later reading (`resolvedBy_inter_subset`).

The order is partial (`resolvedBy_incomparable`).  For a finite family, a verdict that is neither warranted nor failing
in every history is compatible with every failure probability strictly between `0` and `1`
(`failure_weights_eq_Ioo`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.WarrantedDates

variable {Η T α β : Type*}

theorem mem_resolvedBy_iff_warranted (H : Set Η) (O : Η → α) (C : Η → T → Prop) (t : T) (h : Η) :
    h ∈ resolvedBy H O (C · t) ↔ h ∈ H ∧
      (t ∈ warranted (H ∩ O ⁻¹' {O h}) C ∨ t ∈ warranted (H ∩ O ⁻¹' {O h}) fun k s => ¬ C k s) := by
  refine and_congr_right fun hh => ⟨fun hr => ?_, ?_⟩
  · by_cases hC : C h t
    · exact Or.inl fun k hk => (hr k hk.1 hk.2).2 hC
    · exact Or.inr fun k hk hk' => hC ((hr k hk.1 hk.2).1 hk')
  · rintro (hw | hw) k hk he
    · exact iff_of_true (hw k ⟨hk, he⟩) (hw h ⟨hh, rfl⟩)
    · exact iff_of_false (hw k ⟨hk, he⟩) (hw h ⟨hh, rfl⟩)

/-! ## Readings at two stages

`H₁` is the family at the earlier stage and `H₂ ⊆ H₁` the family at the later one. -/

theorem resolvedBy_inter_subset {H₁ H₂ : Set Η} (hH : H₂ ⊆ H₁) {O₁ : Η → α} {O₂ : Η → β}
    {Q₁ Q₂ : Η → Prop} (hO : ∀ h ∈ H₂, ∀ k ∈ H₂, O₂ k = O₂ h → O₁ k = O₁ h)
    (hQ : ∀ h ∈ H₂, ∀ k ∈ H₂, (Q₁ k ↔ Q₁ h) → (Q₂ k ↔ Q₂ h)) :
    resolvedBy H₁ O₁ Q₁ ∩ H₂ ⊆ resolvedBy H₂ O₂ Q₂ :=
  fun h ⟨hr, hh⟩ => ⟨hh, fun k hk he => hQ h hh k hk (hr.2 k (hH hk) (hO h hh k hk he))⟩

theorem later_reading_dominates_iff {H₁ H₂ : Set Η} (hH : H₂ ⊆ H₁) (O₁ : Η → α) (O₂ : Η → β) :
    (∀ Q : Η → Prop, resolvedBy H₁ O₁ Q ∩ H₂ ⊆ resolvedBy H₂ O₂ Q) ↔
      ∀ h ∈ H₂, ∀ k ∈ H₂, O₂ k = O₂ h → O₁ k = O₁ h := by
  refine ⟨fun H h hh k hk he => ?_, fun hO Q => resolvedBy_inter_subset hH hO fun _ _ _ _ => id⟩
  exact ((H (O₁ · = O₁ h) ⟨⟨hH hh, fun k _ he => by simp [he]⟩, hh⟩).2 k hk he).2 rfl

theorem earlier_reading_dominates_iff {H₁ H₂ : Set Η} (hH : H₂ ⊆ H₁) (O₁ : Η → α) (O₂ : Η → β) :
    (∀ Q : Η → Prop, resolvedBy H₂ O₂ Q ⊆ resolvedBy H₁ O₁ Q) ↔
      ∀ h ∈ H₂, ∀ k ∈ H₁, O₁ k = O₁ h → k ∈ H₂ ∧ O₂ k = O₂ h := by
  constructor
  · intro H h hh k hk he
    exact ((H (fun k => k ∈ H₂ ∧ O₂ k = O₂ h)
      ⟨hh, fun k hk he => iff_of_true ⟨hk, he⟩ ⟨hh, rfl⟩⟩).2 k hk he).2 ⟨hh, rfl⟩
  · rintro hO Q h ⟨hh, hr⟩
    exact ⟨hH hh, fun k hk he => hr k (hO h hh k hk he).1 (hO h hh k hk he).2⟩

theorem settling_carries_over_iff {H₁ H₂ : Set Η} (hH : H₂ ⊆ H₁) (Q₁ Q₂ : Η → Prop) :
    (∀ O : Η → Prop, resolvedBy H₁ O Q₁ ∩ H₂ ⊆ resolvedBy H₂ O Q₂) ↔
      ∀ h ∈ H₂, ∀ k ∈ H₂, (Q₁ k ↔ Q₁ h) → (Q₂ k ↔ Q₂ h) := by
  refine ⟨fun H h hh k hk he => ?_, fun hQ O => resolvedBy_inter_subset hH (fun _ _ _ _ => id) hQ⟩
  exact (H Q₁ ⟨⟨hH hh, fun k _ he => iff_of_eq he⟩, hh⟩).2 k hk (propext he)

/-! ## Incomparable readings and failure probabilities -/

theorem resolvedBy_incomparable :
    let Q : Fin 4 → Prop := fun h => h < 2
    resolvedBy Set.univ (fun h : Fin 4 => decide (h = 0)) Q = {0} ∧
      resolvedBy Set.univ (fun h : Fin 4 => decide (h = 3)) Q = {3} := by
  constructor <;> ext h <;> simp only [resolvedBy, Set.mem_univ, true_and, true_implies,
    Set.mem_setOf_eq, Set.mem_singleton_iff] <;> revert h <;> decide

open Classical Finset in
theorem failure_weights_eq_Ioo (H : Finset Η) (C : Η → T → Prop) {t : T}
    (hno : t ∉ warranted (H : Set Η) C) (hyes : ∃ h ∈ H, C h t) :
    {p : ℝ | ∃ w : Η → ℝ, (∀ h ∈ H, 0 < w h) ∧ ∑ h ∈ H, w h = 1 ∧
      ∑ h ∈ H with ¬ C h t, w h = p} = Set.Ioo 0 1 := by
  have hF : (H.filter fun h => ¬ C h t).Nonempty := by
    by_contra he
    exact hno fun h hh => by_contra fun hC => he ⟨h, Finset.mem_filter.2 ⟨hh, hC⟩⟩
  have hG : (H.filter fun h => C h t).Nonempty :=
    hyes.imp fun h hh => Finset.mem_filter.2 hh
  ext p
  constructor
  · rintro ⟨w, hw, h1, rfl⟩
    have hs := Finset.sum_filter_add_sum_filter_not H (fun h => C h t) w
    have h2 := Finset.sum_pos (fun h hh => hw h (Finset.mem_filter.1 hh).1) hF
    have h3 := Finset.sum_pos (fun h hh => hw h (Finset.mem_filter.1 hh).1) hG
    exact ⟨h2, by linarith⟩
  · rintro ⟨h0, h1⟩
    have cF : (0 : ℝ) < #(H.filter fun h => ¬ C h t) := by exact_mod_cast hF.card_pos
    have cG : (0 : ℝ) < #(H.filter fun h => C h t) := by exact_mod_cast hG.card_pos
    let w : Η → ℝ := fun h => if C h t then (1 - p) / #(H.filter fun h => C h t)
      else p / #(H.filter fun h => ¬ C h t)
    have sF : ∑ h ∈ H with ¬ C h t, w h = p := by
      rw [Finset.sum_congr rfl fun h hh => if_neg (Finset.mem_filter.1 hh).2, Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel₀ _ cF.ne']
    have sG : ∑ h ∈ H with C h t, w h = 1 - p := by
      rw [Finset.sum_congr rfl fun h hh => if_pos (Finset.mem_filter.1 hh).2, Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel₀ _ cG.ne']
    refine ⟨w, fun h _ => ?_, ?_, sF⟩
    · by_cases hC : C h t
      · simp only [w, if_pos hC]; exact div_pos (by linarith) cG
      · simp only [w, if_neg hC]; exact div_pos h0 cF
    · rw [← Finset.sum_filter_add_sum_filter_not H (fun h => C h t) w, sF, sG]; ring

end Cascade.Inquiry.WarrantedDates
