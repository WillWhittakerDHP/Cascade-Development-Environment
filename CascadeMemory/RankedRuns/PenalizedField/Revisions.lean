import CascadeMemory.RankedRuns.PenalizedField.LeastRecord

/-!
# Revisions that are penalties

A revision is a penalty on the further question iff it lowers no cost and raises explanations with the same answer
to that question equally (`exists_penalty_iff`).  `SameRecord` need not decide the field after a revision that is not
such a penalty (`answer_revision_not_determined`).  Among penalties, `SameRecord` is the coarsest relation that is kept
by them and gives equal fields (`sameRecord_iff_stable`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.PenalizedField

open Set

variable {E Q B : Type*}

theorem exists_penalty_iff (κ κ' : E → ℕ∞) (r : E → B) :
    (∃ ρ : B → ℕ∞, κ' = κ + ρ ∘ r) ↔
      κ ≤ κ' ∧ ∀ e e', r e = r e' → κ' e + κ e' = κ' e' + κ e := by
  constructor
  · rintro ⟨ρ, rfl⟩
    refine ⟨fun e => le_self_add, fun e e' h => ?_⟩
    simp only [Pi.add_apply, Function.comp_apply, h]
    ac_rfl
  · rintro ⟨hle, h⟩
    refine ⟨fun b => ⨆ (e) (_ : r e = b ∧ κ e < ⊤), (κ' e - κ e), funext fun e => ?_⟩
    simp only [Pi.add_apply, Function.comp_apply]
    by_cases he : κ e = ⊤
    · rw [he, top_add]; exact top_le_iff.1 (he ▸ hle e)
    have key : ⨆ (e') (_ : r e' = r e ∧ κ e' < ⊤), (κ' e' - κ e') = κ' e - κ e := by
      refine le_antisymm (iSup₂_le fun e' h' => ?_) (le_iSup₂_of_le e ⟨rfl, lt_top_iff_ne_top.2 he⟩ le_rfl)
      have h1 := h e' e h'.1
      have h2 := h'.2
      have h3 := lt_top_iff_ne_top.2 he
      clear h' he
      generalize κ' e' = a at *
      generalize κ e' = b at *
      generalize κ' e = x at *
      generalize κ e = y at *
      enat_to_nat; omega
    rw [key, add_tsub_cancel_of_le (hle e)]

theorem answer_revision_not_determined : SameRecord c₁ c₂ ∧
    ∃ τ : Bool → ℕ∞, field (fun q b => c₁ q b + τ q) 0 ≠ field (fun q b => c₂ q b + τ q) 0 := by
  refine ⟨(field_eq_iff_sameRecord _ _).1 const_S_example, fun q => if q then 6 else 0, fun h => ?_⟩
  have := Set.ext_iff.1 h true
  simp only [field, c₁, c₂, mem_ofPred_eq, Pi.zero_apply] at this
  revert this; decide

theorem sameRecord_iff_stable (c c' : Q → B → ℕ∞) :
    SameRecord c c' ↔ ∃ R : (Q → B → ℕ∞) → (Q → B → ℕ∞) → Prop, R c c' ∧
      ∀ d d', R d d' → field d 0 = field d' 0 ∧
        ∀ ρ : B → ℕ∞, R (fun q b => d q b + ρ b) fun q b => d' q b + ρ b := by
  have add (d : Q → B → ℕ∞) (ρ σ : B → ℕ∞) : field (fun q b => d q b + ρ b) σ = field d (ρ + σ) := by
    simp [field, add_assoc]
  constructor
  · refine fun h => ⟨SameRecord, h, fun d d' h => ⟨field_eq_of_sameRecord h 0, fun ρ => ?_⟩⟩
    exact (field_eq_iff_sameRecord _ _).1 fun σ => by rw [add, add, field_eq_of_sameRecord h]
  · rintro ⟨R, hR, h⟩
    refine (field_eq_iff_sameRecord c c').1 fun ρ => ?_
    simpa [add] using (h _ _ ((h c c' hR).2 ρ)).1

end Cascade.RankedRuns.PenalizedField
