import CascadeMemory.RankedRuns.Field.Basic

/-!
# Best explanations and best answers

The best explanations are the minimisers of the ranking iff some explanation is feasible or there is none at all
(`best_eq_minimisers_iff`). Once some explanation costs at most `C`, the values above `C` do not matter: two rankings
that agree except where both exceed `C` have the same best explanations (`best_congr_above`). The answers of the best
explanations are those of greatest `maxMarginal` that some explanation attains (`mem_image_maximisers_iff`), and
`maxMarginal` can be computed through a further question for any combination that distributes over suprema
(`maxMarginal_op_comp`). Sums differ: the
answer of the most probable explanation need not be the most probable answer (`most_probable_explanation_not_answer`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field

open Set

theorem best_eq_minimisers_iff {E : Type*} (κ : E → ℕ∞) :
    Best κ = {e | ∀ e', κ e ≤ κ e'} ↔ (Feasible κ).Nonempty ∨ IsEmpty E := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hF, ⟨e⟩⟩ := hn
    have ht : ∀ e, κ e = ⊤ := fun e => not_lt_top_iff.1 fun he => (hF ▸ he : e ∈ (∅ : Set E))
    have he : e ∈ Best κ := h ▸ fun e' => by rw [ht, ht]
    exact he.1.ne (ht e)
  · rintro (⟨f, hf⟩ | _)
    · exact ext fun e => ⟨And.right, fun h => ⟨(h f).trans_lt hf, h⟩⟩
    · exact Subsingleton.elim _ _

theorem best_congr_above {E : Type*} {κ κ' : E → ℕ∞} {C : ℕ∞} {f : E} (hf : κ f ≤ C)
    (h : ∀ e, κ e = κ' e ∨ C < κ e ∧ C < κ' e) : Best κ = Best κ' := by
  have hf' : κ' f ≤ C := (h f).elim (· ▸ hf) fun h => absurd hf h.1.not_ge
  have key {κ κ' : E → ℕ∞} (hf : κ f ≤ C) (h : ∀ e, κ e = κ' e ∨ C < κ e ∧ C < κ' e) : Best κ ⊆ Best κ' :=
    fun e ⟨ht, hm⟩ => by
      have he : κ e = κ' e := (h e).resolve_right fun h => ((hm f).trans hf).not_gt h.1
      refine ⟨show κ' e < ⊤ from he ▸ ht, fun g => ?_⟩
      rcases h g with h | h
      exacts [he ▸ h ▸ hm g, he ▸ ((hm f).trans hf).trans h.2.le]
  exact (key hf h).antisymm (key hf' fun e => (h e).imp Eq.symm And.symm)

section Marginals

variable {E α β L : Type*} [CompleteLattice L]

/-- The best score of an explanation giving answer `a`. With `L = ℕ∞ᵒᵈ` this is `projCost`; with scores in
`[0, 1]` it is the max-marginal of a probability. -/
def maxMarginal (κ : E → L) (q : E → α) (a : α) : L := ⨆ (e) (_ : q e = a), κ e

theorem mem_image_maximisers_iff {κ : E → L} {q : E → α} {a : α} :
    a ∈ q '' {e | ∀ e', κ e' ≤ κ e} ↔
      (∃ e, q e = a ∧ κ e = maxMarginal κ q a) ∧ ∀ b, maxMarginal κ q b ≤ maxMarginal κ q a := by
  have le (e : E) : κ e ≤ maxMarginal κ q (q e) := le_iSup₂ (f := fun e' (_ : q e' = q e) => κ e') e rfl
  constructor
  · rintro ⟨e, he, rfl⟩
    have hM (b : α) : maxMarginal κ q b ≤ κ e := iSup₂_le fun e' _ => he e'
    exact ⟨⟨e, rfl, (le e).antisymm (hM _)⟩, fun b => (hM b).trans (le e)⟩
  · rintro ⟨⟨e, rfl, he⟩, h⟩
    exact ⟨e, fun e' => ((le e').trans (h _)).trans he.ge, rfl⟩

theorem maxMarginal_op_comp (op : L → L → L) (hop : ∀ s y, op (sSup s) y = ⨆ x ∈ s, op x y)
    (κ : E → L) (ρ : β → L) (r : E → β) (q : E → α) (a : α) :
    maxMarginal (fun e => op (κ e) (ρ (r e))) q a =
      ⨆ b, op (maxMarginal κ (fun e => (q e, r e)) (a, b)) (ρ b) := by
  have h (b : β) : maxMarginal κ (fun e => (q e, r e)) (a, b) = sSup (κ '' {e | (q e, r e) = (a, b)}) := by
    rw [sSup_image]; rfl
  simp only [h, hop, iSup_image, mem_ofPred_eq, Prod.mk.injEq]
  apply le_antisymm
  · exact iSup₂_le fun e he => le_iSup_of_le (r e) (le_iSup₂_of_le e ⟨he, rfl⟩ le_rfl)
  · exact iSup_le fun b => iSup₂_le fun e he => le_iSup₂_of_le e he.1 (by simp [he.2])

end Marginals

theorem most_probable_explanation_not_answer :
    let p : Fin 3 → ℚ := ![2/5, 3/10, 3/10]
    let q : Fin 3 → Bool := ![true, false, false]
    ∑ e, p e = 1 ∧ (∀ e, e ≠ 0 → p e < p 0) ∧ q 0 = true ∧
      ∑ e with q e = true, p e < ∑ e with q e = false, p e := by
  decide +kernel

end Cascade.RankedRuns.Field
