import CascadeMemory.Contact.Tilings.Density

/-!
# Laws that fix contact on the line without restating it

On sorted configurations of a dense order the gap pattern and contact determine each other
(`restates_sorted_gapPattern`), so the gap pattern is the coarsest observation that resolves contact there
(`Observation.restates_iff_coarsest`).  `WarrantsNontrivially` holds of a law that implies a claim on a family and is
not equivalent to it there.  Relative to the sorted configurations covering is equivalent to "contact is adjacency"
(`Sorted.covers_iff_contact_eq_adj`); relative to all configurations sortedness nontrivially warrants that tiles in
contact are adjacent (`sorted_warrantsNontrivially`, with the intervals `[0,1]`, `[2,3]`, `[4,5]` and the same listed
from right to left).
-/

set_option autoImplicit false

namespace Cascade.Contact.Tilings

open Set Cascade.Observation Density

theorem restates_sorted_gapPattern {α : Type} [LinearOrder α] [DenselyOrdered α] {n : ℕ} :
    Restates (GammaSorted α n) gapPattern fun c => Meets c.1 c.2 := by
  refine ⟨fun c hc c' hc' he => funext₂ fun i j => propext (?_ : Meets _ _ i j ↔ Meets _ _ i j),
    fun c hc c' hc' he => funext₂ fun i j => propext (and_congr_right fun h => ?_)⟩
  · rw [contact_iff_gapPattern c hc, contact_iff_gapPattern c' hc', he]
  rw [← Sorted.consecutive_meets_iff hc h, ← Sorted.consecutive_meets_iff hc' h]
  exact iff_of_eq (congrFun₂ he i j)

/-- Relative to the family `Γ`, the law `L` implies the claim `R` without being equivalent to it: some member satisfies
`L`, every such member satisfies `R`, and some member satisfies `R` and not `L`. -/
def WarrantsNontrivially {M : Type*} (Γ : Set M) (L R : M → Prop) : Prop :=
  (∃ m ∈ Γ, L m) ∧ (∀ m ∈ Γ, L m → R m) ∧ ∃ m ∈ Γ, R m ∧ ¬ L m

theorem sorted_warrantsNontrivially : WarrantsNontrivially (univ : Set (Config ℝ 2))
    (fun c => Sorted c.1 c.2) fun c => ∀ i j, Meets c.1 c.2 i j → Adj i j := by
  refine ⟨⟨(![0, 2, 4], ![1, 3, 5]), trivial, ?_, ?_, ?_⟩, fun c _ h i j => h.adj_of_meets,
    (![4, 2, 0], ![5, 3, 1]), trivial, ?_, fun h => ?_⟩
  · intro i; fin_cases i <;> norm_num
  · refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    fin_cases i <;> norm_num
  · intro i j h
    refine disjoint_left.mpr fun x hi hj => ?_
    fin_cases i <;> fin_cases j <;> simp at h hi hj <;> linarith
  · rintro i j ⟨x, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp [Adj] at hi hj ⊢ <;> linarith
  · have := h.mono (show (0 : Fin 3) ≤ 1 by decide)
    norm_num at this

end Cascade.Contact.Tilings
