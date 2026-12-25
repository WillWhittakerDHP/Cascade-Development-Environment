import CascadeMemory.RankedRuns.Field.Basic

/-!
# Change modalities

For a predicate `chg` on explanations ('the explanation posits a change'), a ranking `κ` and a
law-only feasible set `L ⊇ Feasible κ`, five modalities:
(i) `lawPossible`: some law-feasible explanation changes;
(ii) `feasiblePossible`: some feasible explanation changes;
(iii) `feasibleNecessary`: every feasible explanation changes;
(iv) `bestPossible`: some best explanation changes;
(v) `bestNecessary`: every best explanation changes.

(iii) implies (v), (iv) implies (ii), and (ii) implies (i).  (iii) implies (iv) if something is feasible, and (v)
implies (iv) if something is best; when nothing is feasible, (iii) and (v) hold and (ii) and (iv) fail
(`vacuous_of_feasible_empty`).  By `exists_mem_best_iff`, (iii) holds iff (v) holds under every ranking with the same
feasible set; (ii) holds iff (iv) holds under some such ranking (`feasiblePossible_iff_exists_bestPossible`).
`Examples.ModalitySeparations` separates (i) from (ii), (ii) from (iv), (iv) from (v) and (v) from (iii).
-/

namespace Cascade.RankedRuns.Field

open Set

section Modalities

variable {E : Type*}

def lawPossible (L : Set E) (chg : E → Prop) : Prop := ∃ e ∈ L, chg e
def feasiblePossible (κ : E → ℕ∞) (chg : E → Prop) : Prop := ∃ e ∈ Feasible κ, chg e
def feasibleNecessary (κ : E → ℕ∞) (chg : E → Prop) : Prop := ∀ e ∈ Feasible κ, chg e
def bestPossible (κ : E → ℕ∞) (chg : E → Prop) : Prop := ∃ e ∈ Best κ, chg e
def bestNecessary (κ : E → ℕ∞) (chg : E → Prop) : Prop := ∀ e ∈ Best κ, chg e

variable {κ : E → ℕ∞} {chg : E → Prop}

theorem bestNecessary_of_feasibleNecessary (h : feasibleNecessary κ chg) :
    bestNecessary κ chg := fun e he => h e he.1

theorem bestPossible_of_feasibleNecessary (h : feasibleNecessary κ chg)
    (hne : (Feasible κ).Nonempty) : bestPossible κ chg := by
  obtain ⟨e, he⟩ := (best_nonempty_iff κ).2 hne
  exact ⟨e, he, h e he.1⟩

theorem bestPossible_of_bestNecessary (h : bestNecessary κ chg) (hne : (Best κ).Nonempty) :
    bestPossible κ chg := by
  obtain ⟨e, he⟩ := hne; exact ⟨e, he, h e he⟩

theorem feasiblePossible_of_bestPossible (h : bestPossible κ chg) : feasiblePossible κ chg := by
  obtain ⟨e, he, hc⟩ := h; exact ⟨e, he.1, hc⟩

theorem lawPossible_of_feasiblePossible {L : Set E} (hL : Feasible κ ⊆ L)
    (h : feasiblePossible κ chg) : lawPossible L chg := by
  obtain ⟨e, he, hc⟩ := h; exact ⟨e, hL he, hc⟩

theorem vacuous_of_feasible_empty (h : Feasible κ = ∅) :
    feasibleNecessary κ chg ∧ bestNecessary κ chg ∧ ¬ bestPossible κ chg ∧
      ¬ feasiblePossible κ chg := by
  have hb : Best κ = ∅ := subset_empty_iff.1 (h ▸ best_subset_feasible κ)
  refine ⟨fun e he => ?_, fun e he => ?_, fun ⟨e, he, _⟩ => ?_, fun ⟨e, he, _⟩ => ?_⟩
  · rw [h] at he; exact he.elim
  · rw [hb] at he; exact he.elim
  · rw [hb] at he; exact he.elim
  · rw [h] at he; exact he.elim

theorem feasiblePossible_iff_exists_bestPossible :
    feasiblePossible κ chg ↔
      ∃ θ : E → ℕ∞, Feasible θ = Feasible κ ∧ bestPossible θ chg := by
  simp only [feasiblePossible, bestPossible, ← exists_mem_best_iff (Feasible κ)]
  exact ⟨fun ⟨e, ⟨θ, hθ, he⟩, hc⟩ => ⟨θ, hθ, e, he, hc⟩, fun ⟨θ, hθ, e, he, hc⟩ => ⟨e, ⟨θ, hθ, he⟩, hc⟩⟩

end Modalities

/-! ## Separating witnesses on `Bool` -/

namespace Examples.ModalitySeparations

/-- The change predicate used by every witness. -/
def chg (b : Bool) : Prop := b = true

instance : DecidablePred chg := fun b => inferInstanceAs (Decidable (b = true))

theorem i_not_ii :
    lawPossible univ chg ∧ ¬ feasiblePossible (fun b => if b then ⊤ else 0) chg := by
  simp only [lawPossible, feasiblePossible, Feasible, mem_univ, mem_ofPred_eq, true_and]
  decide

theorem ii_not_iv :
    feasiblePossible (fun b => if b then 1 else 0) chg ∧
      ¬ bestPossible (fun b => if b then 1 else 0) chg := by
  simp only [feasiblePossible, bestPossible, Best, Feasible, mem_ofPred_eq]
  decide

theorem iv_not_v :
    bestPossible (fun _ => 0) chg ∧ ¬ bestNecessary (fun _ => 0) chg := by
  simp only [bestPossible, bestNecessary, Best, Feasible, mem_ofPred_eq]
  decide

theorem v_not_iii :
    bestNecessary (fun b => if b then 0 else 1) chg ∧
      ¬ feasibleNecessary (fun b => if b then 0 else 1) chg := by
  simp only [bestNecessary, feasibleNecessary, Best, Feasible, mem_ofPred_eq]
  decide

end Examples.ModalitySeparations

end Cascade.RankedRuns.Field
