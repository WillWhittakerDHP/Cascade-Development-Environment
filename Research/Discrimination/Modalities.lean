import Research.Discrimination.Fields

/-!
# Change modalities (B028 §B)

For a predicate `chg` on explanations ('the explanation posits a change'), a ranking `κ` and a
law-only feasible set `L ⊇ Feasible κ`, five modalities:
(i) `lawPossible`: some law-feasible explanation changes;
(ii) `feasiblePossible`: some feasible explanation changes;
(iii) `feasibleNecessary`: every feasible explanation changes;
(iv) `bestPossible`: some best explanation changes;
(v) `bestNecessary`: every best explanation changes.
-/

namespace B028.Discrimination

open Set

section Modalities

variable {E : Type*}

def lawPossible (L : Set E) (chg : E → Prop) : Prop := ∃ e ∈ L, chg e
def feasiblePossible (κ : E → ℕ∞) (chg : E → Prop) : Prop := ∃ e ∈ Feasible κ, chg e
def feasibleNecessary (κ : E → ℕ∞) (chg : E → Prop) : Prop := ∀ e ∈ Feasible κ, chg e
def bestPossible (κ : E → ℕ∞) (chg : E → Prop) : Prop := ∃ e ∈ Best κ, chg e
def bestNecessary (κ : E → ℕ∞) (chg : E → Prop) : Prop := ∀ e ∈ Best κ, chg e

variable {κ : E → ℕ∞} {chg : E → Prop}

/-- (iii) → (v), with no nonemptiness hypothesis. -/
theorem bestNecessary_of_feasibleNecessary (h : feasibleNecessary κ chg) :
    bestNecessary κ chg := fun e he => h e he.1

/-- (iii) ∧ something feasible → (iv). -/
theorem bestPossible_of_feasibleNecessary (h : feasibleNecessary κ chg)
    (hne : (Feasible κ).Nonempty) : bestPossible κ chg := by
  obtain ⟨e, he⟩ := (best_nonempty_iff κ).2 hne
  exact ⟨e, he, h e he.1⟩

/-- (v) ∧ something best → (iv). -/
theorem bestPossible_of_bestNecessary (h : bestNecessary κ chg) (hne : (Best κ).Nonempty) :
    bestPossible κ chg := by
  obtain ⟨e, he⟩ := hne; exact ⟨e, he, h e he⟩

/-- (iv) → (ii). -/
theorem feasiblePossible_of_bestPossible (h : bestPossible κ chg) : feasiblePossible κ chg := by
  obtain ⟨e, he, hc⟩ := h; exact ⟨e, he.1, hc⟩

/-- (ii) → (i), for any law-only feasible set containing `Feasible κ`. -/
theorem lawPossible_of_feasiblePossible {L : Set E} (hL : Feasible κ ⊆ L)
    (h : feasiblePossible κ chg) : lawPossible L chg := by
  obtain ⟨e, he, hc⟩ := h; exact ⟨e, hL he, hc⟩

/-- When nothing is feasible, (iii) and (v) hold vacuously while (iv) and (ii) fail. -/
theorem vacuous_of_feasible_empty (h : Feasible κ = ∅) :
    feasibleNecessary κ chg ∧ bestNecessary κ chg ∧ ¬ bestPossible κ chg ∧
      ¬ feasiblePossible κ chg := by
  have hb : Best κ = ∅ := subset_empty_iff.1 (h ▸ best_subset_feasible κ)
  refine ⟨fun e he => ?_, fun e he => ?_, fun ⟨e, he, _⟩ => ?_, fun ⟨e, he, _⟩ => ?_⟩
  · rw [h] at he; exact he.elim
  · rw [hb] at he; exact he.elim
  · rw [hb] at he; exact he.elim
  · rw [h] at he; exact he.elim

/-- With A5: (iii) is exactly (v) holding under every ranking with the same feasible set. -/
theorem feasibleNecessary_iff_forall_bestNecessary :
    feasibleNecessary κ chg ↔
      ∀ θ : E → ℕ∞, Feasible θ = Feasible κ → bestNecessary θ chg :=
  (forall_best_iff (Feasible κ) chg).symm

/-- Dually, (ii) is exactly (iv) holding under some ranking with the same feasible set. -/
theorem feasiblePossible_iff_exists_bestPossible :
    feasiblePossible κ chg ↔
      ∃ θ : E → ℕ∞, Feasible θ = Feasible κ ∧ bestPossible θ chg := by
  constructor
  · rintro ⟨e, he, hc⟩
    exact ⟨pick (Feasible κ) e, feasible_pick he, e, mem_best_pick _ e, hc⟩
  · rintro ⟨θ, hθ, e, he, hc⟩; exact ⟨e, hθ ▸ he.1, hc⟩

end Modalities

/-! ## Separating witnesses on `Bool` (`chg b := b = true`) -/

namespace ModalityWitness

/-- The change predicate used by every witness. -/
def chg (b : Bool) : Prop := b = true

instance : DecidablePred chg := fun b => inferInstanceAs (Decidable (b = true))

/-- (i) without (ii): the changing explanation is law-possible but infinitely costly. -/
theorem i_not_ii :
    lawPossible univ chg ∧ ¬ feasiblePossible (fun b => if b then ⊤ else 0) chg := by
  simp only [lawPossible, feasiblePossible, Feasible, mem_univ, mem_ofPred_eq, true_and]
  decide

/-- (ii) without (iv): the changing explanation is feasible but strictly dearer. -/
theorem ii_not_iv :
    feasiblePossible (fun b => if b then 1 else 0) chg ∧
      ¬ bestPossible (fun b => if b then 1 else 0) chg := by
  simp only [feasiblePossible, bestPossible, Best, Feasible, mem_ofPred_eq]
  decide

/-- (iv) without (v): a tie between a changing and a non-changing best explanation. -/
theorem iv_not_v :
    bestPossible (fun _ => 0) chg ∧ ¬ bestNecessary (fun _ => 0) chg := by
  simp only [bestPossible, bestNecessary, Best, Feasible, mem_ofPred_eq]
  decide

/-- (v) without (iii): the only best explanation changes, a dearer feasible one does not. -/
theorem v_not_iii :
    bestNecessary (fun b => if b then 0 else 1) chg ∧
      ¬ feasibleNecessary (fun b => if b then 0 else 1) chg := by
  simp only [bestNecessary, feasibleNecessary, Best, Feasible, mem_ofPred_eq]
  decide

/-- (v) without (iv), and (iii) vacuously: nothing feasible. -/
theorem allTop :
    feasibleNecessary (fun _ : Bool => ⊤) chg ∧ bestNecessary (fun _ : Bool => ⊤) chg ∧
      ¬ bestPossible (fun _ : Bool => ⊤) chg := by
  have h : Feasible (fun _ : Bool => (⊤ : ℕ∞)) = ∅ := by ext b; simp [Feasible]
  obtain ⟨h1, h2, h3, -⟩ := vacuous_of_feasible_empty (chg := chg) h
  exact ⟨h1, h2, h3⟩

end ModalityWitness

end B028.Discrimination
