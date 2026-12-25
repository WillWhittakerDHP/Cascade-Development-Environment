import CascadeMemory.RankedRuns.Field.SharedFaults

/-!
# Best explanations under a monotone price

When violating more reports never costs less, for every best explanation there is a parsimonious best one that violates
only reports it violates (`exists_minimal_best`), but a best explanation need not be parsimonious itself. Under
positive additive prices it is (`Parsimony.minimal_of_mem_best`); under a price per source a violated copy costs
nothing extra, so an explanation that violates it as well can tie (`copy_ties`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field.Parsimony

variable {H J : Type*}

theorem exists_minimal_best {F : Set H} {V : H → Finset J} {κ : H → ℕ∞} (hF : Feasible κ = F)
    (hκ : ∀ h ∈ F, ∀ h' ∈ F, V h' ⊆ V h → κ h' ≤ κ h) {h : H} (hb : h ∈ Best κ) :
    ∃ h' ∈ Best κ, V h' ⊆ V h ∧ MinimalFor (· ∈ F) V h' := by
  have hh : h ∈ F := hF ▸ hb.1
  obtain ⟨S, hS, hm⟩ := exists_minimal_le_of_wellFoundedLT (fun S => ∃ k ∈ F, V k = S) (V h) ⟨h, hh, rfl⟩
  obtain ⟨⟨k, hk, rfl⟩, hmin⟩ := hm
  exact ⟨k, ⟨hF ▸ hk, fun x => (hκ h hh k hk hS).trans (hb.2 x)⟩, hS, hk, fun x hx hs =>
    hmin ⟨x, hx, rfl⟩ hs⟩

theorem copy_ties {w : ℕ∞} (hw : w ≠ ⊤) :
    let V : Bool → Finset (Fin 2) := fun h => if h then {0, 1} else {0}
    Best (fun h => DropCost.copyCost (fun _ => ()) (fun _ => w) (V h)) = Set.univ ∧
      ¬ MinimalFor (· ∈ Set.univ) V true := by
  refine ⟨Set.eq_univ_of_forall fun h => ⟨?_, fun k => ?_⟩,
    fun h => absurd (h.2 (j := false) trivial (by decide)) (by decide)⟩
  · cases h <;> simp [Feasible, DropCost.copyCost, hw.lt_top]
  · cases h <;> cases k <;> simp [DropCost.copyCost]

end Cascade.RankedRuns.Field.Parsimony
