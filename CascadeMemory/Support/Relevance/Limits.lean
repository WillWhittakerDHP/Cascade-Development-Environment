import CascadeMemory.Support.Relevance.SingleFlip

/-!
# Limits of the flips and of gates on the coordinates

* The finite determining set in `flip_least_of_finite` is needed: "eventually true" has no flip and is not constant
  (`infinite_relevant_fails`).  It has no minimal determining set (`ev_no_minDet`), and determination can be lost along
  a descending chain: each tail of the coordinates determines it, and their intersection, which is empty, does not
  (`ev_tails`).
* For the box of `SingleFlip.Examples.OrBox`, the gate `{0}` accepts `(true, false)`, which the gate of the flips
  refuses (`OrBox.gate0_accepts_departure`).  No coordinate matters while the others stay
  within their contracts (`OrBox.no_relK`), and the empty gate is unsound (`OrBox.empty_gate_unsound`).
* Whether some reading within the contracts has the same value as a given reading is not determined by the set of
  coordinates where the given reading leaves its contract (`departure_set_insufficient`).
-/

namespace Cascade.Support.Relevance.Limits
open SingleFlip
open Relevance (Within GateSound Flip Determines)

/-! ## The finite determining set is needed -/

/-- Eventually true: no single flip changes it, yet it is not constant. -/
def ev : (ℕ → Bool) → Prop := fun σ => ∃ n, ∀ m, n ≤ m → σ m = true

theorem ev_not_relevant (i : ℕ) : ¬ Flip Set.univ ev i := by
  rintro ⟨σ, -, σ', -, hag, hne⟩
  apply hne
  have key : ∀ τ τ' : ℕ → Bool, (∀ j, j ≠ i → τ j = τ' j) → ev τ → ev τ' := by
    rintro τ τ' h ⟨n, hn⟩
    refine ⟨max n (i + 1), fun m hm => ?_⟩
    rw [← h m (by omega)]
    exact hn m (by omega)
  exact propext ⟨key σ σ' hag, key σ' σ (fun j hj => (hag j hj).symm)⟩

theorem infinite_relevant_fails :
    (∀ i, ¬ Flip Set.univ ev i) ∧ ¬ Determines Set.univ ev {i | Flip Set.univ ev i} := by
  refine ⟨ev_not_relevant, fun h => ?_⟩
  have e := h (fun _ => true) trivial (fun _ => false) trivial
    (fun j hj => absurd hj (ev_not_relevant j))
  have h1 : ev (fun _ => true) := ⟨0, fun _ _ => rfl⟩
  rw [e] at h1
  obtain ⟨n, hn⟩ := h1
  exact absurd (hn n le_rfl) (by simp)

theorem ev_no_minDet : ¬ ∃ S, MinDet Set.univ ev S := fun ⟨_, hS⟩ =>
  infinite_relevant_fails.2 (graft_minDet_eq_flip graftClosed_univ hS ▸ hS.1)

theorem ev_tails :
    (∀ N, Determines Set.univ ev {n | N ≤ n}) ∧ ¬ Determines Set.univ ev (⋂ N, {n | N ≤ n}) := by
  refine ⟨fun N x _ y _ h => propext ?_, fun h => infinite_relevant_fails.2 (h.mono fun i hi => ?_)⟩
  · have key {x y : ℕ → Bool} (h : ∀ n, N ≤ n → x n = y n) : ev x → ev y := fun ⟨K, hK⟩ =>
      ⟨max N K, fun n hn => h n (by omega) ▸ hK n (by omega)⟩
    exact ⟨key h, key fun n hn => (h n hn).symm⟩
  · exact absurd (Set.mem_iInter.1 hi (i + 1)) (by simp)

/-! ## Per-coordinate gates for the `T1 ∨ T2` box -/

namespace OrBox
open Examples.OrBox

theorem gate0_accepts_departure : (∀ i ∈ ({0} : Set (Fin 2)), K i (![true, false] i)) ∧
    ¬ (∀ i ∈ {i | Flip Set.univ Relevance.Examples.Disjunction.ff i}, K i (![true, false] i)) := by
  refine ⟨fun i hi => by simp at hi; subst hi; rfl, fun h => ?_⟩
  have := h 1 (Relevance.Examples.Disjunction.flip_both 1)
  simp [K] at this

/-- Single-flip sensitivity relative to the contracts: the other coordinates range within the box. -/
def RelK (g : (Fin 2 → Bool) → Bool) (Kb : Fin 2 → Bool → Prop) (i : Fin 2) : Prop :=
  ∃ σ σ' : Fin 2 → Bool, (∀ j, j ≠ i → σ j = σ' j) ∧ (∀ j, j ≠ i → Kb j (σ j)) ∧ g σ ≠ g σ'

theorem no_relK (i : Fin 2) : ¬ RelK Relevance.Examples.Disjunction.ff K i := by
  rintro ⟨σ, σ', hag, hK, hne⟩
  fin_cases i
  · have a : σ 1 = «true» := hK 1 (by decide)
    have b : σ' 1 = «true» := (hag 1 (by decide)) ▸ a
    exact hne (by simp [Relevance.Examples.Disjunction.ff, a, b])
  · have a : σ 0 = «true» := hK 0 (by decide)
    have b : σ' 0 = «true» := (hag 0 (by decide)) ▸ a
    exact hne (by simp [Relevance.Examples.Disjunction.ff, a, b])

theorem empty_gate_unsound : ¬ GateSound Relevance.Examples.Disjunction.ff ∅ K := by
  intro h
  have := (faithful_iff _).1 (h ![false, false] (fun _ hi => absurd hi (Set.notMem_empty _)))
  simp [Relevance.Examples.Disjunction.ff] at this

end OrBox

/-! ## Faithfulness is not a function of the departure set -/

def K3 : Unit → Fin 3 → Prop := fun _ b => b = 1
def f3 : (Unit → Fin 3) → Bool := fun σ => decide (σ () ≠ 0)

theorem departure_set_insufficient :
    (∀ i, K3 i ((fun _ => (2 : Fin 3)) i) ↔ K3 i ((fun _ => (0 : Fin 3)) i)) ∧
    (∃ τ, Within K3 τ ∧ f3 τ = f3 (fun _ => 2)) ∧
    ¬ (∃ τ, Within K3 τ ∧ f3 τ = f3 (fun _ => 0)) := by
  refine ⟨fun _ => by simp [K3], ⟨fun _ => 1, fun _ => rfl, by decide⟩, ?_⟩
  rintro ⟨τ, hτ, he⟩
  have : τ () = 1 := hτ ()
  simp [f3, this] at he

end Cascade.Support.Relevance.Limits
