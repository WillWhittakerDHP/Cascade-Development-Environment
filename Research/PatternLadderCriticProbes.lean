import Mathlib
import Research.PatternLadder
import Research.PatternLadderSeparations

/-! Critic probes for akn89d8z: rung inclusions the card's ladder wording presupposes,
the r = 0 degenerate case, and that the empty description is admitted. -/

namespace Research.PatternLadder.CriticProbes

open Finset Research.PatternLadder

variable {F : Type} [Fintype F] [DecidableEq F]
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Support determines the down-closure (C finer than B). -/
theorem supp_eq_down_eq (t : X → Finset F) (u : Y → Finset F) (h : supp t = supp u) :
    down (supp t) = down (supp u) := by rw [h]

/-- Down-closure determines the union of patterns (B finer than A). -/
theorem down_eq_union_eq (t : X → Finset F) (u : Y → Finset F)
    (h : down (supp t) = down (supp u)) : univ.biUnion t = univ.biUnion u := by
  rw [← marginals_iff]
  intro f
  have := (conj_iff_down t u).2 h {f}
  simpa using this

/-- Clipped counts at any r ≥ 1 determine support (D finer than C). -/
theorem clipped_supp (r : ℕ) (hr : 1 ≤ r) (t : X → Finset F) (u : Y → Finset F)
    (h : ∀ T, min (mult t T) r = min (mult u T) r) : supp t = supp u := by
  ext T
  have hT := h T
  have key : ∀ {Z : Type} [Fintype Z] (v : Z → Finset F), T ∈ supp v ↔ 1 ≤ mult v T := by
    intro Z _ v
    rw [mem_supp, mult, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne,
      ← nonempty_iff_ne_empty]
    simp [Finset.Nonempty]
  rw [key, key]
  omega

/-- At r = 0 the threshold rung is vacuous: every two descriptions agree. -/
theorem clipped_zero (t : X → Finset F) (u : Y → Finset F) :
    ∀ T, min (mult t T) 0 = min (mult u T) 0 := by intro T; simp

/-- Image-size form of the minimality statement. -/
theorem complete_C_invariant_range {β : Type}
    (ι : ∀ (X : Type) [Fintype X], (X → Finset F) → β)
    (hι : ∀ (X Y : Type) [Fintype X] [Fintype Y] (t : X → Finset F) (u : Y → Finset F),
      ι X t = ι Y u → CEquiv t u) :
    2 ^ 2 ^ Fintype.card F ≤
      Nat.card (Set.range fun S : Finset (Finset F) => ι S Subtype.val) := by
  classical
  have hinj : Function.Injective (fun S : Finset (Finset F) => ι S (Subtype.val)) := by
    intro S S' h
    have := (bool_iff_supp _ _).1 (hι _ _ _ _ h)
    simpa [supp] using this
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_finset,
    Fintype.card_finset]

end Research.PatternLadder.CriticProbes
