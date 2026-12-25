import CascadeMemory.ChoiceSystem.Simulation.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.WellQuasiOrder

/-!
# The remaining horizon

`horizon M s` is the last horizon that `s` survives: `⊥` when `s` is not admitted, `⊤` when it survives
them all.  The horizon preorder compares these values (`hle_iff_horizon_le`), so it is a well-quasi-order
(`wellQuasiOrdered_hle`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor

variable {S C : Type} (M : ChoiceSys S C)

/-- The supremum of the horizons that `s` survives. -/
noncomputable def horizon (s : S) : WithBot ℕ∞ := ⨆ n : {n // s ∈ iter M n}, ((n : ℕ) : WithBot ℕ∞)

theorem mem_iter_iff_le_horizon (s : S) (n : ℕ) : s ∈ iter M n ↔ (n : WithBot ℕ∞) ≤ horizon M s := by
  refine ⟨fun h => le_iSup (fun n : {n // s ∈ iter M n} => ((n : ℕ) : WithBot ℕ∞)) ⟨n, h⟩,
    fun h => ?_⟩
  by_contra hn
  have hlt : ∀ k : {k // s ∈ iter M k}, (k : ℕ) < n := fun k =>
    lt_of_not_ge fun hk => hn (iter_antitone M hk k.2)
  refine absurd h (not_le.2 ?_)
  obtain _ | n := n
  · have : IsEmpty {k // s ∈ iter M k} := ⟨fun k => (Nat.not_lt_zero _ (hlt k))⟩
    rw [horizon, iSup_of_empty]
    exact WithBot.bot_lt_coe _
  · exact (iSup_le fun k => Nat.cast_le.2 (Nat.le_of_lt_succ (hlt k))).trans_lt
      (Nat.cast_lt.2 n.lt_succ_self)

theorem hle_iff_horizon_le (x y : S) : hle M x y ↔ horizon M x ≤ horizon M y :=
  ⟨fun h => iSup_le fun n => (mem_iter_iff_le_horizon M y n).1 (h n n.2), fun h n hx =>
    (mem_iter_iff_le_horizon M y n).2 (((mem_iter_iff_le_horizon M x n).1 hx).trans h)⟩

theorem wellQuasiOrdered_hle : WellQuasiOrdered (hle M) := fun f => by
  obtain ⟨m, n, hmn, h⟩ := wellQuasiOrdered_le fun n => horizon M (f n)
  exact ⟨m, n, hmn, (hle_iff_horizon_le M _ _).2 h⟩

end Cascade.ChoiceSystem.Simulation
