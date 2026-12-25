import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole

/-!
# When a reading record settles that a fault has occurred

The target is an event, a transition of which `F` holds, not a value of the present state.  In a system with finitely
many states that is read by `o` at every step, the readings show within a fixed number of steps after a fault that one
has occurred iff no two endless runs have the same readings throughout, one with a fault and the other without
(`exists_delay_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.FaultOccurrence

variable {X Y : Type*}

/-- An endless run from a state in `I` by transitions in `R`. -/
def Run (I : Set X) (R : X → X → Prop) (x : ℕ → X) : Prop := x 0 ∈ I ∧ ∀ k, R (x k) (x (k + 1))

theorem exists_delay_iff [Finite X] (I : Set X) (R F : X → X → Prop) (o : X → Y) :
    (∃ n, ∀ x y, Run I R x → Run I R y → ∀ t, F (x t) (x (t + 1)) → (∀ k ≤ t + 1 + n, o (x k) = o (y k)) →
        ∃ s ≤ t + n, F (y s) (y (s + 1))) ↔
      ∀ x y, Run I R x → Run I R y → (∀ k, o (x k) = o (y k)) → (∃ t, F (x t) (x (t + 1))) →
        ∃ s, F (y s) (y (s + 1)) := by
  refine ⟨fun ⟨n, h⟩ x y hx hy ho ⟨t, ht⟩ => (h x y hx hy t ht fun k _ => ho k).imp fun _ h => h.2, fun h => ?_⟩
  cases nonempty_fintype X
  by_contra! hc
  obtain ⟨x, y, hx, hy, t, ht, ho, hn⟩ := hc (Fintype.card (X × X))
  -- some pair of states recurs after the fault; repeat the stretch between for ever
  obtain ⟨a, b, hta, hab, hb, hxy⟩ : ∃ a b, t < a ∧ a < b ∧ b ≤ t + 1 + Fintype.card (X × X) ∧
      (x a, y a) = (x b, y b) := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card (X × X) + 1) => (x (t + 1 + i), y (t + 1 + i))) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨_, _, by omega, by omega, by omega, he⟩
    · exact ⟨_, _, by omega, by omega, by omega, he.symm⟩
  obtain ⟨hxa, hya⟩ := Prod.ext_iff.1 hxy
  let φ : ℕ → ℕ := fun k => k.rec 0 fun _ m => if m + 1 = b then a else m + 1
  have hs : ∀ k, φ (k + 1) = if φ k + 1 = b then a else φ k + 1 := fun _ => rfl
  have hφ : ∀ k, φ k < b := fun k => by
    induction k with
    | zero => exact (Nat.zero_le a).trans_lt hab
    | succ k ih => rw [hs]; split_ifs <;> omega
  have hid : ∀ k < b, φ k = k := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro hk; rw [hs, ih (by omega), if_neg (by omega)]
  have step : ∀ z : ℕ → X, z a = z b → ∀ k, z (φ (k + 1)) = z (φ k + 1) := fun z hz k => by
    rw [hs]; split_ifs with h
    · rw [h, hz]
    · rfl
  have run : ∀ z, Run I R z → z a = z b → Run I R (z ∘ φ) := fun z hz e =>
    ⟨hz.1, fun k => by simpa only [Function.comp, step z e] using hz.2 _⟩
  obtain ⟨s, hF⟩ := h _ _ (run x hx hxa) (run y hy hya) (fun k => ho _ ((hφ k).le.trans hb))
    ⟨t, by simpa only [Function.comp, hid t (by omega), hid (t + 1) (by omega)] using ht⟩
  simp only [Function.comp, step y hya] at hF
  exact hn _ (by have := hφ s; omega) hF

end Cascade.Observation.Recovery.FaultOccurrence
