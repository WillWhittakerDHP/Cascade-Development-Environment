import Reduce.Plan

/-!
# Parallel gated edges multiply the unfolded walk formula

`Prep.gReach` unfolds the walks along gated edges as a tree.  Along a line of `d` steps with `m` parallel edges at each,
whatever their gates, its size is at least `m ^ d` (`pow_le_size_gReach`), though `m * d` edges suffice for such a line.
Auxiliary bits shared between the walks avoid this (`exists_linked_constraints`, in `SharedGatedLinks`).
-/

set_option autoImplicit false

namespace Cascade.Ground

open Prep

theorem countP_mul_le_sum_stepsFrom {n B : ℕ} {a b : Fin n} {f : Gate × Fin n → ℕ} (hf : ∀ g, B ≤ f (g, b))
    (es : List GEdge) :
    es.countP (fun e => e.src == a.val && e.dst == b.val) * B ≤ ((stepsFrom n es a).map f).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    by_cases h1 : e.src = a.val
    · by_cases h2 : e.dst = b.val
      · have : stepsFrom n (e :: es) a = (e.gate, b) :: stepsFrom n es a := by
          simp [stepsFrom, h1, toFin?_eq_some.2 h2]
        simp only [this, List.countP_cons, h1, h2, List.map_cons, List.sum_cons]
        have := hf e.gate
        simp only [beq_self_eq_true, Bool.and_self, if_true, Nat.add_mul, one_mul]
        omega
      · refine le_trans (by simp [h1, h2]) (ih.trans ?_)
        cases h : toFin? n e.dst <;> simp [stepsFrom, h1, h]
    · simpa [stepsFrom, h1] using ih

theorem pow_le_size_gReach {d m : ℕ} {es : List GEdge}
    (h : ∀ i < d, m ≤ es.countP fun e => e.src == i && e.dst == i + 1) :
    ∀ k ≤ d, m ^ k ≤ (gReach (d + 1) es (Fin.last d) k ⟨d - k, by omega⟩).size
  | 0, _ => by simp [gReach, Fin.ext_iff, Fml.size]
  | k + 1, hk => by
    have ih := pow_le_size_gReach h k (by omega)
    rw [gReach, if_neg (by simp only [Fin.ext_iff, Fin.val_last]; omega), Reduce.size_foldr_or, List.map_map]
    have h1 := countP_mul_le_sum_stepsFrom (a := (⟨d - (k + 1), by omega⟩ : Fin (d + 1))) (b := ⟨d - k, by omega⟩)
      (f := (fun φ : Fml => φ.size + 1) ∘ fun p => .and p.1.toFml (gReach (d + 1) es (Fin.last d) k p.2))
      (B := m ^ k) (fun g => by simp only [Function.comp_apply, Fml.size]; omega) es
    have h2 := h (d - (k + 1)) (by omega)
    rw [show d - (k + 1) + 1 = d - k by omega] at h2
    rw [pow_succ']
    exact ((Nat.mul_le_mul_right _ h2).trans h1).trans (Nat.le_succ _)

end Cascade.Ground
