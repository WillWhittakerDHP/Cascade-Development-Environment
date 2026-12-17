import Mathlib

/-!
# Critic probes for y3d6vf68 (B069, critic-1)

1. `forced_eq_conditional_without_independence`: on three binary parts A, B, C with
   Q = A ∨ (B ∧ C) and i = C, the law "A uniform and independent of (B,C); B = C uniform"
   gives P(Q with C forced to fail) = P(Q | C fails) = 1/2, although the parts are not
   independent (P(B ∧ C) = 1/2 ≠ 1/4 = P(B) P(C)).  So "the two coincide only under
   independence" is too strong as an "only if".
2. `n_decomp`: the 80-demand law is 5 per pattern plus (k − 5) times the parity sign,
   i.e. 80 × the uniform probability law (not 10 copies) plus (k − 5) d_ABCD.
-/

namespace B069Critic

open Finset

/-- Configurations (A, B, C) as triples; weight of an event. -/
def P (w : Bool → Bool → Bool → ℚ) (E : Bool → Bool → Bool → Bool) : ℚ :=
  ∑ a, ∑ b, ∑ c, if E a b c then w a b c else 0

/-- A uniform and independent of (B, C); B = C uniform. -/
def law (_a b c : Bool) : ℚ := if b = c then 1/4 else 0

def Q (a b c : Bool) : Bool := a || (b && c)

theorem forced_eq_conditional_without_independence :
    -- P(Q with C forced to fail)
    P law (fun a b _ => Q a b false) = 1/2 ∧
    -- P(Q ∧ ¬C) / P(¬C)
    P law (fun a b c => Q a b c && !c) / P law (fun _ _ c => !c) = 1/2 ∧
    -- not independent
    P law (fun _ b c => b && c) ≠ P law (fun _ b _ => b) * P law (fun _ _ c => c) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [P, law, Q, Fintype.sum_bool] <;> norm_num

/-- The 80-demand law of `B069.Reliability.n`, re-declared. -/
def n (k : ℕ) (a b c d : Bool) : ℕ :=
  if (a.toNat + b.toNat + c.toNat + d.toNat) % 2 = 0 then k else 10 - k

theorem n_decomp (k : ℕ) (hk : k ≤ 10) (a b c d : Bool) :
    (n k a b c d : ℤ) =
      5 + ((k : ℤ) - 5) * (-1) ^ (a.toNat + b.toNat + c.toNat + d.toNat) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [n] <;> push_cast [Nat.cast_sub hk] <;> ring

end B069Critic
