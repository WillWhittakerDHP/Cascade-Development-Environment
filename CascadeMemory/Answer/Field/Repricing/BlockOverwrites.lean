import CascadeMemory.Answer.Field.Repricing.Overwrites

/-!
# Overwriting whole blocks of reports

Finitely many reports are partitioned into blocks, and an instruction writes the prices of one whole block.  Two price
lists then show the same field after every sequence of instructions exactly when, for each block, their prices on it are
interchangeable whatever the prices elsewhere.  With one report to a block this is the condition of `seq_iff`.
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing.Overwrites
open Finset

variable {ι κ E α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Write the block `k` of the partition `π` by the prices of `v` on it. -/
def writeBlock (π : ι → κ) (w : ι → ℕ∞) (s : κ × (ι → ℕ∞)) : ι → ℕ∞ :=
  Finset.piecewise {i | π i = s.1} s.2 w

theorem block_seq_iff (P : Repricing.Field ι E α) (π : ι → κ) (w w' : ι → ℕ∞) :
    (∀ l : List (κ × (ι → ℕ∞)), P.F (l.foldl (writeBlock π) w) = P.F (l.foldl (writeBlock π) w')) ↔
      ∀ k v, P.F (writeBlock π v (k, w)) = P.F (writeBlock π v (k, w')) := by
  constructor
  · intro h k v
    have run (js : List κ) (u : ι → ℕ∞) : (js.map (·, v)).foldl (writeBlock π) u =
        fun i => if π i ∈ js then v i else u i := by
      induction js generalizing u with
      | nil => simp
      | cons j js ih => funext i; by_cases h1 : π i ∈ js <;> simp [ih, writeBlock, Finset.piecewise, h1]
    have := h ((((univ.image π).erase k).toList).map (·, v))
    simp only [run] at this
    convert this using 2 <;> funext i <;> by_cases hi : π i = k <;> simp [writeBlock, Finset.piecewise, hi]
  · intro h l
    induction l generalizing w w' with
    | nil =>
      have step (s : Finset κ) : P.F (fun i => if π i ∈ s then w' i else w i) = P.F w := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          rw [← ih]
          convert (h k fun i => if π i ∈ s then w' i else w i).symm using 2 <;> funext i <;>
            by_cases hi : π i = k <;> simp [writeBlock, Finset.piecewise, hi, hk]
      simpa using (step (univ.image π)).symm
    | cons s l ih =>
      refine ih _ _ fun k v => ?_
      by_cases hk : k = s.1
      · subst hk
        congr 1; funext i; by_cases hi : π i = s.1 <;> simp [writeBlock, Finset.piecewise, hi]
      · convert h k v using 2 <;> funext i <;> by_cases hi : π i = k <;> simp [writeBlock, Finset.piecewise, hi, hk]

end Cascade.Answer.Field.Repricing.Overwrites
