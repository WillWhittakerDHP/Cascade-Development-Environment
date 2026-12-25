import CascadeMemory.Histories.JointReturns.UnavoidableCuts
import CascadeMemory.Settling.Obstructions.MonotoneHardness

/-!
# The complexity of certain joint return

A `ReturnInstance` is two finite words with their alphabets and states, encoded by `ReturnInstance.bits`.
`certainReturn_hard` states that deciding whether a joint return is certain is coNP-hard: set cover reduces to its
negation.  `certainReturn_certificate` states that it lies in coNP: a return is not certain exactly when some word of
polynomial size passes a check in polynomial time.  `certainReturn_fewShared` states that, for each bound on the
number of shared occurrences, it is decidable in polynomial time.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open Settling.Obstructions (unary CoverReduces)

/-- Two alphabets, a word over each, and the states of each part after its successive letters, all as lists of
numbers.  A state not listed is `0`. -/
structure ReturnInstance where
  (alphA alphB u v statesA statesB : List ℕ)

/-- The six lists, numbers in unary, each number marked and each list closed. -/
def ReturnInstance.bits (I : ReturnInstance) : List Bool :=
  [I.alphA, I.alphB, I.u, I.v, I.statesA, I.statesB].flatMap fun l =>
    l.flatMap (fun n => true :: unary n) ++ [false]

/-- A return is certain for the instance. -/
def ReturnInstance.Certain (I : ReturnInstance) : Prop :=
  CertainReturn (· ∈ I.alphA) (· ∈ I.alphB) I.u I.v (I.statesA.getD · 0) (I.statesB.getD · 0)

def certainReturn_hard : Wanted := ⟨CoverReduces ReturnInstance.bits fun I => ¬ I.Certain⟩

def certainReturn_certificate : Wanted := ⟨∃ (p : Polynomial ℕ) (f : ReturnInstance × List ℕ → Bool),
  let wordBits : List ℕ → List Bool := fun w => w.flatMap (fun n => true :: unary n) ++ [false]
  Nonempty (Turing.TM2ComputableInPolyTime (fun x => x.1.bits ++ wordBits x.2) (fun b => [b]) f) ∧
    ∀ I, ¬ I.Certain ↔ ∃ w, (wordBits w).length ≤ p.eval I.bits.length ∧ f (I, w) = true⟩

def certainReturn_fewShared : Wanted := ⟨∀ n : ℕ, ∃ f : ReturnInstance → Bool,
  Nonempty (Turing.TM2ComputableInPolyTime ReturnInstance.bits (fun b => [b]) f) ∧
    ∀ I, (proj (fun a => a ∈ I.alphA ∧ a ∈ I.alphB) I.u).length ≤ n → (f I = true ↔ I.Certain)⟩

end Cascade.Histories.JointReturns.UnavoidableCuts
