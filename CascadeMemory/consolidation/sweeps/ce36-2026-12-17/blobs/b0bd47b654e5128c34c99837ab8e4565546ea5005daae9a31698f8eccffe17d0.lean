import Inquiry.Evidence
import Cascade.Correspondence.Incomplete
import Cascade.Sufficiency
import Cascade.DescriptionCount
import Mathlib.Data.Nat.Count
/-! Step-level probes: would `exact?` have found the candidates that were found by
recognition? Each goal is the step the candidate discharges, stated without the local helper. -/
open Cascade

namespace ReuseBlindProbe2

-- (1) the key step of DescriptionCount.exact_functional (candidate: List.Pairwise.eq_of_mem_iff)
example {l l' : List Nat} (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·))
    (hm : ∀ k, k ∈ l ↔ k ∈ l') : l = l' := by
  exact?

-- (2) Sufficiency.cache_sound_iff, in Mathlib's own shape (candidate: Function.factorsThrough_iff)
example {K X W : Type} [Nonempty W] (κ : X → K) (val : X → W) :
    (∀ x y, κ x = κ y → val x = val y) ↔ ∃ c : K → W, val = c ∘ κ := by
  exact?

-- (3) the cntR_succ step, stated for Nat.count (candidate: Nat.count_succ)
example (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    Nat.count p (n + 1) = Nat.count p n + if p n then 1 else 0 := by
  exact?

-- (4) semanticAnswer_congr after the reduction to the field (candidate: semanticAnswer_eq_ofField)
example {I I' : Input} {q : Question} (hA : ∀ W, Admissible I' W ↔ Admissible I W)
    (hq : ∀ W, answerOf I' q W = answerOf I q W) : possSem I' q = possSem I q := by
  exact?

end ReuseBlindProbe2
