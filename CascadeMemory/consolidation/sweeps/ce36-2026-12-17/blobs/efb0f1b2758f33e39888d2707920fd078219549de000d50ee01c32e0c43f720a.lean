import Cascade.DescriptionCount
/-! `exact_functional` with its key step discharged by Mathlib's `List.Pairwise.eq_of_mem_iff`
instead of the local `eq_of_pairwise_lt_of_mem_iff`. Statements restated exactly. -/
open Cascade.DescriptionCount

namespace ReuseBlind

/-- The local helper is Mathlib's lemma at `r = (· < ·)`. -/
theorem eq_of_pairwise_lt_of_mem_iff' {l l' : List Nat} (h : l.Pairwise (· < ·))
    (h' : l'.Pairwise (· < ·)) (hm : ∀ k, k ∈ l ↔ k ∈ l') : l = l' :=
  h.eq_of_mem_iff h' hm

theorem exact_functional' (a : CountQuestion) (x y : CountAnswer) (hx : Exact a x)
    (hy : Exact a y) : x = y := by
  cases x with
  | noAdmissible =>
    cases y with
    | noAdmissible => rfl
    | possible ks => exact absurd hy.1 hx
  | possible ks =>
    cases y with
    | noAdmissible => exact absurd hx.1 hy
    | possible ks' =>
      congr 1
      exact hx.2.2.1.eq_of_mem_iff hy.2.2.1 (fun k => (hx.2.1 k).symm.trans (hy.2.1 k))

#print axioms eq_of_pairwise_lt_of_mem_iff'
#print axioms exact_functional'
#print axioms Cascade.DescriptionCount.eq_of_pairwise_lt_of_mem_iff
#print axioms Cascade.DescriptionCount.exact_functional

end ReuseBlind
