import Cascade.Support

/-!
# RR-14 critic-3: for a monotone test, the deletion filter's minimality needs no hypothesis

`Cascade.Support.shrink_minimal` assumes `test C = true`.  For a monotone test that hypothesis is not
needed: if the test fails on `C`, it fails on every sublist, the filter keeps everything, and every
one-member deletion still fails.  (Soundness, by contrast, does need it: `soundness_needs_true` in
Probes.lean.)
-/

namespace RR14C3
open Cascade.Support

variable {P : Type} [DecidableEq P]

theorem shrink_all_false {test : List P → Bool} :
    ∀ (rest kept : List P), (∀ L : List P, (∀ y ∈ L, y ∈ kept ∨ y ∈ rest) → test L = false) →
      shrink test kept rest = kept ++ rest
  | [], kept, _ => by simp [shrink]
  | p :: rest, kept, h => by
    have hf : test (kept ++ rest) = false := h _ (fun y hy => by
      rcases List.mem_append.1 hy with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h1))
    have h' : ∀ L : List P, (∀ y ∈ L, y ∈ kept ++ [p] ∨ y ∈ rest) → test L = false := by
      intro L hL
      apply h L
      intro y hy
      rcases hL y hy with h1 | h1
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact Or.inl h2
        · have : y = p := by simpa using h2
          exact Or.inr (this ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    have ih := shrink_all_false rest (kept ++ [p]) h'
    simp only [shrink, hf, Bool.false_eq_true, ite_false, ih]
    simp

/-- **Minimality holds for every monotone test, with no hypothesis on the catalogue.** -/
theorem shrink_minimal_unconditional {test : List P → Bool} (hm : Mono test) (C : List P) :
    ∀ x ∈ shrink test [] C, test ((shrink test [] C).filter (· ≠ x)) = false := by
  cases hC : test C
  · have hall : ∀ L : List P, (∀ y ∈ L, y ∈ ([] : List P) ∨ y ∈ C) → test L = false := by
      intro L hL
      cases hL' : test L
      · rfl
      · have := hm L C (fun y hy => (hL y hy).resolve_left (List.not_mem_nil)) hL'
        rw [hC] at this; exact absurd this (by decide)
    rw [shrink_all_false C [] hall]
    intro x _
    apply hall
    intro y hy
    exact Or.inr (by simpa using (List.mem_filter.1 hy).1)
  · exact shrink_minimal hm hC

end RR14C3
