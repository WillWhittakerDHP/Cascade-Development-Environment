import Cascade.Language.ImplicationExamples
import Mathlib.Tactic.Ring

/-!
# The counted work on a chain of implications

On a chain of `n ≥ 1` implications listed from its far end, each pass forces one more tuple, so the counted work is
`n² + 6n + 1` for every question (`chain_work_eq`).
-/

set_option autoImplicit false

namespace Cascade.Language

namespace Reach
variable {α : Type} [DecidableEq α]

theorem pass_eq_self {L : List (α × α)} {S : List α} (h : ∀ p ∈ L, p.1 ∈ S → p.2 ∈ S) : pass L S = S := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := h p (by simp)
    rw [pass_cons, if_neg fun h => h.2 (hp h.1), ih fun q hq => h q (by simp [hq])]

theorem passes_eq_one {L : List (α × α)} {S : List α} (h : ∀ p ∈ L, p.1 ∈ S → p.2 ∈ S) : passes L S = 1 := by
  simp [passes, run, pass_eq_self h]

end Reach

namespace Examples.Implication
open Reach IntervalSpec

private def link (i : ℕ) : (Bool × List ℕ) × (Bool × List ℕ) := ((true, [i]), (true, [i + 1]))

private def upTo (j : ℕ) : List (Bool × List ℕ) := (List.range (j + 1)).map fun i => (true, [i])

private theorem mem_upTo {i j : ℕ} : ((true, [i]) : Bool × List ℕ) ∈ upTo j ↔ i ≤ j := by
  simp [upTo, Nat.lt_succ_iff]

private theorem pass_upTo (m j : ℕ) :
    pass ((List.range m).reverse.map link) (upTo j) = if j < m then upTo (j + 1) else upTo j := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, pass_cons]
    simp only [link, mem_upTo]
    by_cases h : m = j
    · subst h
      have : upTo m ++ [(true, [m + 1])] = upTo (m + 1) := by simp [upTo, List.range_succ]
      rw [if_pos (by omega), this]
      exact (ih _).trans (by simp)
    · rw [if_neg (by omega)]
      exact (ih _).trans (by simp only [show j < m + 1 ↔ j < m by omega])

private theorem run_upTo (n : ℕ) : ∀ k j, j + k = n →
    run ((List.range n).reverse.map link) (k + 1) (upTo j) = (upTo n, k + 1)
  | 0, j, h => by obtain rfl : j = n := h; rw [run, pass_upTo]; simp
  | k + 1, j, h => by
    rw [run, pass_upTo, if_pos (by omega : j < n), if_neg (by simp [upTo]), run_upTo n k (j + 1) (by omega)]

private def rule (i : ℕ) : Implication sig ℕ := ⟨(true, [i]), (true, [i + 1])⟩

private theorem chain_implications (n : ℕ) : (chain n).implications = some ((List.range n).reverse.map rule) := by
  have (T : Table sig) (hT : T.const = some) (l : List ℕ) :
      asImplications T (l.map fun i => imp (R i) (R (i + 1))) = some (l.map rule) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have h (c : ℕ) : (R c).groundAtom T = some (true, [c]) := by
        simp [R, Formula.groundAtom, Term.evalList, Term.eval, Table.toInterp, hT]
      rw [List.map_cons, asImplications, ih]
      simp [imp, Formula.asImplication, h, rule]
  exact this _ rfl _

theorem chain_work_eq {n : ℕ} (hn : 1 ≤ n) (q : Question sig) : (chain n).implicationWork q = n ^ 2 + 6 * n + 1 := by
  have hl : links ((List.range n).reverse.map rule) = (List.range n).reverse.map link := by
    simp [links, rule, link, Function.comp_def]
  have hk : (chain n).knownPremises ((List.range n).reverse.map rule) = upTo 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [List.range_succ_eq_map]
    simp [knownPremises, chain, loB, rule, upTo, Function.comp_def]
  have hi : (chain n).impossibleConclusions ((List.range n).reverse.map rule) = [] := by
    simp [impossibleConclusions, chain, upB, rule]
  have hr : run ((List.range n).reverse.map link) (((List.range n).reverse.map link).length + 1) (upTo 0) =
      (upTo n, n + 1) := by
    simpa using run_upTo n n 0 (Nat.zero_add n)
  have hb : passes (backLinks ((List.range n).reverse.map rule)) [] = 1 := passes_eq_one (by simp)
  have hs (S : List Bool) : passes (symLinks ((List.range n).reverse.map rule)) S = 1 :=
    passes_eq_one (by simp [symLinks, rule])
  simp only [implicationWork, chain_implications, forced, hl, hk, hi, hs, hb]
  rw [passes, reach, hr]
  simp only [upTo, List.length_map, List.length_reverse, List.length_range]
  ring

end Examples.Implication

end Cascade.Language
