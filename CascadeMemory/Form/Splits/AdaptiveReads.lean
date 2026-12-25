import CascadeMemory.Form.Splits.ThreeCases

/-!
# Two adaptive reads do not decide between rival roots

`three_cases_decide` separates an AND root from an OR root by three cases read at once.  For the family below no reader
who asks two cases of any kind, choosing the second after the first answer, can name the root
(`two_reads_insufficient`), in particular not one who asks two cases of the diagonal triple.  So three is the exact
bound, adaptively too.  For a special family fewer reads can do (`CrossedCuts.Sharp.adaptive_two`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RivalRoots.Examples.AdaptiveReads

open Square

abbrev Row := Fin 5 × Fin 5 × Fin 5 × Fin 5

/-- Four constant rows, which fail, and each of them with one coordinate set to 4, which pass. -/
def fails : List Row := [(0,0,0,0), (1,1,1,1), (2,2,2,2), (3,3,3,3)]

def passes : List Row := [(4,0,0,0), (1,4,1,1), (2,2,4,2), (3,3,3,4)]

theorem flips : ∀ i : Fin 4, ∃ y ∈ passes, ∃ n ∈ fails,
    ∀ j, j ≠ i → ![y.1, y.2.1, y.2.2.1, y.2.2.2] j = ![n.1, n.2.1, n.2.2.1, n.2.2.2] j := by decide +kernel

theorem still_unforced : Unforced passes fails ∧
    ∀ x : Row, Unforced (x :: passes) fails ∨ Unforced passes (x :: fails) := by
  decide +kernel

theorem two_reads_insufficient (x : Row) (next : Bool → Row) (name : Bool → Bool → Bool) :
    let named (F : Row → Bool) := name (F x) (F (next (F x)))
    let Γ : Set Row := {x | x ∈ passes ++ fails}
    ¬ ((∀ f g, AndFits row1 row2 Γ (· ∈ passes) f g → named (fun x => f (row1 x) && g (row2 x)) = false) ∧
      ∀ p q, OrFits col1 col2 Γ (· ∈ passes) p q → named (fun x => p (col1 x) || q (col2 x)) = true) := by
  rintro named Γ ⟨hA, hO⟩
  obtain ⟨Y, N, hx, hY, hN, h⟩ : ∃ Y N : List Row, x ∈ Y ++ N ∧ (∀ y ∈ passes, y ∈ Y) ∧ (∀ n ∈ fails, n ∈ N) ∧
      Unforced Y N := (still_unforced.2 x).elim
    (fun h => ⟨_, _, by simp, fun _ => List.mem_cons_of_mem _, fun _ => id, h⟩)
    fun h => ⟨_, _, by simp, fun _ => id, fun _ => List.mem_cons_of_mem _, h⟩
  have hd (n) (hn : n ∈ N) (hy : n ∈ Y) : False := h.1 n hn ⟨n, hy, rfl⟩ ⟨n, hy, rfl⟩
  have hΓ : ∀ y ∈ Γ, y ∈ Y ++ N ∧ decide (y ∈ passes) = decide (y ∈ Y) := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · simp [hy, hY y hy]
    · have h1 : y ∉ passes := fun h => hd y (hN y hy) (hY y h)
      have h2 : y ∉ Y := hd y (hN y hy)
      simp [h1, h2, hN y hy]
  have hD := h.not_decides.2.2 (next (decide (x ∈ Y)))
  rw [decides_iff] at hD
  push Not at hD
  obtain ⟨f, g, p, q, hf, hp, e⟩ := hD
  have e1 := hA f g fun y hy => (hΓ y hy).2.trans (hf y (hΓ y hy).1)
  have e2 := hO p q fun y hy => (hΓ y hy).2.trans (hp y (hΓ y hy).1)
  simp only [named, ← hf x hx] at e1
  simp only [named, ← hp x hx, ← e _ rfl] at e2
  exact Bool.false_ne_true (e1.symm.trans e2)

end Cascade.Form.Splits.RivalRoots.Examples.AdaptiveReads
