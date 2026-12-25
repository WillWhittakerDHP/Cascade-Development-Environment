import CascadeMemory.Answer.Field.Persistence.Levels

/-!
# Readers that keep only a cost table

A rule gives each log `xs` the costs `f xs`.  A reader keeps a cost table `g xs` and nothing else, and computes the next
one from it and the new report; it reproduces the rule when `ShiftEq (g xs) (f xs)` for every log.  A constant added at
every history changes no best set and no answer, under any added penalty
(`Cascade.Answer.Field.Persistence.best_eq_of_shift`).

With countably many possible reports there is always such a reader (`exists_costTable_reader`): it codes the whole log
in the constant.  A reader whose update respects shifts exists exactly when logs with costs equal up to a shift still
have such costs after any one further report (`exists_shift_reader_iff`).  Costs that do not differ by a shift are told
apart by the best sets under some added penalty (`best_persist_iff`), and by the answers to a question if every history
has one with another answer (`Sep`, `ans_persist_iff`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Persistence

variable {H R : Type*}

theorem exists_costTable_reader [Nonempty H] [Countable R] (f : List R → H → ℕ) :
    ∃ (g : List R → H → ℕ) (U : (H → ℕ) → R → H → ℕ),
      (∀ xs r, g (xs ++ [r]) = U (g xs) r) ∧ ∀ xs, ShiftEq (g xs) (f xs) := by
  obtain ⟨e, he⟩ := exists_injective_nat (List R)
  obtain ⟨h₀⟩ := ‹Nonempty H›
  let g (xs : List R) (h : H) : ℕ := f xs h + (Nat.pair (e xs) (f xs h₀) - f xs h₀)
  have hg : g.Injective := fun xs ys h => by
    have := congrFun h h₀
    simp only [g, Nat.add_sub_cancel' (Nat.right_le_pair _ _)] at this
    exact he (Nat.pair_eq_pair.1 this).1
  exact ⟨g, fun t r => g (Function.invFun g t ++ [r]), fun xs r => by
    simp only [Function.leftInverse_invFun hg xs],
    fun xs => ⟨_, fun h => Nat.cast_add _ _⟩⟩

theorem exists_shift_reader_iff (f : List R → H → ℕ) :
    (∃ (g : List R → H → ℕ) (U : (H → ℕ) → R → H → ℕ), (∀ t t' r, ShiftEq t t' → ShiftEq (U t r) (U t' r)) ∧
        (∀ xs r, g (xs ++ [r]) = U (g xs) r) ∧ ∀ xs, ShiftEq (g xs) (f xs)) ↔
      ∀ xs xs' r, ShiftEq (f xs) (f xs') → ShiftEq (f (xs ++ [r])) (f (xs' ++ [r])) := by
  have symm {t t' : H → ℕ} : ShiftEq t t' → ShiftEq t' t := fun ⟨c, h⟩ => ⟨-c, fun x => by rw [h x]; ring⟩
  have trans {t t' t'' : H → ℕ} : ShiftEq t t' → ShiftEq t' t'' → ShiftEq t t'' := fun ⟨c, h⟩ ⟨c', h'⟩ =>
    ⟨c' + c, fun x => by rw [h x, h' x]; ring⟩
  constructor
  · rintro ⟨g, U, hU, hg, hf⟩ xs xs' r h
    have := hU _ _ r (trans (hf xs) (trans h (symm (hf xs'))))
    rw [← hg, ← hg] at this
    exact trans (symm (hf _)) (trans this (hf _))
  · intro h
    classical
    -- the reader keeps one representative of each shift class
    let s : Setoid (H → ℕ) := ⟨ShiftEq, fun _ => ⟨0, by simp⟩, symm, trans⟩
    let n (t : H → ℕ) : H → ℕ := (Quotient.mk s t).out
    have hn (t) : ShiftEq (n t) t := Quotient.mk_out (s := s) t
    have hn' {t t'} (e : ShiftEq t t') : n t = n t' := congrArg Quotient.out (Quotient.sound (s := s) e)
    let U (t : H → ℕ) (r : R) : H → ℕ := if e : ∃ xs, n (f xs) = n t then n (f (e.choose ++ [r])) else 0
    refine ⟨fun xs => n (f xs), U, fun t t' r e => ?_, fun xs r => ?_, fun xs => hn _⟩
    · simp only [U, hn' e]
      exact ⟨0, by simp⟩
    · have e : ∃ ys, n (f ys) = n (n (f xs)) := ⟨xs, (hn' (hn _)).symm⟩
      simp only [U, dif_pos e]
      have := hn (f e.choose)
      rw [e.choose_spec.trans (hn' (hn _))] at this
      exact hn' (h _ _ r (trans (symm (hn _)) this))

end Cascade.Answer.Field.Persistence
