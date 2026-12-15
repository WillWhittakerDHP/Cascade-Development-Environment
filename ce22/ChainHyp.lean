import Cascade.Chain

/-!
# CE-22 (a): is `gs ≠ []` needed in `Cascade.Chain.chain_sound`?

Yes. With `gs = []` the chain is empty, so the second hypothesis is vacuous, and the
conclusion reads `(w (aux (i - 1)) != 0) = prev.eval w`, which fails in general.
-/

namespace CE22.ChainHyp
open Cascade Cascade.Chain

/-- The statement of `chain_sound` with the hypothesis `gs ≠ []` removed. -/
def Unhypothesized : Prop :=
  ∀ (o : Bool) (w : GV → Nat) (gs : List G) (i : Nat) (prev : G),
    (∀ c ∈ chain o i prev gs, c.eval w = true) →
    (w (.aux (i + gs.length - 1)) != 0) = accB o (prev.eval w) (gs.map (·.eval w))

/-- What the unhypothesized statement says at `gs = []`. -/
theorem empty_instance (o : Bool) (w : GV → Nat) (i : Nat) (prev : G) :
    ((w (.aux (i + ([] : List G).length - 1)) != 0) =
      accB o (prev.eval w) (([] : List G).map (·.eval w))) ↔
    ((w (.aux (i - 1)) != 0) = prev.eval w) := by
  simp [accB]

/-- **Counterexample**: `gs = []`, `i = 0`, `w = 0`, `prev = tt`. -/
theorem not_unhypothesized : ¬ Unhypothesized := by
  intro h
  have := h false (fun _ => 0) [] 0 .tt (by simp [chain])
  simp [accB, G.eval] at this

/-- The counterexample does not depend on `o`, `i` or the variable `aux (i-1)`: any `prev`
whose value differs from the bit `aux (i - 1)` refutes it. -/
theorem fails_whenever (o : Bool) (w : GV → Nat) (i : Nat) (prev : G)
    (hne : (w (.aux (i - 1)) != 0) ≠ prev.eval w) :
    ¬ ((w (.aux (i + ([] : List G).length - 1)) != 0) =
      accB o (prev.eval w) (([] : List G).map (·.eval w))) := by
  rw [empty_instance]; exact hne

/-- The empty case does hold when `prev` *is* the bit `aux (i - 1)` — the situation of every
recursive call inside the proof (`prev = .bit (.aux i)` at index `i + 1`). -/
theorem empty_ok_of_prev_bit (o : Bool) (w : GV → Nat) (i : Nat) :
    (w (.aux (i + 1 + ([] : List G).length - 1)) != 0) =
      accB o ((G.bit (.aux i)).eval w) (([] : List G).map (·.eval w)) := by
  simp [accB, G.eval]

/-- **A hypothesis-free form**: read "the last accumulator" as `prev` itself when there is
nothing to accumulate. -/
def lastAcc (i : Nat) (prev : G) (gs : List G) : G :=
  if gs = [] then prev else .bit (.aux (i + gs.length - 1))

theorem chain_sound_total (o : Bool) (w : GV → Nat) (gs : List G) (i : Nat) (prev : G)
    (hc : ∀ c ∈ chain o i prev gs, c.eval w = true) :
    (lastAcc i prev gs).eval w = accB o (prev.eval w) (gs.map (·.eval w)) := by
  by_cases h : gs = []
  · subst h; simp [lastAcc, accB]
  · simp only [lastAcc, h, ite_false, G.eval]
    exact chain_sound o w gs i prev h hc

end CE22.ChainHyp
