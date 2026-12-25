import CascadeMemory.Form.Splits.MessageColourings
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Two messages can fail only on arbitrarily many states together

A cycle of odd length is not 2-colourable and becomes so when any one vertex is removed (`odd_cycle_minimal`).  Every
graph is a conflict graph of a partial table, so for every `n` there is a table with `2 n + 3` states whose verdicts
cannot be recovered from two messages, although those of any `2 n + 2` of its states can (`minimal_two_messages`).  No
bound on the number of states examined together therefore decides whether two messages are enough.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

theorem odd_cycle_minimal (n : ℕ) : ¬(SimpleGraph.cycleGraph (2 * n + 3)).Colorable 2 ∧
    ∀ w, ((SimpleGraph.cycleGraph (2 * n + 3)).induce {w}ᶜ).Colorable 2 := by
  constructor
  · intro h
    have := h.chromaticNumber_le
    rw [SimpleGraph.chromaticNumber_cycleGraph_of_odd _ (by omega) ⟨n + 1, by ring⟩] at this
    exact absurd this (by decide)
  · intro w
    have step : ∀ u v : Fin (2 * n + 3), u ≠ w → v - u = 1 →
        (Even (v - w - 1).val ↔ ¬Even (u - w - 1).val) := by
      intro u v hu h
      have e : v - w - 1 = (u - w - 1) + 1 := by rw [← h]; abel
      have hl : u - w - 1 ≠ Fin.last (2 * n + 2) := by
        intro hl
        apply hu
        have : u - w - 1 + 1 = 0 := by rw [hl]; exact Fin.last_add_one _
        rwa [sub_add_cancel, sub_eq_zero] at this
      rw [e, Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last _) hl), Nat.even_add_one]
    refine ⟨SimpleGraph.Coloring.mk (fun i => if Even (i.1 - w - 1).val then 0 else 1) ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hadj
    rcases SimpleGraph.cycleGraph_adj.1 (show (SimpleGraph.cycleGraph (2 * n + 3)).Adj i j from hadj) with h | h
    · have := step j i hj h
      by_cases hj' : Even (j - w - 1).val <;> simp_all
    · have := step i j hi h
      by_cases hi' : Even (i - w - 1).val <;> simp_all

theorem minimal_two_messages (n : ℕ) : ∃ T : Fin (2 * n + 3) → Fin (2 * n + 3) → Option Bool,
    (¬∃ (m : Fin (2 * n + 3) → Fin 2) (d : Fin 2 → Fin (2 * n + 3) → Bool), ∀ u v, ∀ o ∈ T u v, d (m u) v = o) ∧
      ∀ w, ∃ (m : Fin (2 * n + 3) → Fin 2) (d : Fin 2 → Fin (2 * n + 3) → Bool),
        ∀ u ≠ w, ∀ v, ∀ o ∈ T u v, d (m u) v = o := by
  classical
  obtain ⟨T, hT⟩ := exists_conflict_eq (SimpleGraph.cycleGraph (2 * n + 3))
  obtain ⟨h, hw⟩ := odd_cycle_minimal n
  refine ⟨T, fun ⟨m, hd⟩ => h ?_, fun w => ?_⟩
  · obtain ⟨c, -⟩ := (exists_decoder_iff T m).1 hd
    exact hT ▸ ⟨c⟩
  · obtain ⟨c⟩ := hw w
    let c' : (conflict fun u : ({w}ᶜ : Set (Fin (2 * n + 3))) => T u).Coloring (Fin 2) :=
      .mk c fun {u v} huv => c.valid (show (SimpleGraph.cycleGraph (2 * n + 3)).Adj u v from hT ▸ huv)
    obtain ⟨d, hd⟩ := (exists_decoder_iff _ _).2 ⟨c', rfl⟩
    refine ⟨fun u => if hu : u ≠ w then c' ⟨u, hu⟩ else 0, d, fun u hu v o ho => ?_⟩
    simp only [dite_eq_left hu]
    exact hd ⟨u, hu⟩ v o ho

end Cascade.Form.Splits.ProfileTrees
