import CascadeMemory.Dynamics.FutureEquivalence.Recurrence
import CascadeMemory.Dynamics.Bisimulation.RefinementRounds

/-!
# Finitely many observations decide future equivalence

On a finite set of `N` states, two states whose answers agree after every word of at most `N - 1` allowed operations are
future equivalent (`fut_of_short_words`).  With a single operation `f`, future equivalence is `FutEq f`
(`futEq_iff_fut`), and the present observation and `N - 1` further ones decide it (`futEq_of_first_observations`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence

open Withdrawal.Ledgers.EntryLedger (Fut runOps)
open Bisimulation

theorem fut_of_short_words {S Op O : Type*} [Finite S] {act : S → Op → S} {obs : S → O} {Ω : Set Op} {x y : S}
    (h : ∀ w : List Op, w.length < Nat.card S → (∀ o ∈ w, o ∈ Ω) → obs (runOps act x w) = obs (runOps act y w)) :
    Fut act obs Ω x y := by
  have : Nonempty S := ⟨x⟩
  have hc : 0 < Nat.card S := Nat.card_pos
  rw [fut_iff_csr, ← approx_eq_csr _ _ (n := Nat.card S - 1) (by omega)]
  refine (Deterministic.approx_iff_words ⟨obs, fun (o : Ω) s => act s o⟩ _ x y).2 fun w hw => ?_
  simp only [Deterministic.beh, run_coe]
  exact h _ (by simp; omega) (by simp +contextual)

theorem runOps_unit {X : Type*} (f : X → X) (w : List Unit) (x : X) :
    runOps (fun s (_ : Unit) => f s) x w = f^[w.length] x := by
  induction w generalizing x with
  | nil => rfl
  | cons _ w ih => exact ih (f x)

theorem futEq_iff_fut {X O : Type} {f : X → X} {h : X → O} {x y : X} :
    FutEq f h x y ↔ Fut (fun s (_ : Unit) => f s) h Set.univ x y := by
  simp only [FutEq, Fut, runOps_unit]
  exact ⟨fun H w _ => H w.length, fun H k => by simpa using H (List.replicate k ()) (by simp)⟩

theorem futEq_of_first_observations {X O : Type} [Finite X] {f : X → X} {h : X → O} {x y : X}
    (H : ∀ k < Nat.card X, h (f^[k] x) = h (f^[k] y)) : FutEq f h x y :=
  futEq_iff_fut.2 (fut_of_short_words fun w hw _ => by simpa only [runOps_unit] using H _ hw)

end Cascade.Dynamics.FutureEquivalence
