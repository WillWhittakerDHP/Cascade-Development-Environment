import CascadeMemory.Histories.JointReturns.DeterministicRuns

/-!
# The deterministic composition is the composition of the graphs

A deterministic system read as a transition system steps from `x` by `a` to `y` when its transition function gives
`y` (`graph`).  On words over the union of the alphabets, a run of the composition of the graphs is an execution of
the deterministic composition `DeterministicComposition.sync` (`run_sync_graph_iff`).  On a letter in neither
alphabet they differ: the first stands still, the second is undefined.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.DeterministicRuns

open Dynamics.Bisimulation (LTS)
open Dynamics.Runs (Run)
open DeterministicComposition (DLTS DLTS.exec P)

variable {L σ τ : Type}

/-- A deterministic system read as a transition system: `x` steps by `a` to the value of its transition function. -/
def graph (S : DLTS σ L) : LTS σ L := ⟨fun a x y => S.δ x a = some y⟩

theorem run_graph_iff (S : DLTS σ L) {s s' : σ} {w : List L} : Run (graph S) s w s' ↔ S.exec s w = some s' := by
  induction w generalizing s with
  | nil => simp [Run.nil_iff, DLTS.exec]
  | cons a w ih =>
    rw [Run.cons_iff, DLTS.exec]
    cases h : S.δ s a <;> simp [graph, h, ← ih]

theorem run_sync_graph_iff (A B : L → Bool) (S : DLTS σ L) (T : DLTS τ L) {s s' : σ} {t t' : τ} {w : List L}
    (hw : ∀ l ∈ w, A l = true ∨ B l = true) :
    Run (sync (graph S) (graph T) (P A) (P B)) (s, t) w (s', t') ↔
      (DeterministicComposition.sync A B S T).exec (s, t) w = some (s', t') := by
  rw [run_sync_iff, run_graph_iff, run_graph_iff, DeterministicComposition.sync_exec A B S T w hw]
  cases S.exec s (proj (P A) w) <;>
    cases T.exec t (proj (P B) w) <;> simp

end Cascade.Histories.JointReturns.DeterministicRuns
