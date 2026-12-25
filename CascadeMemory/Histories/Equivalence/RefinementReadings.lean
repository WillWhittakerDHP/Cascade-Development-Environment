import CascadeMemory.Histories.Equivalence.SamePresent
import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement
import CascadeMemory.Dynamics.Bisimulation.FunctionalBisimulations
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import CascadeMemory.FutureTests.Calculus.Basic

/-!
# Key simulation and failures as refinement notions

A key is a simulation exactly when its classes form a stable partition (`keySim_iff_isBisim`).  So the coarsest such key
that settles a given report is the coarsest stable refinement of the report (`csr_isBisim`, `le_csr`), and joining the
partitions of such keys gives such a key (`isBisim_sSup`).  Keeping two of them together need not
(`keySim_pair_fails`).  A key is a simulation exactly when it is a functional bisimulation onto the system it induces on
keys, and exactly when it is one onto some system (`keySim_iff_isFunctional`, `keySim_iff_exists_isFunctional`).

Bisimilar presents, relative to any initial partition, have the same failures (`failEq_of_bisimilar`), hence the same
continuation words and the same blocking.  The converse fails for words: `a.(b + c)` and `a.b + a.c` have the same words
and are not bisimilar (`Examples.Branching.traceEq_not_bisimilar`).

The family of successors along a word of labels is the set of ends of the runs along it (`run_step_eq_post`), and
equality of failures is future equivalence on the sets of possible presents, for the report that says which sets of
labels some possible present refuses (`failEq_iff_fut`).  Equality of continuation words is future equivalence for the
report that says whether any present is possible (`traceEq_iff_fut`).  So what holds of future equivalence for
total deterministic operations, such as the least record (`Observation.Retention.relational_record`) and the criterion
for mixed repertoires (`Observation.Retention.fut_union_iff`), holds of failures and of continuation words.
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Dynamics.Bisimulation (LTS)
open Dynamics.Runs (Run)
open Withdrawal.Ledgers.EntryLedger (Fut)
open FutureTests.Calculus (post run_eq_runOps)

variable {X L K : Type}

theorem keySim_iff_isBisim (S : LTS X L) (κ : X → K) :
    KeySim S κ ↔ Dynamics.Bisimulation.IsBisim S (Setoid.ker κ) :=
  ⟨fun h x y e a => ⟨fun x' => h x y a x' e,
      fun y' hy => (h y x a y' e.symm hy).imp fun _ => .imp_right Eq.symm⟩,
    fun h x x' a y e => (h x x' e a).1 y⟩

theorem failEq_of_bisimilar {S : LTS X L} {p : Setoid X} {x x' : X} (h : Dynamics.Bisimulation.Bisimilar S p x x') :
    FailEq S x x' := by
  let r := Dynamics.Bisimulation.coarsestStableRefinement S p
  refine keySim_failEq S (Quotient.mk r) ((keySim_iff_isBisim S _).2 ?_)
    (Quotient.sound ((Dynamics.Bisimulation.bisimilar_iff_csr S p x x').1 h))
  rw [Setoid.ker_mk_eq]
  exact Dynamics.Bisimulation.csr_isBisim S p

theorem Examples.Branching.traceEq_not_bisimilar :
    TraceEq S 0 5 ∧ ¬ Dynamics.Bisimulation.Bisimilar S ⊤ 0 5 :=
  ⟨trace_eq, fun h => trace_eq_not_block_eq.2.2
    ((failEq_blockEq (failEq_of_bisimilar h) _ E 0).2 trace_eq_not_block_eq.2.1)⟩

theorem keySim_pair_fails :
    let S : LTS (Fin 6) Unit := ⟨fun _ x y => x = 0 ∧ (y = 2 ∨ y = 3) ∨ x = 1 ∧ (y = 4 ∨ y = 5)⟩
    let κ : Fin 6 → Fin 3 := ![0, 0, 1, 2, 1, 2]
    let κ' : Fin 6 → Fin 3 := ![0, 0, 1, 2, 2, 1]
    KeySim S κ ∧ KeySim S κ' ∧ ¬ KeySim S fun x => (κ x, κ' x) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · unfold KeySim; decide
  · unfold KeySim; decide
  · obtain ⟨y, hy, e⟩ := h 0 1 () 2 rfl (by decide)
    revert y; decide

theorem run_step_eq_post (S : LTS X L) (D : Set X) (w : List L) :
    FutureTests.Calculus.run S.step D w = Dynamics.Runs.post S D w := by
  ext z
  induction w generalizing D with
  | nil => simp [FutureTests.Calculus.run, Dynamics.Runs.post, Run.nil_iff]
  | cons a w ih =>
    refine (ih _).trans ?_
    simp only [Dynamics.Runs.post, post, Set.mem_ofPred_eq, Run.cons_iff]
    grind

theorem failEq_iff_fut (S : LTS X L) (x x' : X) :
    FailEq S x x' ↔ Fut (fun D a => post S.step a D)
      (fun D => {R | ∃ z ∈ D, Refuses S z R}) Set.univ {x} {x'} := by
  simp only [FailEq, Failures, Fut, Set.ext_iff, Prod.forall, Set.mem_ofPred_eq, ← run_eq_runOps, run_step_eq_post,
    Dynamics.Runs.post, Set.mem_singleton_iff, exists_eq_left, Set.mem_univ, implies_true, forall_const]

theorem traceEq_iff_fut (S : LTS X L) (x x' : X) :
    TraceEq S x x' ↔ Fut (fun D a => post S.step a D) Set.Nonempty Set.univ {x} {x'} := by
  simp only [TraceEq, Traces, Fut, Set.ext_iff, Set.Nonempty, Set.mem_ofPred_eq, ← run_eq_runOps, run_step_eq_post,
    Dynamics.Runs.post, Set.mem_singleton_iff, exists_eq_left, Set.mem_univ, implies_true, forall_const, eq_iff_iff]

theorem keySim_iff_isFunctional (S : LTS X L) (κ : X → K) :
    KeySim S κ ↔ Dynamics.Bisimulation.IsFunctional S (quot S κ) κ := by
  refine ⟨fun h a x k' => ⟨?_, fun ⟨y, hs, e⟩ => ⟨x, y, rfl, hs, e⟩⟩, fun h x x' a y hk hs => ?_⟩
  · rintro ⟨x', y, hk, hs, rfl⟩
    exact (h x' x a y hk hs).imp fun _ => .imp_right Eq.symm
  · exact ((h a x' (κ y)).1 ⟨x, y, hk, hs, rfl⟩).imp fun _ => .imp_right Eq.symm

theorem keySim_iff_exists_isFunctional (S : LTS X L) (κ : X → K) :
    KeySim S κ ↔ ∃ T : LTS K L, Dynamics.Bisimulation.IsFunctional S T κ :=
  ⟨fun h => ⟨_, (keySim_iff_isFunctional S κ).1 h⟩, fun ⟨_, h⟩ x x' a y hk hs =>
    ((h a x' (κ y)).1 (hk ▸ (h a x (κ y)).2 ⟨y, hs, rfl⟩)).imp fun _ => .imp_right Eq.symm⟩

end Cascade.Histories.Equivalence
