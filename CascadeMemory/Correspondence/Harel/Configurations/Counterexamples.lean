import Cascade.Correspondence.Harel
import Cascade.Sufficiency
import Mathlib.Data.Fintype.Prod
import CascadeMemory.Correspondence.Harel.Configurations

open Cascade.Correspondence.Harel.Configurations (CSet Cfg Trans Trans.fire Y19 Y19_acyclic afterB cmem enc inState
  move obsC obsG viewA ΓA β ι)

/-!
# Models and steps of the two-component fragment: counterexamples

* **Occurrences as elements.**  In `occ` the domain elements are *occurrences* `(situation, aspect)` of one bearer, and
  `μ(x)` is the set of occurrences in which the bearer is in `x`.  This is a Harel model (`occ_disj`).  Its root meaning
  is the free product of the occurrences in the two components: it contains a pair whose configuration `(B, G)` no
  situation realizes (`occ_mixed_value`). The values whose two occurrences share a situation are one per situation
  (`occ_diagonal`).
* **Situations as elements.**  Putting situations themselves into `μ` gives no model: disjointness fails
  (`sit_not_disjoint`).
* **Other disjoint models.**  With `μ(G) = ∅` two of the six configurations have no root value (`gap_loses_configs`),
  and with two elements in `μ(B)` there are nine root values for six configurations (`dup_more_values`).
* **A step on values that reads the guard off the entries.**  `liftV` commutes with the source step
  for every sibling transition with an atomic or absent guard (`liftV_commutes_guarded`, `liftV_commutes_free`).  It is
  wrong at a non-atomic guard
  (`liftV_nonatomic_guard_wrong`): `in(D)` holds in every configuration, yet no entry of a root value is `D`.  `opT`
  reads the guard through constituency and commutes for every guard (`opT_fire`).
* **Result and present.**  On `ΓA` the after-`β` question coincides with the present question
  `in(G)` (`afterB_eq_inG_on_ΓA`); the two families of `same_present_different_results` differ in the answers to `in(G)`
  (`present_G_fields_differ`).
* **When the guard is read.**  With a concurrent transition `δ : G → F` in the same step, reading
  the guard at the start of the step and reading it after `δ` give different configurations (`start_vs_sequential`);
  under the sequential reading `viewA` suffices for "in `B` after the step?" (`viewA_sufficient_sequential`), and under
  the step-start reading it does not (`viewA_insufficient_start`).
-/

namespace Cascade.Correspondence.Harel.Configurations.Counterexamples

open Cascade Cascade.FinHigraph Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## Occurrences as domain elements -/

/-- Two situations of the one bearer. -/
def cond0 : Fin 2 → Cfg
  | 0 => (.B, .E)
  | 1 => (.C, .G)

/-- `μ(x)`: the occurrences `(w, aspect)` in which the bearer is in `x`; aspect `false` for the
`A`-component, `true` for the `D`-component. -/
def occ (x : Fin 8) : List (Fin 2 × Bool) :=
  (List.finRange 2).filterMap (fun w => if (cond0 w).1.blob = x then some (w, false) else none) ++
  (List.finRange 2).filterMap (fun w => if (cond0 w).2.blob = x then some (w, true) else none)

theorem occ_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ occ x, d ∉ occ y := by decide

theorem occ_root :
    ordMeaning Y19 occ 0 =
      [.tup [.atom (0, false), .atom (0, true)], .tup [.atom (1, false), .atom (0, true)],
       .tup [.atom (0, false), .atom (1, true)], .tup [.atom (1, false), .atom (1, true)]] := by
  decide

theorem occ_mixed_value :
    OrdMeans Y19 occ 0 (.tup [.atom (0, false), .atom (1, true)]) ∧
      (∀ w, cond0 w ≠ (.B, .G)) := by
  refine ⟨(mem_ordMeaning Y19 occ Y19_acyclic 0 _).mp (by rw [occ_root]; decide), ?_⟩
  decide

theorem occ_diagonal :
    (ordMeaning Y19 occ 0).filter (fun v => match v with
      | .tup [.atom p, .atom q] => decide (p.1 = q.1)
      | _ => false) =
      [.tup [.atom (0, false), .atom (0, true)], .tup [.atom (1, false), .atom (1, true)]] := by
  decide

/-! ## Situations themselves as domain elements -/

def sit (x : Fin 8) : List (Fin 2) :=
  (List.finRange 2).filter (fun w => (cond0 w).1.blob = x || (cond0 w).2.blob = x)

theorem sit_not_disjoint : ∃ x y : Fin 8, Y19.sub x = [] ∧ Y19.sub y = [] ∧ x ≠ y ∧
    ∃ d ∈ sit x, d ∈ sit y := ⟨3, 5, rfl, rfl, by decide, 0, by decide, by decide⟩

/-! ## Other disjoint models -/

def gap (x : Fin 8) : List (Fin 8) := if x = 7 then [] else [x]

theorem gap_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ gap x, d ∉ gap y := by decide

theorem gap_loses_configs :
    (ordMeaning Y19 gap 0).length = 4 ∧ enc (.C, .G) ∉ ordMeaning Y19 gap 0 := by decide

def dup (x : Fin 8) : List (Fin 8 × Bool) := (x, false) :: (if x = 3 then [(3, true)] else [])

theorem dup_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ dup x, d ∉ dup y := by decide

theorem dup_more_values : (ordMeaning Y19 dup 0).length = 9 := by decide

/-! ## A step on values that reads the guard off the entries -/

/-- Replace the source atom by the target atom in a label-ordered pair, if the source is an entry
and the (atomic) guard is an entry.  Defined from `t` alone. -/
def liftV (t : Trans) : Value (Fin 8) → Value (Fin 8) × Bool
  | .tup [.atom a, .atom d] =>
      if (a == t.src || d == t.src) &&
          (match t.guard with | none => true | some g => a == g || d == g)
      then (.tup [.atom (if a = t.src then t.tgt else a), .atom (if d = t.src then t.tgt else d)],
        true)
      else (.tup [.atom a, .atom d], false)
  | v => (v, false)

/-- Sibling basic states of one component. -/
def sibling (s t : Fin 8) : Bool :=
  (decide (s.val ∈ [3, 4]) && decide (t.val ∈ [3, 4])) ||
  (decide (s.val ∈ [5, 6, 7]) && decide (t.val ∈ [5, 6, 7]))

def atomicGuard : Option (Fin 8) → Bool
  | none => true
  | some g => decide (3 ≤ g.val)

/-- The commutation statement for one transition and one configuration. -/
def Commutes (tr : Trans) (c : Cfg) : Prop :=
  ∃ c' : Cfg, (tr.fire (ι c)).1 = ι c' ∧ (liftV tr (enc c)).1 = enc c' ∧
    (liftV tr (enc c)).2 = (tr.fire (ι c)).2

instance (tr : Trans) (c : Cfg) : Decidable (Commutes tr c) := by
  unfold Commutes; infer_instance

set_option maxRecDepth 100000 in
theorem liftV_commutes_guarded : ∀ (s t g : Fin 8) (c : Cfg),
    Counterexamples.sibling s t = true → atomicGuard (some g) = true → Commutes ⟨s, t, some g⟩ c := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem liftV_commutes_free : ∀ (s t : Fin 8) (c : Cfg),
    Counterexamples.sibling s t = true → Commutes ⟨s, t, none⟩ c := by
  decide +kernel

theorem liftV_nonatomic_guard_wrong :
    (Trans.fire ⟨4, 3, some 2⟩ (ι (.C, .E))).2 = true ∧
      (liftV ⟨4, 3, some 2⟩ (enc (.C, .E))).2 = «false» := by decide

/-! ## The result question on `ΓA` -/

theorem afterB_eq_inG_on_ΓA : ∀ c ∈ ΓA, afterB c = inState 7 c := by
  rintro ⟨a, d⟩ ⟨-, h⟩
  simp only [obsC] at h; subst h; revert d; decide

theorem results_field_eq_present_field : Answer.Field ΓA afterB = Answer.Field ΓA (inState 7) :=
  Field.congr afterB_eq_inG_on_ΓA

theorem present_G_fields_differ :
    false ∈ Answer.Field ΓA (inState 7) ∧
      false ∉ Answer.Field (restrict ΓA obsG) (inState 7) := by
  refine ⟨⟨(.C, .E), ⟨trivial, rfl⟩, by decide⟩, ?_⟩
  rintro ⟨⟨a, d⟩, ⟨-, hd⟩, h⟩
  simp only [obsG] at hd; subst hd; revert h; cases a <;> decide

/-! ## A concurrent `δ : G → F` -/

/-- An unguarded transition `G → F`; the source text states no such transition of Fig. 19. -/
def δ : Trans := ⟨7, 6, none⟩

/-- Both transitions, enabledness read at step start (Harel–Naamad). -/
def stepStart (S : CSet) : CSet :=
  let S1 := if β.enabled S then move S β.src β.tgt else S
  if δ.enabled S then move S1 δ.src δ.tgt else S1

/-- `δ` first, then `β` reading the intermediate configuration. -/
def stepSeq (S : CSet) : CSet := (β.fire (δ.fire S).1).1

theorem start_vs_sequential :
    stepStart (ι (.C, .G)) = ι (.B, .F) ∧ stepSeq (ι (.C, .G)) = ι (.C, .F) := by decide

theorem viewA_sufficient_sequential :
    ∀ c : Cfg, cmem 3 (stepSeq (ι c)) = (viewA c == .B) := by decide

theorem viewA_insufficient_start :
    viewA (.C, .G) = viewA (.C, .E) ∧
      cmem 3 (stepStart (ι (.C, .G))) ≠ cmem 3 (stepStart (ι (.C, .E))) := by decide

end Cascade.Correspondence.Harel.Configurations.Counterexamples
