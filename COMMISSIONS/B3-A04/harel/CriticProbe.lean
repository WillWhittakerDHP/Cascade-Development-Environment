import Cascade.Correspondence.Harel
import Cascade.Sufficiency
import Mathlib.Data.Fintype.Prod

/-!
# B3-A04 critic probes (independent; nothing adopted)

The investigator's `Config.lean` is not in the foundation's lake project, so the few definitions
needed are copied verbatim (`Y19`, modes, `ι`, `enc`, `Trans`, `β`, `stepβ`, the questions).

* **P1 (occurrence model).**  Domain elements are *occurrences* `(situation, aspect)` of one
  bearer; `μ(x)` is the set of occurrences in which the bearer is in `x`.  This is a Harel model.
  Its root meaning is the *free* product of the per-component marginals: it contains a pair whose
  configuration `(B, G)` no situation realizes (`occ_mixed_value`).  The bearer's simultaneous
  conditions are the *diagonal* (same-situation) values (`occ_diagonal`).  Simultaneity is
  supplied by identifying the situation, not by Harel's model semantics.
* **P2 (situations as elements).**  Putting situations themselves into `μ` is not a model at all:
  disjointness fails (`sit_not_disjoint`).  The obstruction is disjointness, not emptiness of `Y`.
* **P3 (tag-dependence).**  `means_root_iff` uses the tag model's exactly-one-element `μ`: a legal
  model with `μ(G) = ∅` loses two configurations (`gap_loses_configs`), and one with two elements in
  `μ(B)` has nine root values for six configurations (`dup_more_values`).
* **P4 (generic lift).**  A Cascade value step defined uniformly from transition data
  (`liftV`) commutes with the source step for *every* sibling transition with an atomic or absent
  guard (`liftV_commutes_guarded`, `liftV_commutes_free`), and agrees with the investigator's `opV` (`liftV_β_eq_opV`).
* **P5 (result vs present).**  On the `A`-evidence family the after-`β` question coincides with
  the present question `in(G)` (`afterB_eq_inG_on_ΓA`); the two families of
  `same_present_different_results` differ in a present answer (`present_G_fields_differ`).
* **P6 (status).**  If the status includes whether the event `β` occurs (Harel–Naamad), the result
  is not a function of the configuration (`result_not_function_of_cfg`).
* **P7 (step-start choice, hypothetical `δ : G → F`).**  With a concurrent `D`-move in the same step,
  reading the guard at step start and sequential reading give different configurations
  (`start_vs_sequential`); under the sequential reading `viewA` is sufficient
  (`viewA_sufficient_sequential`).  `δ` is NOT a text-stated transition of Fig. 19.
-/

namespace Cascade.B3A04.Critic

open Cascade Cascade.FinHigraph Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## Copied definitions (verbatim from `Config.lean`) -/

def Y19 : FinHigraph 8 where
  sub x := match x.val with
    | 0 => [1, 2]
    | 1 => [3, 4]
    | 2 => [5, 6, 7]
    | _ => []
  comp x y := if x.val = 0 ∧ y.val = 2 then 1 else 0
  edge := [(3, 4), (6, 7), (6, 5), (4, 3)]

theorem Y19_acyclic : Y19.acyclicCheck = true := by decide

inductive AMode | B | C
  deriving DecidableEq, Repr
inductive DMode | E | F | G
  deriving DecidableEq, Repr
instance : Fintype AMode := ⟨{.B, .C}, by intro x; cases x <;> simp⟩
instance : Fintype DMode := ⟨{.E, .F, .G}, by intro x; cases x <;> simp⟩
def AMode.blob : AMode → Fin 8 | .B => 3 | .C => 4
def DMode.blob : DMode → Fin 8 | .E => 5 | .F => 6 | .G => 7
abbrev Cfg := AMode × DMode

abbrev CSet := Fin 256
def cmem (x : Fin 8) (S : CSet) : Bool := S.val.testBit x.val
def ι (c : Cfg) : CSet :=
  ⟨1 + 2 + 4 + 2 ^ c.1.blob.val + 2 ^ c.2.blob.val, by
    rcases c with ⟨a, d⟩; cases a <;> cases d <;> decide⟩
def inState (x : Fin 8) (c : Cfg) : Bool := cmem x (ι c)
def enc (c : Cfg) : Value (Fin 8) := .tup [.atom c.1.blob, .atom c.2.blob]

structure Trans where
  src : Fin 8
  tgt : Fin 8
  guard : Option (Fin 8)
def Trans.enabled (t : Trans) (S : CSet) : Bool :=
  cmem t.src S && (match t.guard with | none => true | some g => cmem g S)
def move (S : CSet) (a b : Fin 8) : CSet :=
  ⟨((S.val ^^^ 2 ^ a.val) ||| 2 ^ b.val) % 256, Nat.mod_lt _ (by decide)⟩
def Trans.fire (t : Trans) (S : CSet) : CSet × Bool :=
  if t.enabled S then (move S t.src t.tgt, true) else (S, false)
def β : Trans := ⟨4, 3, some 7⟩
def stepβ : Cfg → Cfg × Bool
  | (.C, .G) => ((.B, .G), true)
  | c => (c, false)
def opV : Value (Fin 8) → Value (Fin 8) × Bool
  | .tup [.atom a, .atom d] =>
      if a = 4 ∧ d = 7 then (.tup [.atom 3, .atom d], true) else (.tup [.atom a, .atom d], false)
  | v => (v, false)
def viewA (c : Cfg) : AMode := c.1
def inB (c : Cfg) : Bool := c.1 == .B
def afterB (c : Cfg) : Bool := inB (stepβ c).1
def obsC (c : Cfg) : Prop := c.1 = .C
def obsG (c : Cfg) : Prop := c.2 = .G
instance : DecidablePred obsC := fun c => by unfold obsC; infer_instance
instance : DecidablePred obsG := fun c => by unfold obsG; infer_instance
def ΓA : Set Cfg := restrict Set.univ obsC

/-! ## P1. Occurrence model: the bearer's situations as tagged occurrences -/

/-- Two situations of the one bearer. -/
def cond0 : Fin 2 → Cfg
  | 0 => (.B, .E)
  | 1 => (.C, .G)

/-- `μ(x)`: the occurrences `(w, aspect)` in which the bearer is in `x`; aspect `false` for the
`A`-component, `true` for the `D`-component. -/
def occ (x : Fin 8) : List (Fin 2 × Bool) :=
  (List.finRange 2).filterMap (fun w => if (cond0 w).1.blob = x then some (w, false) else none) ++
  (List.finRange 2).filterMap (fun w => if (cond0 w).2.blob = x then some (w, true) else none)

/-- A genuine Harel model (disjoint on distinct atomic blobs). -/
theorem occ_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ occ x, d ∉ occ y := by decide

theorem occ_root :
    ordMeaning Y19 occ 0 =
      [.tup [.atom (0, false), .atom (0, true)], .tup [.atom (1, false), .atom (0, true)],
       .tup [.atom (0, false), .atom (1, true)], .tup [.atom (1, false), .atom (1, true)]] := by
  decide

/-- **The free product.**  The root means a value made of the `A`-occurrence of situation 0
(in `B`) and the `D`-occurrence of situation 1 (in `G`): configuration `(B, G)`, which the bearer
is in at no situation. -/
theorem occ_mixed_value :
    OrdMeans Y19 occ 0 (.tup [.atom (0, false), .atom (1, true)]) ∧
      (∀ w, cond0 w ≠ (.B, .G)) := by
  refine ⟨(mem_ordMeaning Y19 occ Y19_acyclic 0 _).mp (by rw [occ_root]; decide), ?_⟩
  decide

/-- **The diagonal is the bearer's conditions.**  The root values whose two occurrences belong to
one situation are exactly one per situation. -/
theorem occ_diagonal :
    (ordMeaning Y19 occ 0).filter (fun v => match v with
      | .tup [.atom p, .atom q] => decide (p.1 = q.1)
      | _ => false) =
      [.tup [.atom (0, false), .atom (0, true)], .tup [.atom (1, false), .atom (1, true)]] := by
  decide

/-! ## P2. Situations themselves as domain elements -/

def sit (x : Fin 8) : List (Fin 2) :=
  (List.finRange 2).filter (fun w => (cond0 w).1.blob = x || (cond0 w).2.blob = x)

/-- Not a model: a situation lies in `μ` of two distinct atomic blobs. -/
theorem sit_not_disjoint : ∃ x y : Fin 8, Y19.sub x = [] ∧ Y19.sub y = [] ∧ x ≠ y ∧
    ∃ d ∈ sit x, d ∈ sit y := ⟨3, 5, rfl, rfl, by decide, 0, by decide, by decide⟩

/-! ## P3. The root/configuration bijection depends on the tag model -/

def gap (x : Fin 8) : List (Fin 8) := if x = 7 then [] else [x]

theorem gap_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ gap x, d ∉ gap y := by decide

/-- A legal model with `μ(G) = ∅`: the root has four values, and `(C, G)` — the one case in which
`β` fires — has none. -/
theorem gap_loses_configs :
    (ordMeaning Y19 gap 0).length = 4 ∧ enc (.C, .G) ∉ ordMeaning Y19 gap 0 := by decide

def dup (x : Fin 8) : List (Fin 8 × Bool) := (x, false) :: (if x = 3 then [(3, true)] else [])

theorem dup_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ dup x, d ∉ dup y := by decide

theorem dup_more_values : (ordMeaning Y19 dup 0).length = 9 := by decide

/-! ## P4. A step lifted uniformly from transition data -/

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
/-- **Uniform commutation, guarded**: for every sibling transition with an atomic `in(g)` guard,
the lifted value step and the source step agree through `ι`/`enc`, labels included. -/
theorem liftV_commutes_guarded : ∀ (s t g : Fin 8) (c : Cfg),
    sibling s t = true → atomicGuard (some g) = true → Commutes ⟨s, t, some g⟩ c := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Uniform commutation, unguarded.** -/
theorem liftV_commutes_free : ∀ (s t : Fin 8) (c : Cfg),
    sibling s t = true → Commutes ⟨s, t, none⟩ c := by
  decide +kernel

theorem liftV_β_eq_opV (c : Cfg) : liftV β (enc c) = opV (enc c) := by
  revert c; decide

/-- …but the uniform lift is guard-blind to non-atomic `in(x)`: `in(D)` holds in every
configuration, yet no entry of a root value is `D`. -/
theorem liftV_nonatomic_guard_wrong :
    (Trans.fire ⟨4, 3, some 2⟩ (ι (.C, .E))).2 = true ∧
      (liftV ⟨4, 3, some 2⟩ (enc (.C, .E))).2 = false := by decide

/-! ## P5. On the `A`-evidence family the result question is a present question -/

theorem afterB_eq_inG_on_ΓA : ∀ c ∈ ΓA, afterB c = inState 7 c := by
  rintro ⟨a, d⟩ ⟨-, h⟩
  simp only [obsC] at h; subst h; revert d; decide

theorem results_field_eq_present_field : Answer.Field ΓA afterB = Answer.Field ΓA (inState 7) :=
  Field.congr afterB_eq_inG_on_ΓA

/-- The two families of `same_present_different_results` do *not* have the same present answers:
the present question `in(G)` is open on one and determined on the other. -/
theorem present_G_fields_differ :
    false ∈ Answer.Field ΓA (inState 7) ∧
      false ∉ Answer.Field (restrict ΓA obsG) (inState 7) := by
  refine ⟨⟨(.C, .E), ⟨trivial, rfl⟩, by decide⟩, ?_⟩
  rintro ⟨⟨a, d⟩, ⟨-, hd⟩, h⟩
  simp only [obsG] at hd; subst hd; revert h; cases a <;> decide

/-! ## P6. Status: whether the event occurs is not part of the configuration -/

/-- A status: a configuration and whether event `β` occurs in this step. -/
def stepS (s : Cfg × Bool) : Cfg := if s.2 then (stepβ s.1).1 else s.1

theorem result_not_function_of_cfg :
    ¬ ∃ q' : Cfg → Bool, ∀ s : Cfg × Bool, inB (stepS s) = q' s.1 := by
  rintro ⟨q', h⟩
  have h1 := h ((.C, .G), true); have h2 := h ((.C, .G), false)
  rw [← h1] at h2; exact absurd h2 (by decide)

/-! ## P7. The step-start choice, with a hypothetical concurrent `δ : G → F` -/

/-- HYPOTHETICAL: not a text-stated transition of Fig. 19. -/
def δ : Trans := ⟨7, 6, none⟩

/-- Both transitions, enabledness read at step start (Harel–Naamad). -/
def stepStart (S : CSet) : CSet :=
  let S1 := if β.enabled S then move S β.src β.tgt else S
  if δ.enabled S then move S1 δ.src δ.tgt else S1

/-- `δ` first, then `β` reading the intermediate configuration. -/
def stepSeq (S : CSet) : CSet := (β.fire (δ.fire S).1).1

theorem start_vs_sequential :
    stepStart (ι (.C, .G)) = ι (.B, .F) ∧ stepSeq (ι (.C, .G)) = ι (.C, .F) := by decide

/-- Under the sequential reading, "in `B` after the step?" factors through `A`'s mode alone. -/
theorem viewA_sufficient_sequential :
    ∀ c : Cfg, cmem 3 (stepSeq (ι c)) = (viewA c == .B) := by decide

/-- Under the step-start reading it does not. -/
theorem viewA_insufficient_start :
    viewA (.C, .G) = viewA (.C, .E) ∧
      cmem 3 (stepStart (ι (.C, .G))) ≠ cmem 3 (stepStart (ι (.C, .E))) := by decide

end Cascade.B3A04.Critic

#print axioms Cascade.B3A04.Critic.occ_mixed_value
#print axioms Cascade.B3A04.Critic.liftV_commutes_guarded
#print axioms Cascade.B3A04.Critic.liftV_commutes_free
#print axioms Cascade.B3A04.Critic.liftV_β_eq_opV
#print axioms Cascade.B3A04.Critic.occ_diagonal
#print axioms Cascade.B3A04.Critic.dup_more_values
#print axioms Cascade.B3A04.Critic.start_vs_sequential
#print axioms Cascade.B3A04.Critic.present_G_fields_differ
#print axioms Cascade.B3A04.Critic.viewA_sufficient_sequential
