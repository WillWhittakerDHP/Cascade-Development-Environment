import CascadeMemory.Histories.JointReturns.SharedOccurrences
import CascadeMemory.ChoiceSystem.Viability.FormedPresents
import Cascade.Relational


/-!
# Notions of "the same present": keys, continuations, contexts and formation

Four notions of sameness of two presents of a labelled transition system are compared.  Continuation words and blocking
are incomparable (`Examples.Branching.trace_eq_not_block_eq`, `Counterexamples.Deadlock.blockEq_not_traceEq`), equality
of failures implies both (`failEq_traceEq`, `failEq_blockEq`), and key simulation implies equality of failures
(`keySim_failEq`).  Failures are strictly finer than words and blocking together, and the finest equivalence that both
words and blocking refine is none of these where the two are incomparable (`TracesAndBlocking.lean`).

1. **Present answers**: equal under an observation `obs`.
2. **Continuation words**, or traces: the same words can be continued (`TraceEq`).  Equality of words is preserved by
   every synchronous context (`traceEq_sync`; Hoare's traces model).
3. **Compatibility with contexts**: in every environment, the composite can become blocked from one present exactly when
   from the other (`BlockEq`).  Trace equivalence does not give it (`Examples.Branching.trace_eq_not_block_eq`): the
   textbook pair `a.(b+c)` / `a.b + a.c` (Milner 1980; De Nicola–Hennessy testing, 1984) has the same words and
   different refusals.
4. **Key simulation**: equality of a retained key is a simulation, hence, being symmetric, a bisimulation (`KeySim`).
   It gives transport of every continuation with its ending key (`transport_iff_keySim`) and preserves blocking in
   every context (`keySim_blockEq`).  The transported run keeps the word and the ending key, and may visit none of
   the original's presents (`transport_other_presents`, `TransportAtCuts.lean`).

**The key system.**  Under key simulation the system induced on keys (`quot`) has exactly the continuation words and
ending keys (`traces_quot`); without it, it can have a run that no present has
(`Examples.ThreeStates.quot_overpromises`).  On a set of presents closed under steps, key simulation on that set is
transport between its presents (`transportOn_iff_keySimOn`), and it can hold where key simulation fails
(`Examples.ThreeStates.keySimOn_not_keySim`).

**Joining at a key.**  Transport at `κ` is `Cascade.Relational.RightSat κ` for the continuation relation
(`rightSat_iff_keySim`), so `Cascade.Relational.me_of_rightSat` gives the middle exchange (`middleExchange_of_keySim`):
a prefix reaching one present and a continuation from another with the same key join into a history with the
continuation's word and ending key.

**Formation and enabled behaviour.**  Three carriers are kept apart: admissible configurations, formed presents (a
configuration together with an admissible edge) and realized transitions.  A formed present exists at an input exactly
when the configuration is admissible and an edge is enabled (`formed_at_iff`).  Reading configuration questions on
formed presents is `Cascade.Supply.Conservative` exactly when no admissible configuration is deadlocked
(`formed_conservative_iff`); no formed present has a deadlocked configuration (`deadlock_invisible`).  At one input,
with admissible successors, the condition is that no admissible configuration is deadlocked at that input
(`formedAt_conservative_iff`).  The formed presents of all inputs together can keep every admissible configuration
although at one input none is left, also when successors must be admissible
(`formedAdm_conservative_not_at_each_input`).  Conversely, the configurations do not determine what is enabled
(`Examples.Toggle.configurations_do_not_determine_enabling`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Cascade.Answer
open Dynamics.Bisimulation (LTS)

variable {X L : Type}

/-! ## Keys, transport and middle exchange -/

/-- Equality of the key `κ` is a simulation. -/
def KeySim {K : Type} (S : LTS X L) (κ : X → K) : Prop :=
  ∀ x x' a y, κ x = κ x' → S.step a x y → ∃ y', S.step a x' y' ∧ κ y = κ y'

/-- A set of presents closed under steps (for instance the presents reachable from a start). -/
def Closed (S : LTS X L) (P : Set X) : Prop := ∀ x ∈ P, ∀ a y, S.step a x y → y ∈ P

/-- Key simulation **scoped** to a set of presents. -/
def KeySimOn {K : Type} (S : LTS X L) (κ : X → K) (P : Set X) : Prop :=
  ∀ x ∈ P, ∀ x' ∈ P, κ x = κ x' → ∀ a y, S.step a x y → ∃ y', S.step a x' y' ∧ κ y = κ y'

theorem transportOn_of_keySimOn {K : Type} (S : LTS X L) (κ : X → K) {P : Set X} (hc : Closed S P)
    (h : KeySimOn S κ P) {x x' z : X} {w : List L} (hx : x ∈ P) (hx' : x' ∈ P) (hk : κ x = κ x')
    (hr : Dynamics.Runs.Run S x w z) : ∃ z', Dynamics.Runs.Run S x' w z' ∧ κ z = κ z' :=
  (hr.exists_of_matching (r := fun x x' => x ∈ P ∧ x' ∈ P ∧ κ x = κ x') (fun x x' a y ⟨hx, hx', hk⟩ hs =>
    let ⟨y', hs', e⟩ := h x hx x' hx' hk a y hs
    ⟨y', hs', hc _ hx _ _ hs, hc _ hx' _ _ hs', e⟩) ⟨hx, hx', hk⟩).imp fun _ h => ⟨h.1, h.2.2.2⟩

theorem transportOn_iff_keySimOn {K : Type} (S : LTS X L) (κ : X → K) (P : Set X) (hc : Closed S P) :
    (∀ x ∈ P, ∀ x' ∈ P, κ x = κ x' → ∀ (w : List L) (z : X), Dynamics.Runs.Run S x w z →
       ∃ z', Dynamics.Runs.Run S x' w z' ∧ κ z = κ z') ↔ KeySimOn S κ P := by
  refine ⟨fun h x hx x' hx' hk a y hs => ?_, fun h x hx x' hx' hk w z => transportOn_of_keySimOn S κ hc h hx hx' hk⟩
  obtain ⟨z, hr, hz⟩ := h x hx x' hx' hk [a] y (Dynamics.Runs.Run.single hs)
  obtain ⟨y', hs', hr'⟩ := Dynamics.Runs.Run.cons_iff.1 hr
  obtain rfl := Dynamics.Runs.Run.nil_iff.1 hr'
  exact ⟨y', hs', hz⟩

theorem transport_iff_keySim {K : Type} (S : LTS X L) (κ : X → K) :
    (∀ x x' w z, κ x = κ x' → Dynamics.Runs.Run S x w z → ∃ z', Dynamics.Runs.Run S x' w z' ∧ κ z = κ z') ↔
      KeySim S κ := by
  have := transportOn_iff_keySimOn S κ Set.univ fun _ _ _ _ _ => trivial
  simp only [KeySimOn, Set.mem_univ, true_imp_iff] at this
  exact ⟨fun h x x' a y hk => this.1 (fun x x' hk w z => h x x' w z hk) x x' hk a y,
    fun h x x' w z hk => this.2 (fun x x' hk a y => h x x' a y hk) x x' hk w z⟩

/-- The continuation relation: from a present, a word and the key it ends at. -/
def contRel {K : Type} (S : LTS X L) (κ : X → K) (m : X) (c : List L × K) : Prop :=
  ∃ z, Dynamics.Runs.Run S m c.1 z ∧ κ z = c.2

/-- The prefix relation: a starting present and a word, reaching a middle present. -/
def prefixRel (S : LTS X L) (p : X × List L) (m : X) : Prop := Dynamics.Runs.Run S p.1 p.2 m

theorem rightSat_iff_keySim {K : Type} (S : LTS X L) (κ : X → K) :
    Cascade.Relational.RightSat κ (contRel S κ) ↔ KeySim S κ := by
  rw [← transport_iff_keySim]
  constructor
  · intro h x x' w z hk hr
    obtain ⟨z', hr', hz⟩ := h x' x (w, κ z) hk.symm ⟨z, hr, rfl⟩
    exact ⟨z', hr', hz.symm⟩
  · rintro h m m' ⟨w, k⟩ hk ⟨z, hr, rfl⟩
    obtain ⟨z', hr', hz⟩ := h m' m w z hk.symm hr
    exact ⟨z', hr', hz.symm⟩

theorem middleExchange_of_keySim {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) :
    Cascade.Relational.MiddleExchange (prefixRel S) κ (contRel S κ) :=
  Cascade.Relational.me_of_rightSat ((rightSat_iff_keySim S κ).2 h)

/-! ## Continuation words and contexts -/

/-- The words that can be continued from a present. -/
def Traces (S : LTS X L) (x : X) : Set (List L) := {w | ∃ z, Dynamics.Runs.Run S x w z}

/-- Two presents admit the same continuation words. -/
def TraceEq (S : LTS X L) (x x' : X) : Prop := Traces S x = Traces S x'

/-! ## The key system -/

/-- The system induced on keys: a key step exists when some present with that key steps to one with the
other key. -/
def quot {K : Type} (S : LTS X L) (κ : X → K) : LTS K L :=
  ⟨fun a k k' => ∃ x y, κ x = k ∧ S.step a x y ∧ κ y = k'⟩

theorem run_quot_of_run {K : Type} (S : LTS X L) (κ : X → K) {x z : X} {w : List L}
    (h : Dynamics.Runs.Run S x w z) :
    Dynamics.Runs.Run (quot S κ) (κ x) w (κ z) := by
  obtain ⟨_, h, rfl⟩ := h.exists_of_matching (T := quot S κ) (r := fun x k => κ x = k)
    (fun x _ a x' e hs => ⟨_, ⟨x, x', e, hs, rfl⟩, rfl⟩) rfl
  exact h

theorem lift_of_keySim {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) {x : X} {w : List L}
    {k : K} (hr : Dynamics.Runs.Run (quot S κ) (κ x) w k) : ∃ z, Dynamics.Runs.Run S x w z ∧ κ z = k :=
  Dynamics.Runs.Run.exists_of_matching (S := quot S κ) (r := fun k x => κ x = k) (fun _ x a _ e ⟨u, v, hu, hs, hv⟩ =>
    (h u x a v (hu.trans e.symm) hs).imp fun _ h => ⟨h.1, h.2.symm.trans hv⟩) hr rfl

theorem traces_quot {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) (x : X) (w : List L) (k : K) :
    (∃ z, Dynamics.Runs.Run S x w z ∧ κ z = k) ↔ Dynamics.Runs.Run (quot S κ) (κ x) w k := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact run_quot_of_run S κ hz
  · exact lift_of_keySim S κ h

namespace Examples.ThreeStates

/-! Presents `A, B, C` (`0, 1, 2`) with steps `A ↦ A`, `B ↦ C`, `C ↦ C`, and keys `A, B ↦ 0`, `C ↦ 1`. -/

def S : LTS (Fin 3) Unit := ⟨fun _ x y => y = if x = 0 then 0 else 2⟩
def κ : Fin 3 → Fin 2 := fun x => if x = 2 then 1 else 0

theorem quot_overpromises :
    Dynamics.Runs.Run (quot S κ) (κ 0) [()] 1 ∧ ¬ ∃ z, Dynamics.Runs.Run S 0 [()] z ∧ κ z = 1 := by
  refine ⟨Dynamics.Runs.Run.single ⟨1, 2, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨z, hz, hk⟩
  obtain ⟨y, hy, hr⟩ := Dynamics.Runs.Run.cons_iff.1 hz
  rw [Dynamics.Runs.Run.nil_iff] at hr; subst hr
  simp only [S] at hy; subst hy
  simp [κ] at hk

theorem not_keySim : ¬ KeySim S κ ∧ TraceEq S 0 1 := by
  refine ⟨fun h => quot_overpromises.2 (lift_of_keySim S κ h quot_overpromises.1), ?_⟩
  ext w
  simp only [Traces, Set.mem_ofPred_eq]
  have : ∀ x : Fin 3, ∀ w : List Unit, ∃ z, Dynamics.Runs.Run S x w z := by
    intro x w
    induction w generalizing x with
    | nil => exact ⟨x, Dynamics.Runs.Run.nil x⟩
    | cons a w ih =>
      obtain ⟨z, hz⟩ := ih (if x = 0 then 0 else 2)
      exact ⟨z, Dynamics.Runs.Run.cons rfl hz⟩
  exact ⟨fun _ => this 1 w, fun _ => this 0 w⟩

end Examples.ThreeStates

theorem traceEq_sync {Y : Type} (S : LTS X L) (E : LTS Y L) (A B : L → Prop)
    [DecidablePred A] [DecidablePred B] {x x' : X} (h : TraceEq S x x') (e : Y) :
    TraceEq (JointReturns.sync S E A B) (x, e) (x', e) := by
  ext w
  simp only [Traces, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z, f⟩, hr⟩
    obtain ⟨r1, r2⟩ := (JointReturns.run_sync_iff S E A B).1 hr
    have : JointReturns.proj A w ∈ Traces S x' := h ▸ ⟨z, r1⟩
    obtain ⟨z', r1'⟩ := this
    exact ⟨(z', f), (JointReturns.run_sync_iff S E A B).2 ⟨r1', r2⟩⟩
  · rintro ⟨⟨z, f⟩, hr⟩
    obtain ⟨r1, r2⟩ := (JointReturns.run_sync_iff S E A B).1 hr
    have : JointReturns.proj A w ∈ Traces S x := h.symm ▸ ⟨z, r1⟩
    obtain ⟨z', r1'⟩ := this
    exact ⟨(z', f), (JointReturns.run_sync_iff S E A B).2 ⟨r1', r2⟩⟩

/-- Every label is synchronized. -/
def full : L → Prop := fun _ => True

instance : DecidablePred (full : L → Prop) := fun _ => isTrue trivial

/-- The environment still offers something, but nothing can happen jointly. -/
def Blocked {Y : Type} (S : LTS X L) (E : LTS Y L) (p : X × Y) : Prop :=
  (∃ a f, E.step a p.2 f) ∧ ∀ a q, ¬ (JointReturns.sync S E full full).step a p q

/-- From this joint present the composite can become blocked. -/
def CanBlock {Y : Type} (S : LTS X L) (E : LTS Y L) (p : X × Y) : Prop :=
  ∃ w q, Dynamics.Runs.Run (JointReturns.sync S E full full) p w q ∧ Blocked S E q

/-- Two presents are indistinguishable by blocking in every environment over the label type. -/
def BlockEq (S : LTS X L) (x x' : X) : Prop :=
  ∀ (Y : Type) (E : LTS Y L) (e : Y), CanBlock S E (x, e) ↔ CanBlock S E (x', e)

theorem sync_full_step {Y : Type} (S : LTS X L) (E : LTS Y L) (p q : X × Y) (a : L) :
    (JointReturns.sync S E full full).step a p q ↔ S.step a p.1 q.1 ∧ E.step a p.2 q.2 := by
  simp [JointReturns.sync, full]

/-! ## Failures -/

/-- `z` refuses every label in `R`. -/
def Refuses (S : LTS X L) (z : X) (R : Set L) : Prop := ∀ a ∈ R, ∀ y, ¬ S.step a z y

/-- Failures: a word that can be continued, with a set of labels refused where it ends (CSP's failures model).  No step
here is internal, so divergence is not expressed. -/
def Failures (S : LTS X L) (x : X) : Set (List L × Set L) :=
  {p | ∃ z, Dynamics.Runs.Run S x p.1 z ∧ Refuses S z p.2}

/-- Two presents have the same failures. -/
def FailEq (S : LTS X L) (x x' : X) : Prop := Failures S x = Failures S x'

theorem failEq_traceEq {S : LTS X L} {x x' : X} (h : FailEq S x x') : TraceEq S x x' := by
  ext w
  constructor
  · rintro ⟨z, hz⟩
    have : (w, (∅ : Set L)) ∈ Failures S x' := h ▸ ⟨z, hz, fun a ha => ha.elim⟩
    obtain ⟨z', hz', -⟩ := this; exact ⟨z', hz'⟩
  · rintro ⟨z, hz⟩
    have : (w, (∅ : Set L)) ∈ Failures S x := h.symm ▸ ⟨z, hz, fun a ha => ha.elim⟩
    obtain ⟨z', hz', -⟩ := this; exact ⟨z', hz'⟩

theorem failEq_blockEq {S : LTS X L} {x x' : X} (h : FailEq S x x') : BlockEq S x x' := by
  have one : ∀ x x', FailEq S x x' → ∀ (Y : Type) (E : LTS Y L) (e : Y),
      CanBlock S E (x, e) → CanBlock S E (x', e) := by
    intro x x' h Y E e ⟨w, ⟨z, f⟩, hr, hb⟩
    obtain ⟨r1, r2⟩ := (JointReturns.run_sync_iff S E full full).1 hr
    rw [JointReturns.proj_of_all full (fun _ _ => trivial)] at r1 r2
    have href : Refuses S z {a | ∃ f', E.step a f f'} := by
      rintro a ⟨f', hf'⟩ y hy
      exact hb.2 a (y, f') ((sync_full_step S E _ _ a).2 ⟨hy, hf'⟩)
    have : (w, {a | ∃ f', E.step a f f'}) ∈ Failures S x' := h ▸ ⟨z, r1, href⟩
    obtain ⟨z', r1', href'⟩ := this
    refine ⟨w, (z', f), (JointReturns.run_sync_iff S E full full).2 ?_, hb.1, ?_⟩
    · rw [JointReturns.proj_of_all full (fun _ _ => trivial)]; exact ⟨r1', r2⟩
    · rintro a ⟨y, f'⟩ hs
      rw [sync_full_step] at hs
      exact href' a ⟨f', hs.2⟩ y hs.1
  intro Y E e
  exact ⟨one x x' h Y E e, one x' x h.symm Y E e⟩

theorem keySim_failEq {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) {x x' : X}
    (hk : κ x = κ x') : FailEq S x x' := by
  have one : ∀ x x', κ x = κ x' → Failures S x ⊆ Failures S x' := by
    rintro x x' hk ⟨w, R⟩ ⟨z, hz, href⟩
    obtain ⟨z', hz', hkz⟩ := (transport_iff_keySim S κ).2 h x x' w z hk hz
    refine ⟨z', hz', fun a ha y hy => ?_⟩
    obtain ⟨y', hy', -⟩ := h z' z a y hkz.symm hy
    exact href a ha y' hy'
  exact Set.Subset.antisymm (one x x' hk) (one x' x hk.symm)

theorem keySim_blockEq {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) {x x' : X}
    (hk : κ x = κ x') : BlockEq S x x' := failEq_blockEq (keySim_failEq S κ h hk)

namespace Examples.Branching

/-! The pair `a.(b + c)` (from `0`) and `a.b + a.c` (from `5`).  Labels `0 = a`, `1 = b`, `2 = c`. -/

def edges : List (Fin 7 × Fin 3 × Fin 7) :=
  [(0, 0, 1), (1, 1, 2), (1, 2, 3), (5, 0, 6), (5, 0, 4), (6, 1, 2), (4, 2, 3)]

def S : LTS (Fin 7) (Fin 3) := ⟨fun a x y => (x, a, y) ∈ edges⟩

instance (x : Fin 7) (a : Fin 3) (y : Fin 7) : Decidable (S.step a x y) :=
  inferInstanceAs (Decidable ((x, a, y) ∈ edges))

def rank : Fin 7 → ℕ := fun x => if x = 0 ∨ x = 5 then 2 else if x = 2 ∨ x = 3 then 0 else 1

theorem rank_step : ∀ x a y, S.step a x y → rank y < rank x := by decide

theorem length_le {x z : Fin 7} {w : List (Fin 3)} (h : Dynamics.Runs.Run S x w z) : w.length ≤ rank x := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons hs _ ih => have := rank_step _ _ _ hs; simp; omega

theorem traces_one (x : Fin 7) (a : Fin 3) : [a] ∈ Traces S x ↔ ∃ y, S.step a x y := by
  simp [Traces, Dynamics.Runs.Run.cons_iff, Dynamics.Runs.Run.nil_iff]

theorem traces_two (x : Fin 7) (a b : Fin 3) :
    [a, b] ∈ Traces S x ↔ ∃ y z, S.step a x y ∧ S.step b y z := by
  simp only [Traces, Set.mem_ofPred_eq, Dynamics.Runs.Run.cons_iff, Dynamics.Runs.Run.nil_iff]
  constructor
  · rintro ⟨z, y, h1, z', h2, rfl⟩; exact ⟨y, z', h1, h2⟩
  · rintro ⟨y, z, h1, h2⟩; exact ⟨z, y, h1, z, h2, rfl⟩

theorem trace_eq : TraceEq S 0 5 := by
  ext w
  match w with
  | [] => exact ⟨fun _ => ⟨5, Dynamics.Runs.Run.nil 5⟩, fun _ => ⟨0, Dynamics.Runs.Run.nil 0⟩⟩
  | [a] => rw [traces_one, traces_one]; fin_cases a <;> decide
  | [a, b] => rw [traces_two, traces_two]; fin_cases a <;> fin_cases b <;> decide
  | a :: b :: c :: w =>
    constructor
    · rintro ⟨z, h⟩; have := length_le h; simp [rank] at this
    · rintro ⟨z, h⟩; have := length_le h; simp [rank] at this

/-- An environment that offers `a` and then only `b`. -/
def E : LTS (Fin 3) (Fin 3) := ⟨fun a e f => (e = 0 ∧ a = 0 ∧ f = 1) ∨ (e = 1 ∧ a = 1 ∧ f = 2)⟩

instance (e : Fin 3) (a : Fin 3) (f : Fin 3) : Decidable (E.step a e f) := by
  unfold E; infer_instance

/-- The joint presents reachable from `(0, 0)`. -/
def reach0 : List (Fin 7 × Fin 3) := [(0, 0), (1, 1), (2, 2)]

theorem reach0_closed : ∀ p ∈ reach0, ∀ (a : Fin 3) (q : Fin 7 × Fin 3),
    S.step a p.1 q.1 ∧ E.step a p.2 q.2 → q ∈ reach0 := by decide

theorem not_blocked_reach0 : ∀ p ∈ reach0,
    ¬ ((∃ a f, E.step a p.2 f) ∧ ∀ a (q : Fin 7 × Fin 3), ¬ (S.step a p.1 q.1 ∧ E.step a p.2 q.2)) := by
  decide

theorem trace_eq_not_block_eq : TraceEq S 0 5 ∧ CanBlock S E (5, 0) ∧ ¬ CanBlock S E (0, 0) := by
  refine ⟨trace_eq, ⟨[0], (4, 1), Dynamics.Runs.Run.single ((sync_full_step S E _ _ _).2 ⟨by decide, by decide⟩),
    ⟨⟨1, 2, by decide⟩, fun a q hs => ?_⟩⟩, ?_⟩
  · rw [sync_full_step] at hs
    revert hs; revert q; revert a; decide
  · rintro ⟨w, q, hr, hb⟩
    have hq : q ∈ reach0 := by
      have : ∀ p q (w : List (Fin 3)), Dynamics.Runs.Run (JointReturns.sync S E full full) p w q →
          p ∈ reach0 → q ∈ reach0 := by
        intro p q w h
        induction h with
        | nil => exact id
        | cons hs _ ih =>
          intro hp; exact ih (reach0_closed _ hp _ _ ((sync_full_step S E _ _ _).1 hs))
      exact this _ _ _ hr (by decide)
    apply not_blocked_reach0 q hq
    exact ⟨hb.1, fun a q' h => hb.2 a q' ((sync_full_step S E _ _ _).2 h)⟩

end Examples.Branching

/-! ## Formation, enabled operation and realized change -/

/-! An organization's admissible configurations and its admissible edges at inputs are a relational
system `Cascade.ChoiceSystem.Viability.FormedPresents.Sys`: `adm` and the input-indexed `step`. -/

open ChoiceSystem.Viability.FormedPresents (Sys)

variable {I : Type}

/-- Formed presents: an admissible configuration together with an admissible edge. -/
def formed (F : Sys X I) : Set (X × I × X) := {e | e.1 ∈ F.adm ∧ F.step e.1 e.2.1 e.2.2}

/-- An admissible configuration with no enabled edge. -/
def Deadlocked (F : Sys X I) (x : X) : Prop := x ∈ F.adm ∧ ∀ i y, ¬ F.step x i y

theorem formed_at_iff (F : Sys X I) (x : X) (i : I) :
    (∃ y, (x, i, y) ∈ formed F) ↔ x ∈ F.adm ∧ ∃ y, F.step x i y := by
  simp [formed]

theorem formed_conservative_iff (F : Sys X I) :
    Cascade.Supply.Conservative F.adm (formed F) (fun e => e.1) ↔ ∀ x ∈ F.adm, ¬ Deadlocked F x := by
  constructor
  · rintro h x hx ⟨-, hd⟩
    rw [Cascade.Supply.Conservative] at h
    obtain ⟨⟨x', i, y⟩, ⟨-, he⟩, rfl⟩ := (h ▸ hx : x ∈ (fun e : X × I × X => e.1) '' formed F)
    exact hd i y he
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨e, he, rfl⟩; exact he.1
    · intro x hx
      by_contra hn
      apply h x hx ⟨hx, fun i y he => hn ⟨(x, i, y), ⟨hx, he⟩, rfl⟩⟩

open Classical in
theorem deadlock_invisible (F : Sys X I) :
    Field (formed F) (fun e => decide (Deadlocked F e.1)) ⊆ {false} := by
  rintro b ⟨e, he, rfl⟩
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not]
  exact fun hd => hd.2 e.2.1 e.2.2 he.2

namespace Examples.Toggle

open ChoiceSystem.Viability.FormedPresents.Examples.AdmittedConditions (T₅)

/-- Two configurations, one input.  In `T₅` both configurations can move; in `F₂` configuration `true` is deadlocked. -/
def F₂ : Sys Bool Unit := ⟨Set.univ, fun x _ y => x = false ∧ y = true⟩

open Classical in
theorem configurations_do_not_determine_enabling :
    T₅.adm = F₂.adm ∧ (∃ y, T₅.step true () y) ∧ ¬ (∃ y, F₂.step true () y) ∧
      Field F₂.adm (fun x => decide (Deadlocked F₂ x)) = {true, false} ∧
      Field (formed F₂) (fun e => decide (Deadlocked F₂ e.1)) = {false} := by
  have hd : Deadlocked F₂ «true» := ⟨trivial, fun _ _ h => by simp [F₂] at h⟩
  have hnd : ¬ Deadlocked F₂ «false» := fun h => h.2 () true ⟨rfl, rfl⟩
  refine ⟨rfl, ⟨false, rfl⟩, fun ⟨y, h⟩ => by simp [F₂] at h, ?_, ?_⟩
  · ext b
    simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, -, rfl⟩; by_cases h : Deadlocked F₂ x <;> simp [h]
    · rintro (rfl | rfl)
      · exact ⟨true, trivial, by simp [hd]⟩
      · exact ⟨false, trivial, by simp [hnd]⟩
  · apply Set.Subset.antisymm (deadlock_invisible F₂)
    rintro b rfl
    exact ⟨(false, (), true), ⟨trivial, rfl, rfl⟩, by simp [hnd]⟩

end Examples.Toggle

/-! ## Key simulation on a set of presents, and formation at one input -/

theorem Examples.ThreeStates.keySimOn_not_keySim : Closed S {0} ∧ KeySimOn S κ {0} ∧ ¬ KeySim S κ := by
  refine ⟨?_, ?_, not_keySim.1⟩
  · rintro _ rfl _ _ rfl; rfl
  · rintro _ rfl _ rfl _ _ y h; exact ⟨y, h, rfl⟩

/-- Formed presents whose successor is admissible. -/
def formedAdm (F : Sys X I) : Set (X × I × X) :=
  {e | e.1 ∈ F.adm ∧ F.step e.1 e.2.1 e.2.2 ∧ e.2.2 ∈ F.adm}

/-- Deadlock **at one input**: no admissible successor. -/
def DeadlockedAt (F : Sys X I) (i : I) (x : X) : Prop := x ∈ F.adm ∧ ∀ y, F.step x i y → y ∉ F.adm

theorem formedAt_conservative_iff (F : Sys X I) (i : I) :
    Cascade.Supply.Conservative F.adm {e | e ∈ formedAdm F ∧ e.2.1 = i} (fun e => e.1) ↔
      ∀ x ∈ F.adm, ¬ DeadlockedAt F i x := by
  constructor
  · rintro h x hx ⟨-, hd⟩
    rw [Cascade.Supply.Conservative] at h
    obtain ⟨⟨x', i', y⟩, ⟨⟨-, he, hy⟩, rfl⟩, rfl⟩ :=
      (h ▸ hx : x ∈ (fun e : X × I × X => e.1) '' {e | e ∈ formedAdm F ∧ e.2.1 = i})
    exact hd y he hy
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨e, ⟨he, -⟩, rfl⟩; exact he.1
    · intro x hx
      by_contra hn
      apply h x hx ⟨hx, fun y he hy => hn ⟨(x, i, y), ⟨⟨hx, he, hy⟩, rfl⟩, rfl⟩⟩

theorem formedAdm_conservative_not_at_each_input :
    let F : Sys Bool Bool := ⟨{false}, fun x i y => x = false ∧ i = true ∧ y = false⟩
    formed F = formedAdm F ∧ Supply.Conservative F.adm (formedAdm F) (fun e => e.1) ∧
      ¬ Supply.Conservative F.adm {e | e ∈ formedAdm F ∧ e.2.1 = false} (fun e => e.1) := by
  intro F
  refine ⟨?_, ?_, fun h => (formedAt_conservative_iff F false).1 h false rfl ⟨rfl, by simp [F]⟩⟩
  · exact Set.ext fun e => ⟨fun h => ⟨h.1, h.2, h.2.2.2⟩, fun h => ⟨h.1, h.2.1⟩⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨e, he, rfl⟩; exact he.1
    · rintro _ rfl; exact ⟨(false, true, false), ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩

end Cascade.Histories.Equivalence
