import COMMISSIONS.«B3-A10».histories.Joint
import Cascade.Relational

open Research.B048.OrderedCuts (proj proj_of_all)


/-!
# B3-A10 · A ladder of "the same present": keys, continuations, contexts and formation

Nothing here is adopted.  This module imports locked N-r2 and Mathlib.

The word *state* is asked to do several jobs at once.  Each job is a **consumer**, and each consumer
induces its own notion of when two presents are the same.  The module proves that these notions are
different, so no single one can define every use of the word by fiat.  **They form a lattice, not a
ladder** (correction after the critique): continuation words and blocking are incomparable
(`Branching.trace_eq_not_block_eq`; the critic's `Deadlock.blockEq_not_traceEq`), failures lie above
both (`failEq_traceEq`, `failEq_blockEq`), and key simulation lies above failures (`keySim_failEq`).

1. **Present answers**: equal under an observation `obs`.
2. **Continuation words**: the same words can be continued (`TraceEq`).  This is enough for every
   continuation question in every synchronous context (`traceEq_sync`): trace sets are compositional
   (Hoare's traces model).
3. **Compatibility with contexts**: in every environment, the composite can become blocked from one
   present exactly when from the other (`BlockEq`).  Trace equivalence does not give it
   (`Branching.trace_eq_not_block_eq`): the textbook pair `a.(b+c)` / `a.b + a.c` (Milner 1980;
   De Nicola–Hennessy testing, 1984) has the same words and different refusals.
4. **Key simulation**: equality of a retained key is a simulation (`KeySim`).  It gives transport of
   every continuation with its ending key (`transport_iff_keySim`) and preserves blocking in every
   context (`keySim_blockEq`).

**Transfer of the preparation's transport criterion.**  `History/TransportCriterion.lean` proved, on
the historical timed `Hist`, that `TransportData` is equivalent to `KeySim` for constant-segment
dynamics with free waiting.  In the untimed setting the equivalence holds with no premise
(`transport_iff_keySim`); the timed premises were about segments, not about keys.  The preparation's
`History/Keyed.lean` identified joining at a key with Book I's middle exchange.  Here the identity is
a direct use of N-r2: transport at `κ` *is* `Cascade.Relational.RightSat κ` for the continuation
relation (`rightSat_iff_transport`), so N-r2's `me_of_rightSat` delivers the middle exchange
(`middleExchange_of_keySim`): a prefix reaching one present and a continuation from another with the
same key join into a history with the continuation's word and ending key.

**Formation and enabled behaviour** (the `CoupledFormation` junction; PA-B04, PA-G01).  Three
carriers are kept apart: admissible configurations, formed presents (a configuration together with an
admissible edge) and realized transitions.  A formed present exists at an input exactly when the
configuration is admissible and an edge is enabled (`formed_at_iff`).  Reading configuration
questions on formed presents is Book I-conservative exactly when no admissible configuration is
deadlocked (`formed_conservative_iff`, through N-r2's `Cascade.Supply.Conservative`); otherwise a
deadlocked configuration silently disappears and "is it deadlocked?" is answered "no" on every formed
present (`deadlock_invisible`).  Conversely, the configurations do not determine what is enabled
(`Toggle.configurations_do_not_determine_enabling`).  Neither carrier is "the state"; they answer
different questions, and the correspondence between them is the projection with its stated loss.
-/

set_option autoImplicit false

namespace CascadeResearch.Histories

open Cascade.Answer

variable {X L : Type}

/-! ## Keys, transport and middle exchange -/

/-- Equality of the key `κ` is a simulation. -/
def KeySim {K : Type} (S : LTS X L) (κ : X → K) : Prop :=
  ∀ x x' a y, κ x = κ x' → S.step x a y → ∃ y', S.step x' a y' ∧ κ y = κ y'

/-- **Transport is key simulation**, with no premise in the untimed setting.  Transport (the untimed
`TransportData`) is the left-hand side: every continuation can be restarted at a present with the same
key, keeping its word and its ending key.  It is a characterization of `KeySim`, not a second
condition. -/
theorem transport_iff_keySim {K : Type} (S : LTS X L) (κ : X → K) :
    (∀ x x' w z, κ x = κ x' → Run S x w z → ∃ z', Run S x' w z' ∧ κ z = κ z') ↔ KeySim S κ := by
  constructor
  · intro h x x' a y hk hs
    obtain ⟨z', hr, hz⟩ := h x x' [a] y hk (Run.single hs)
    obtain ⟨y', hs', hr'⟩ := Run.cons_iff.1 hr
    rw [Run.nil_iff] at hr'; subst hr'
    exact ⟨y', hs', hz⟩
  · intro h x x' w z hk hr
    induction hr generalizing x' with
    | nil => exact ⟨x', Run.nil x', hk⟩
    | cons hs _ ih =>
      obtain ⟨y', hs', hk'⟩ := h _ x' _ _ hk hs
      obtain ⟨z', hr', hz⟩ := ih y' hk'
      exact ⟨z', Run.cons hs' hr', hz⟩

/-- The continuation relation: from a present, a word and the key it ends at. -/
def contRel {K : Type} (S : LTS X L) (κ : X → K) (m : X) (c : List L × K) : Prop :=
  ∃ z, Run S m c.1 z ∧ κ z = c.2

/-- The prefix relation: a starting present and a word, reaching a middle present. -/
def prefixRel (S : LTS X L) (p : X × List L) (m : X) : Prop := Run S p.1 p.2 m

/-- **Transport at a key — key simulation — is N-r2's right saturation of the continuation
relation.** -/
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

/-- **Joining at a retained key: middle exchange, through N-r2.**  Under key simulation, a prefix
reaching `m` and a continuation from a present with the same key compose through an actual middle. -/
theorem middleExchange_of_keySim {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) :
    Cascade.Relational.MiddleExchange (prefixRel S) κ (contRel S κ) :=
  Cascade.Relational.me_of_rightSat ((rightSat_iff_keySim S κ).2 h)

/-- The concrete reading of the middle exchange: the joined history exists and keeps the actual prefix. -/
theorem join_at_key {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) {x m m' z : X}
    {u v : List L} (hu : Run S x u m) (hk : κ m = κ m') (hv : Run S m' v z) :
    ∃ z', Run S x (u ++ v) z' ∧ κ z' = κ z := by
  obtain ⟨z', hv', hz⟩ := (transport_iff_keySim S κ).2 h m' m v z hk.symm hv
  exact ⟨z', hu.append hv', hz.symm⟩

/-! ## Continuation words and contexts -/

/-- The words that can be continued from a present. -/
def Traces (S : LTS X L) (x : X) : Set (List L) := {w | ∃ z, Run S x w z}

/-- Two presents admit the same continuation words. -/
def TraceEq (S : LTS X L) (x x' : X) : Prop := Traces S x = Traces S x'

/-! ## The key system: an exact summary for continuation consumers -/

/-- The system induced on keys: a key step exists when some present with that key steps to one with the
other key. -/
def quot {K : Type} (S : LTS X L) (κ : X → K) : LTS K L :=
  ⟨fun k a k' => ∃ x y, κ x = k ∧ S.step x a y ∧ κ y = k'⟩

/-- Runs always project to the key system. -/
theorem run_quot_of_run {K : Type} (S : LTS X L) (κ : X → K) {x z : X} {w : List L} (h : Run S x w z) :
    Run (quot S κ) (κ x) w (κ z) := by
  induction h with
  | nil => exact Run.nil _
  | cons hs _ ih => exact Run.cons ⟨_, _, rfl, hs, rfl⟩ ih

/-- **Under key simulation, key runs lift to every present with that key.**  So the key system answers
every question about continuation words and ending keys exactly (`traces_quot`); without key
simulation it can promise continuations that no present has (`Three.quot_overpromises`). -/
theorem lift_of_keySim {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) {x : X} {w : List L}
    {k : K} (hr : Run (quot S κ) (κ x) w k) : ∃ z, Run S x w z ∧ κ z = k := by
  induction w generalizing x with
  | nil => rw [Run.nil_iff] at hr; exact ⟨x, Run.nil x, hr⟩
  | cons a w ih =>
    obtain ⟨k₁, ⟨x₀, y₀, hx₀, hs, hk₁⟩, hr'⟩ := Run.cons_iff.1 hr
    obtain ⟨y, hy, hk⟩ := h x₀ x a y₀ hx₀ hs
    have e : κ y = k₁ := hk.symm.trans hk₁
    obtain ⟨z, hz, hzk⟩ := ih (by rw [e]; exact hr')
    exact ⟨z, Run.cons hy hz, hzk⟩

/-- Under key simulation the key system has exactly the continuation words and ending keys. -/
theorem traces_quot {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) (x : X) (w : List L) (k : K) :
    (∃ z, Run S x w z ∧ κ z = k) ↔ Run (quot S κ) (κ x) w k := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact run_quot_of_run S κ hz
  · exact lift_of_keySim S κ h

namespace Three

/-! The preparation's `History/TransportCriterion.lean` counterexample, untimed: `A ↦ A`, `B ↦ C`,
`C ↦ C` (`0, 1, 2`), keys `A, B ↦ 0`, `C ↦ 1`. -/

def S : LTS (Fin 3) Unit := ⟨fun x _ y => y = if x = 0 then 0 else 2⟩
def κ : Fin 3 → Fin 2 := fun x => if x = 2 then 1 else 0

/-- **The key system over-promises.**  It offers, from `A`'s key, one operation ending at key `1`; no
history from `A` does that. -/
theorem quot_overpromises :
    Run (quot S κ) (κ 0) [()] 1 ∧ ¬ ∃ z, Run S 0 [()] z ∧ κ z = 1 := by
  refine ⟨Run.single ⟨1, 2, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨z, hz, hk⟩
  obtain ⟨y, hy, hr⟩ := Run.cons_iff.1 hz
  rw [Run.nil_iff] at hr; subst hr
  simp only [S] at hy; subst hy
  simp [κ] at hk

/-- Hence the key is not a key simulation, although `A` and `B` admit the same words. -/
theorem not_keySim : ¬ KeySim S κ ∧ TraceEq S 0 1 := by
  refine ⟨fun h => quot_overpromises.2 (lift_of_keySim S κ h quot_overpromises.1), ?_⟩
  ext w
  simp only [Traces, Set.mem_ofPred_eq]
  have : ∀ x : Fin 3, ∀ w : List Unit, ∃ z, Run S x w z := by
    intro x w
    induction w generalizing x with
    | nil => exact ⟨x, Run.nil x⟩
    | cons a w ih =>
      obtain ⟨z, hz⟩ := ih (if x = 0 then 0 else 2)
      exact ⟨z, Run.cons rfl hz⟩
  exact ⟨fun _ => this 1 w, fun _ => this 0 w⟩

end Three


/-- **Continuation words are compositional.**  Trace-equivalent presents stay trace-equivalent in every
synchronous context. -/
theorem traceEq_sync {Y : Type} (S : LTS X L) (E : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x x' : X} (h : TraceEq S x x') (e : Y) :
    TraceEq (sync S E A B) (x, e) (x', e) := by
  ext w
  simp only [Traces, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z, f⟩, hr⟩
    obtain ⟨r1, r2⟩ := (run_sync_iff S E A B).1 hr
    have : proj A w ∈ Traces S x' := h ▸ ⟨z, r1⟩
    obtain ⟨z', r1'⟩ := this
    exact ⟨(z', f), (run_sync_iff S E A B).2 ⟨r1', r2⟩⟩
  · rintro ⟨⟨z, f⟩, hr⟩
    obtain ⟨r1, r2⟩ := (run_sync_iff S E A B).1 hr
    have : proj A w ∈ Traces S x := h.symm ▸ ⟨z, r1⟩
    obtain ⟨z', r1'⟩ := this
    exact ⟨(z', f), (run_sync_iff S E A B).2 ⟨r1', r2⟩⟩

/-- Every label is synchronized. -/
def full : L → Prop := fun _ => True

instance : DecidablePred (full : L → Prop) := fun _ => isTrue trivial

/-- The environment still offers something, but nothing can happen jointly. -/
def Blocked {Y : Type} (S : LTS X L) (E : LTS Y L) (p : X × Y) : Prop :=
  (∃ a f, E.step p.2 a f) ∧ ∀ a q, ¬ (sync S E full full).step p a q

/-- From this joint present the composite can become blocked. -/
def CanBlock {Y : Type} (S : LTS X L) (E : LTS Y L) (p : X × Y) : Prop :=
  ∃ w q, Run (sync S E full full) p w q ∧ Blocked S E q

/-- Two presents are indistinguishable by blocking in every environment over the label type. -/
def BlockEq (S : LTS X L) (x x' : X) : Prop :=
  ∀ (Y : Type) (E : LTS Y L) (e : Y), CanBlock S E (x, e) ↔ CanBlock S E (x', e)

theorem sync_full_step {Y : Type} (S : LTS X L) (E : LTS Y L) (p q : X × Y) (a : L) :
    (sync S E full full).step p a q ↔ S.step p.1 a q.1 ∧ E.step p.2 a q.2 := by
  simp [sync, full]

/-- **Key simulation preserves blocking in every context.** -/
theorem keySim_blockEq {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) {x x' : X}
    (hk : κ x = κ x') : BlockEq S x x' := by
  -- one direction for any pair with equal keys, then symmetry
  have one : ∀ x x', κ x = κ x' → ∀ (Y : Type) (E : LTS Y L) (e : Y),
      CanBlock S E (x, e) → CanBlock S E (x', e) := by
    intro x x' hk Y E e ⟨w, ⟨z, f⟩, hr, hb⟩
    obtain ⟨r1, r2⟩ := (run_sync_iff S E full full).1 hr
    obtain ⟨z', r1', hz⟩ := (transport_iff_keySim S κ).2 h x x' _ z hk r1
    refine ⟨w, (z', f), (run_sync_iff S E full full).2 ⟨r1', r2⟩, hb.1, ?_⟩
    rintro a ⟨z'', f'⟩ hs
    rw [sync_full_step] at hs
    obtain ⟨y, hy, -⟩ := h z' z a z'' hz.symm hs.1
    exact hb.2 a (y, f') ((sync_full_step S E _ _ a).2 ⟨hy, hs.2⟩)
  intro Y E e
  exact ⟨one x x' hk Y E e, one x' x hk.symm Y E e⟩

namespace Branching

/-! The pair `a.(b + c)` (from `0`) and `a.b + a.c` (from `5`).  Labels `0 = a`, `1 = b`, `2 = c`. -/

def edges : List (Fin 7 × Fin 3 × Fin 7) :=
  [(0, 0, 1), (1, 1, 2), (1, 2, 3), (5, 0, 6), (5, 0, 4), (6, 1, 2), (4, 2, 3)]

def S : LTS (Fin 7) (Fin 3) := ⟨fun x a y => (x, a, y) ∈ edges⟩

instance (x : Fin 7) (a : Fin 3) (y : Fin 7) : Decidable (S.step x a y) :=
  inferInstanceAs (Decidable ((x, a, y) ∈ edges))

def rank : Fin 7 → ℕ := fun x => if x = 0 ∨ x = 5 then 2 else if x = 2 ∨ x = 3 then 0 else 1

theorem rank_step : ∀ x a y, S.step x a y → rank y < rank x := by decide

theorem length_le {x z : Fin 7} {w : List (Fin 3)} (h : Run S x w z) : w.length ≤ rank x := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons hs _ ih => have := rank_step _ _ _ hs; simp; omega

theorem traces_one (x : Fin 7) (a : Fin 3) : [a] ∈ Traces S x ↔ ∃ y, S.step x a y := by
  simp [Traces, Run.cons_iff, Run.nil_iff]

theorem traces_two (x : Fin 7) (a b : Fin 3) :
    [a, b] ∈ Traces S x ↔ ∃ y z, S.step x a y ∧ S.step y b z := by
  simp only [Traces, Set.mem_ofPred_eq, Run.cons_iff, Run.nil_iff]
  constructor
  · rintro ⟨z, y, h1, z', h2, rfl⟩; exact ⟨y, z', h1, h2⟩
  · rintro ⟨y, z, h1, h2⟩; exact ⟨z, y, h1, z, h2, rfl⟩

/-- **The same continuation words.** -/
theorem trace_eq : TraceEq S 0 5 := by
  ext w
  match w with
  | [] => exact ⟨fun _ => ⟨5, Run.nil 5⟩, fun _ => ⟨0, Run.nil 0⟩⟩
  | [a] => rw [traces_one, traces_one]; fin_cases a <;> decide
  | [a, b] => rw [traces_two, traces_two]; fin_cases a <;> fin_cases b <;> decide
  | a :: b :: c :: w =>
    constructor
    · rintro ⟨z, h⟩; have := length_le h; simp [rank] at this
    · rintro ⟨z, h⟩; have := length_le h; simp [rank] at this

/-- An environment that offers `a` and then only `b`. -/
def E : LTS (Fin 3) (Fin 3) := ⟨fun e a f => (e = 0 ∧ a = 0 ∧ f = 1) ∨ (e = 1 ∧ a = 1 ∧ f = 2)⟩

instance (e : Fin 3) (a : Fin 3) (f : Fin 3) : Decidable (E.step e a f) := by
  unfold E; infer_instance

/-- The joint presents reachable from `(0, 0)`. -/
def reach0 : List (Fin 7 × Fin 3) := [(0, 0), (1, 1), (2, 2)]

theorem reach0_closed : ∀ p ∈ reach0, ∀ (a : Fin 3) (q : Fin 7 × Fin 3),
    S.step p.1 a q.1 ∧ E.step p.2 a q.2 → q ∈ reach0 := by decide

theorem not_blocked_reach0 : ∀ p ∈ reach0,
    ¬ ((∃ a f, E.step p.2 a f) ∧ ∀ a (q : Fin 7 × Fin 3), ¬ (S.step p.1 a q.1 ∧ E.step p.2 a q.2)) := by
  decide

/-- **The same words, different blocking.**  With the environment `E`, `a.b + a.c` can commit to `c`
and become blocked; `a.(b + c)` cannot. -/
theorem trace_eq_not_block_eq : TraceEq S 0 5 ∧ CanBlock S E (5, 0) ∧ ¬ CanBlock S E (0, 0) := by
  refine ⟨trace_eq, ⟨[0], (4, 1), Run.single ((sync_full_step S E _ _ _).2 ⟨by decide, by decide⟩),
    ⟨⟨1, 2, by decide⟩, fun a q hs => ?_⟩⟩, ?_⟩
  · rw [sync_full_step] at hs
    revert hs; revert q; revert a; decide
  · rintro ⟨w, q, hr, hb⟩
    have hq : q ∈ reach0 := by
      have : ∀ p q (w : List (Fin 3)), Run (sync S E full full) p w q → p ∈ reach0 → q ∈ reach0 := by
        intro p q w h
        induction h with
        | nil => exact id
        | cons hs _ ih =>
          intro hp; exact ih (reach0_closed _ hp _ _ ((sync_full_step S E _ _ _).1 hs))
      exact this _ _ _ hr (by decide)
    apply not_blocked_reach0 q hq
    exact ⟨hb.1, fun a q' h => hb.2 a q' ((sync_full_step S E _ _ _).2 h)⟩

/-- Hence no key that identifies the two starts is a key simulation. -/
theorem no_keySim_identifying {K : Type} (κ : Fin 7 → K) (hk : κ 0 = κ 5) : ¬ KeySim S κ := by
  intro h
  have := (keySim_blockEq S κ h hk) (Fin 3) E 0
  exact trace_eq_not_block_eq.2.2 (this.2 trace_eq_not_block_eq.2.1)

end Branching

/-! ## Formation, enabled operation and realized change -/

/-- An organization's admissible configurations and its admissible edges at inputs. -/
structure Formation (X I : Type) where
  adm : Set X
  edge : X → I → X → Prop

variable {I : Type}

/-- Formed presents: an admissible configuration together with an admissible edge. -/
def formed (F : Formation X I) : Set (X × I × X) := {e | e.1 ∈ F.adm ∧ F.edge e.1 e.2.1 e.2.2}

/-- An admissible configuration with no enabled edge. -/
def Deadlocked (F : Formation X I) (x : X) : Prop := x ∈ F.adm ∧ ∀ i y, ¬ F.edge x i y

/-- **A formed present exists at an input exactly when the configuration is admissible and an edge is
enabled** (the abstract form of the replay's formation/successor equivalence). -/
theorem formed_at_iff (F : Formation X I) (x : X) (i : I) :
    (∃ y, (x, i, y) ∈ formed F) ↔ x ∈ F.adm ∧ ∃ y, F.edge x i y := by
  simp [formed]

/-- **Reading configuration questions on formed presents is conservative exactly when no admissible
configuration is deadlocked.** -/
theorem formed_conservative_iff (F : Formation X I) :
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
/-- **On formed presents deadlock is invisible.** -/
theorem deadlock_invisible (F : Formation X I) :
    Field (formed F) (fun e => decide (Deadlocked F e.1)) ⊆ {false} := by
  rintro b ⟨e, he, rfl⟩
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not]
  exact fun hd => hd.2 e.2.1 e.2.2 he.2

namespace Toggle

/-- Two configurations, one input.  In `F₁` both configurations can move; in `F₂` configuration `1`
is deadlocked. -/
def F₁ : Formation Bool Unit := ⟨Set.univ, fun x _ y => y = !x⟩
def F₂ : Formation Bool Unit := ⟨Set.univ, fun x _ y => x = false ∧ y = true⟩

open Classical in
/-- **The configurations do not determine what is enabled**, and deadlock is answered on
configurations but not on formed presents. -/
theorem configurations_do_not_determine_enabling :
    F₁.adm = F₂.adm ∧ (∃ y, F₁.edge true () y) ∧ ¬ (∃ y, F₂.edge true () y) ∧
      Field F₂.adm (fun x => decide (Deadlocked F₂ x)) = {true, false} ∧
      Field (formed F₂) (fun e => decide (Deadlocked F₂ e.1)) = {false} := by
  have hd : Deadlocked F₂ true := ⟨trivial, fun _ _ h => by simp [F₂] at h⟩
  have hnd : ¬ Deadlocked F₂ false := fun h => h.2 () true ⟨rfl, rfl⟩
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

end Toggle

/-! ## Repairs after the critique: a failures rung, scoped key simulation, per-input formation -/

/-- `z` refuses every label in `R`. -/
def Refuses (S : LTS X L) (z : X) (R : Set L) : Prop := ∀ a ∈ R, ∀ y, ¬ S.step z a y

/-- Failures: a word that can be continued, with a set of labels refused where it ends (CSP's failures
model). -/
def Failures (S : LTS X L) (x : X) : Set (List L × Set L) := {p | ∃ z, Run S x p.1 z ∧ Refuses S z p.2}

/-- Two presents have the same failures. -/
def FailEq (S : LTS X L) (x x' : X) : Prop := Failures S x = Failures S x'

/-- Failures determine continuation words. -/
theorem failEq_traceEq {S : LTS X L} {x x' : X} (h : FailEq S x x') : TraceEq S x x' := by
  ext w
  constructor
  · rintro ⟨z, hz⟩
    have : (w, (∅ : Set L)) ∈ Failures S x' := h ▸ ⟨z, hz, fun a ha => ha.elim⟩
    obtain ⟨z', hz', -⟩ := this; exact ⟨z', hz'⟩
  · rintro ⟨z, hz⟩
    have : (w, (∅ : Set L)) ∈ Failures S x := h.symm ▸ ⟨z, hz, fun a ha => ha.elim⟩
    obtain ⟨z', hz', -⟩ := this; exact ⟨z', hz'⟩

/-- **Failures determine blocking in every context.**  So the failures rung lies above both continuation
words and blocking, which are incomparable (`Branching.trace_eq_not_block_eq` here; the critic's
`Deadlock.blockEq_not_traceEq` for the other direction). -/
theorem failEq_blockEq {S : LTS X L} {x x' : X} (h : FailEq S x x') : BlockEq S x x' := by
  have one : ∀ x x', FailEq S x x' → ∀ (Y : Type) (E : LTS Y L) (e : Y),
      CanBlock S E (x, e) → CanBlock S E (x', e) := by
    intro x x' h Y E e ⟨w, ⟨z, f⟩, hr, hb⟩
    obtain ⟨r1, r2⟩ := (run_sync_iff S E full full).1 hr
    rw [proj_of_all full (fun _ _ => trivial)] at r1 r2
    have href : Refuses S z {a | ∃ f', E.step f a f'} := by
      rintro a ⟨f', hf'⟩ y hy
      exact hb.2 a (y, f') ((sync_full_step S E _ _ a).2 ⟨hy, hf'⟩)
    have : (w, {a | ∃ f', E.step f a f'}) ∈ Failures S x' := h ▸ ⟨z, r1, href⟩
    obtain ⟨z', r1', href'⟩ := this
    refine ⟨w, (z', f), (run_sync_iff S E full full).2 ?_, hb.1, ?_⟩
    · rw [proj_of_all full (fun _ _ => trivial)]; exact ⟨r1', r2⟩
    · rintro a ⟨y, f'⟩ hs
      rw [sync_full_step] at hs
      exact href' a ⟨f', hs.2⟩ y hs.1
  intro Y E e
  exact ⟨one x x' h Y E e, one x' x h.symm Y E e⟩

/-- Key simulation gives equal failures. -/
theorem keySim_failEq {K : Type} (S : LTS X L) (κ : X → K) (h : KeySim S κ) {x x' : X}
    (hk : κ x = κ x') : FailEq S x x' := by
  have one : ∀ x x', κ x = κ x' → Failures S x ⊆ Failures S x' := by
    rintro x x' hk ⟨w, R⟩ ⟨z, hz, href⟩
    obtain ⟨z', hz', hkz⟩ := (transport_iff_keySim S κ).2 h x x' w z hk hz
    refine ⟨z', hz', fun a ha y hy => ?_⟩
    obtain ⟨y', hy', -⟩ := h z' z a y hkz.symm hy
    exact href a ha y' hy'
  exact Set.Subset.antisymm (one x x' hk) (one x' x hk.symm)

/-- A set of presents closed under steps (for instance the presents reachable from a start). -/
def Closed (S : LTS X L) (P : Set X) : Prop := ∀ x ∈ P, ∀ a y, S.step x a y → y ∈ P

/-- Key simulation **scoped** to a set of presents, as in the historical `KeySimOn`. -/
def KeySimOn {K : Type} (S : LTS X L) (κ : X → K) (P : Set X) : Prop :=
  ∀ x ∈ P, ∀ x' ∈ P, κ x = κ x' → ∀ a y, S.step x a y → ∃ y', S.step x' a y' ∧ κ y = κ y'

/-- **Scoped transport.**  On a closed set (the subject's reachable presents) scoped key simulation
transports every continuation; presents outside the scope, such as unreachable junk sharing a key, cannot
refute it. -/
theorem transportOn_of_keySimOn {K : Type} (S : LTS X L) (κ : X → K) {P : Set X} (hc : Closed S P)
    (h : KeySimOn S κ P) {x x' z : X} {w : List L} (hx : x ∈ P) (hx' : x' ∈ P) (hk : κ x = κ x')
    (hr : Run S x w z) : ∃ z', Run S x' w z' ∧ κ z = κ z' := by
  induction hr generalizing x' with
  | nil => exact ⟨x', Run.nil x', hk⟩
  | cons hs _ ih =>
    obtain ⟨y', hs', hk'⟩ := h _ hx x' hx' hk _ _ hs
    obtain ⟨z', hr', hz⟩ := ih (hc _ hx _ _ hs) (hc _ hx' _ _ hs') hk'
    exact ⟨z', Run.cons hs' hr', hz⟩

/-- Formed presents whose successor is admissible (the replay's form). -/
def formedAdm (F : Formation X I) : Set (X × I × X) :=
  {e | e.1 ∈ F.adm ∧ F.edge e.1 e.2.1 e.2.2 ∧ e.2.2 ∈ F.adm}

/-- Deadlock **at one input**: no admissible successor. -/
def DeadlockedAt (F : Formation X I) (i : I) (x : X) : Prop := x ∈ F.adm ∧ ∀ y, F.edge x i y → y ∉ F.adm

/-- **Per-input, admissible-successor version.**  Reading configuration questions on the presents formed
at input `i` is conservative exactly when no admissible configuration is deadlocked at `i`.  This is the
interface form of the replay's formation/successor equivalence; the replay derives formation from member
laws at a shared assignment, which is not reproduced here. -/
theorem formedAt_conservative_iff (F : Formation X I) (i : I) :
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

end CascadeResearch.Histories
