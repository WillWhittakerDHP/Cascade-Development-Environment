import Cascade.Answer.Field
import Cascade.Family
import Cascade.Sufficiency
import Cascade.Supply
import Mathlib.Tactic

/-!
# B3-A10 · Runs: stages, return, irreversibility, missing stages and unknown beginnings

Nothing here is adopted.  This module imports only locked N-r2 and Mathlib.

A **history** is studied here in its most austere form: a run of a labelled transition system.  The
carrier `X` is whatever the inquiry has supplied as a *present* (a joint configuration, a formed
present, a record state); the labels `L` are the operations or occurrences.  Nothing below says that
`X` is "the state" of a physical subject.  The point of the module is to separate claims that the
Owner's stage questions run together:

* **Return of a configuration is not recurrence of a process.**  A linearly ordered sequence of
  occasions may revisit a present (`Trajectory.Returns`).  Under a stationary deterministic law a
  return forces eventual periodicity (`periodic_of_return`); under a relation it does not
  (`return_without_repetition`), and a return of an *observation class* forces nothing even under a
  deterministic law (`class_return_without_repetition`).
* **Irreversibility is an order on selected quantities.**  A potential that never decreases along
  steps is constant around any return (`potential_const_on_return`); a strict potential forbids every
  return (`no_return_of_strict`).  Yet a strict potential does not order every distinction: a
  selected class can cycle while the potential grows (`wear_and_switch`).  Deterioration and on/off
  behaviour can be two coordinates of one history.
* **Two steps and longer processes; missing stages.**  Runs compose and cut at every position of
  the word without premises (`run_append_iff`), which is the untimed form of the preparation's
  `Run.cut`/`Run.seq` (Cuts 13.4; there a `mono` premise was needed because a cut can fall inside
  a timed segment).  What an unrecorded interval permits is governed by *excursions*: a condition seen
  at both ends of an unobserved stretch holds throughout every lawful filling iff the law admits no
  excursion out of it and back (`throughout_iff_no_excursion`).  Forward invariance is a sufficient,
  stronger law (`throughout_of_invariant`).
* **Entering a history in the middle.**  With an unknown beginning in a set `A`, what an observed word
  leaves possible now is the post-image `post A w` (`post_append`).  For deterministic total
  dynamics the number of possibilities never grows along the word (`post_ncard_le`), and the present
  can be settled while the beginning stays open (`Merge.present_settled_beginning_open`).  For
  nondeterministic dynamics it can grow (`Fork.post_grows`).  These are Book I answer fields
  (`present_field_eq_post`).
-/

set_option autoImplicit false

namespace CascadeResearch.Histories

open Cascade.Answer

/-! ## Labelled transition systems and runs -/

/-- A labelled transition system: `step x a y` says that operation `a` can take present `x` to `y`. -/
structure LTS (X L : Type) where
  step : X → L → X → Prop

variable {X L : Type}

/-- A run from `x` along the word `w` ending at `z`. -/
inductive Run (S : LTS X L) : X → List L → X → Prop
  | nil (x : X) : Run S x [] x
  | cons {x y z : X} {a : L} {w : List L} : S.step x a y → Run S y w z → Run S x (a :: w) z

namespace Run
variable {S : LTS X L}

theorem nil_iff {x z : X} : Run S x [] z ↔ x = z := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact Run.nil x

theorem cons_iff {x z : X} {a : L} {w : List L} :
    Run S x (a :: w) z ↔ ∃ y, S.step x a y ∧ Run S y w z := by
  constructor
  · intro h; cases h with
    | cons hs hr => exact ⟨_, hs, hr⟩
  · rintro ⟨y, hs, hr⟩; exact Run.cons hs hr

theorem single {x y : X} {a : L} (h : S.step x a y) : Run S x [a] y := Run.cons h (Run.nil y)

/-- Runs glue. -/
theorem append {x y z : X} {u v : List L} (h₁ : Run S x u y) (h₂ : Run S y v z) :
    Run S x (u ++ v) z := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hs _ ih => exact Run.cons hs (ih h₂)

end Run

/-- **Cut and glue at any position of the word.**  A run along `u ++ v` is exactly two runs meeting at
one present.  No premise is needed: an untimed word has no segment interior in which a cut could fall. -/
theorem run_append_iff {S : LTS X L} {x z : X} {u v : List L} :
    Run S x (u ++ v) z ↔ ∃ y, Run S x u y ∧ Run S y v z := by
  constructor
  · intro h
    induction u generalizing x with
    | nil => exact ⟨x, Run.nil x, by simpa using h⟩
    | cons a u ih =>
      obtain ⟨y, hs, hr⟩ := Run.cons_iff.1 h
      obtain ⟨m, h₁, h₂⟩ := ih hr
      exact ⟨m, Run.cons hs h₁, h₂⟩
  · rintro ⟨y, h₁, h₂⟩; exact h₁.append h₂

/-- Reachability: some run joins the two presents. -/
def Reach (S : LTS X L) (x z : X) : Prop := ∃ w, Run S x w z

theorem Reach.refl (S : LTS X L) (x : X) : Reach S x x := ⟨[], Run.nil x⟩

theorem Reach.trans {S : LTS X L} {x y z : X} (h₁ : Reach S x y) (h₂ : Reach S y z) : Reach S x z :=
  let ⟨u, hu⟩ := h₁; let ⟨v, hv⟩ := h₂; ⟨u ++ v, hu.append hv⟩

/-- The presents visited by a run, including both ends. -/
def Visits (S : LTS X L) (x : X) (w : List L) (z y : X) : Prop :=
  ∃ u v, w = u ++ v ∧ Run S x u y ∧ Run S y v z

/-! ## Return, recurrence and irreversibility -/

/-- A trajectory: a present at each occasion `n`, each consecutive pair joined by a step. -/
structure Trajectory (S : LTS X L) where
  at_ : ℕ → X
  lawful : ∀ n, ∃ a, S.step (at_ n) a (at_ (n + 1))

/-- The trajectory **returns**: the same present at two different occasions. -/
def Returns (x : ℕ → X) (i j : ℕ) : Prop := i < j ∧ x i = x j

/-- An **observation class** returns. -/
def ClassReturns {K : Type} (κ : X → K) (x : ℕ → X) (i j : ℕ) : Prop := i < j ∧ κ (x i) = κ (x j)

/-- A return is two occasions, never one: the occasions stay linearly ordered whatever the presents do. -/
theorem return_two_occasions {x : ℕ → X} {i j : ℕ} (h : Returns x i j) : i ≠ j := h.1.ne

/-- **Under a stationary deterministic law a return forces eventual periodicity.** -/
theorem periodic_of_return (f : X → X) (x : ℕ → X) (hx : ∀ n, x (n + 1) = f (x n)) {i j : ℕ}
    (h : Returns x i j) : ∀ k, x (i + k + (j - i)) = x (i + k) := by
  have hij := h.1
  intro k
  induction k with
  | zero =>
    have : i + 0 + (j - i) = j := by omega
    rw [this, Nat.add_zero]; exact h.2.symm
  | succ k ih =>
    have e1 : i + (k + 1) + (j - i) = (i + k + (j - i)) + 1 := by omega
    have e2 : i + (k + 1) = (i + k) + 1 := by omega
    rw [e1, e2, hx, hx, ih]

/-- **Under a relation a return forces nothing further**: `0 → 1 → 0 → 0 → …` is lawful for the
relation "any step", returns at occasions `0` and `2`, and is not periodic from `0` with period `2`. -/
theorem return_without_repetition :
    ∃ (S : LTS (Fin 2) Unit) (T : Trajectory S), Returns T.at_ 0 2 ∧ T.at_ 1 ≠ T.at_ 3 := by
  refine ⟨⟨fun _ _ _ => True⟩, ⟨fun n => if n = 1 then 1 else 0, fun _ => ⟨(), trivial⟩⟩, ?_, ?_⟩
  · exact ⟨by decide, by simp⟩
  · simp

/-- **A return of an observation class forces nothing even under a deterministic law**: counting up,
observed through parity. -/
theorem class_return_without_repetition :
    ∃ (f : ℕ → ℕ) (x : ℕ → ℕ), (∀ n, x (n + 1) = f (x n)) ∧ ClassReturns (fun m => m % 2) x 0 2 ∧
      ∀ i j, i < j → ¬ Returns x i j := by
  refine ⟨Nat.succ, id, fun _ => rfl, ⟨by decide, by decide⟩, fun i j hij h => ?_⟩
  exact (Nat.ne_of_lt hij) h.2

section Potential
variable {S : LTS X L} {P : Type} [PartialOrder P]

/-- A **potential** never decreases along a step (wear, entropy, an irreversible quantity). -/
def Monotone' (S : LTS X L) (V : X → P) : Prop := ∀ x a y, S.step x a y → V x ≤ V y

/-- A **strict** potential increases on every step. -/
def StrictPot (S : LTS X L) (V : X → P) : Prop := ∀ x a y, S.step x a y → V x < V y

theorem potential_run_le {V : X → P} (hV : Monotone' S V) {x z : X} {w : List L} (h : Run S x w z) :
    V x ≤ V z := by
  induction h with
  | nil => exact le_rfl
  | cons hs _ ih => exact (hV _ _ _ hs).trans ih

theorem potential_mono_traj {V : X → P} (hV : Monotone' S V) (T : Trajectory S) {i j : ℕ} (hij : i ≤ j) :
    V (T.at_ i) ≤ V (T.at_ j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    obtain ⟨a, ha⟩ := T.lawful n
    exact ih.trans (hV _ _ _ ha)

/-- **A potential is constant around a return.** -/
theorem potential_const_on_return {V : X → P} (hV : Monotone' S V) (T : Trajectory S) {i j : ℕ}
    (h : Returns T.at_ i j) {k : ℕ} (hik : i ≤ k) (hkj : k ≤ j) : V (T.at_ k) = V (T.at_ i) := by
  apply le_antisymm
  · rw [h.2]; exact potential_mono_traj hV T hkj
  · exact potential_mono_traj hV T hik

/-- **A strict potential forbids every return.** -/
theorem no_return_of_strict {V : X → P} (hV : StrictPot S V) (T : Trajectory S) {i j : ℕ} :
    ¬ Returns T.at_ i j := by
  rintro ⟨hij, he⟩
  have hm : Monotone' S V := fun x a y h => (hV x a y h).le
  obtain ⟨a, ha⟩ := T.lawful i
  have h1 := hV _ _ _ ha
  have h2 := potential_mono_traj hm T (show i + 1 ≤ j by omega)
  rw [← he] at h2
  exact absurd (h1.trans_le h2) (lt_irrefl _)

end Potential

/-- **Irreversibility does not order every distinction** ("deterioration" and "on/off" together).  A
present is (wear, switch).  Every step increases wear and toggles the switch.  Wear is a strict
potential, so no present ever returns; the switch class returns every second occasion. -/
theorem wear_and_switch :
    ∃ (S : LTS (ℕ × Bool) Unit) (T : Trajectory S),
      StrictPot S (fun p : ℕ × Bool => p.1) ∧ (∀ i j, ¬ Returns T.at_ i j) ∧
      ∀ n, ClassReturns Prod.snd T.at_ n (n + 2) := by
  let S : LTS (ℕ × Bool) Unit := ⟨fun p _ q => q.1 = p.1 + 1 ∧ q.2 = !p.2⟩
  have hS : StrictPot S (fun p : ℕ × Bool => p.1) := fun p _ q h => by
    show p.1 < q.1; rw [h.1]; exact Nat.lt_succ_self _
  let T : Trajectory S := ⟨fun n => (n, decide (n % 2 = 1)), fun n => ⟨(), rfl, by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h, h']⟩⟩
  refine ⟨S, T, hS, fun i j => no_return_of_strict hS T, fun n => ⟨by omega, ?_⟩⟩
  show decide (n % 2 = 1) = decide ((n + 2) % 2 = 1)
  have : (n + 2) % 2 = n % 2 := by omega
  rw [this]

/-! ## Unrecorded intermediate stages: excursions -/

section Excursions
variable (S : LTS X L) (C : X → Prop)

/-- Every lawful filling of an unobserved stretch between two `C`-presents stays in `C`. -/
def ThroughoutBetween : Prop := ∀ x z w y, C x → C z → Visits S x w z y → C y

/-- The law admits an **excursion** out of `C` and back. -/
def Excursion : Prop := ∃ x y z, C x ∧ ¬ C y ∧ C z ∧ Reach S x y ∧ Reach S y z

/-- **A condition observed at both ends holds throughout every unobserved filling exactly when the law
admits no excursion out of it and back.**  Silence between two observations says nothing; the law
decides. -/
theorem throughout_iff_no_excursion : ThroughoutBetween S C ↔ ¬ Excursion S C := by
  constructor
  · rintro h ⟨x, y, z, hx, hy, hz, ⟨u, hu⟩, ⟨v, hv⟩⟩
    exact hy (h x z (u ++ v) y hx hz ⟨u, v, rfl, hu, hv⟩)
  · rintro h x z w y hx hz ⟨u, v, -, hu, hv⟩
    by_contra hy
    exact h ⟨x, y, z, hx, hy, hz, ⟨u, hu⟩, ⟨v, hv⟩⟩

/-- **The local criterion for one observed pair.**  Between the observed presents `x` and `z`, every
lawful filling stays in `C` exactly when no present outside `C` is reachable from `x` and reaches `z`. -/
theorem between_iff (x z : X) :
    (∀ w y, Visits S x w z y → C y) ↔ ¬ ∃ y, ¬ C y ∧ Reach S x y ∧ Reach S y z := by
  constructor
  · rintro h ⟨y, hy, ⟨u, hu⟩, ⟨v, hv⟩⟩
    exact hy (h (u ++ v) y ⟨u, v, rfl, hu, hv⟩)
  · rintro h w y ⟨u, v, -, hu, hv⟩
    by_contra hy
    exact h ⟨y, hy, ⟨u, hu⟩, ⟨v, hv⟩⟩

/-- Forward invariance is a sufficient law. -/
theorem throughout_of_invariant (hinv : ∀ x a y, S.step x a y → C x → C y) : ThroughoutBetween S C := by
  rintro x z w y hx - ⟨u, v, -, hu, -⟩
  clear v
  induction hu with
  | nil => exact hx
  | cons hs _ ih => exact ih (hinv _ _ _ hs hx)

/-- …but not a necessary one: a condition can be left for good (so it is not invariant) and still
never be re-entered after leaving. -/
theorem invariance_not_necessary :
    ∃ (S : LTS Bool Unit) (C : Bool → Prop), ThroughoutBetween S C ∧
      ¬ ∀ x a y, S.step x a y → C x → C y := by
  refine ⟨⟨fun x _ y => x = false → y = false⟩, fun b => b = true, ?_, ?_⟩
  · rw [throughout_iff_no_excursion]
    rintro ⟨x, y, z, -, hy, hz, -, ⟨v, hv⟩⟩
    -- from a `false` present every step stays `false`
    have stay : ∀ y z (v : List Unit), Run ⟨fun x _ y => x = false → y = false⟩ y v z → y = false →
        z = false := by
      intro y z v h
      induction h with
      | nil => exact id
      | cons hs _ ih => intro hy; exact ih (hs hy)
    simp only [Bool.not_eq_true] at hy
    rw [stay y z v hv hy] at hz
    exact absurd hz (by decide)
  · intro h
    exact absurd (h true () false (fun h => absurd h (by decide)) rfl) (by decide)

end Excursions

/-! ## Entering a history in the middle -/

section Beginnings
variable (S : LTS X L)

/-- The presents possible after observing the word `w`, from an unknown beginning in `A`. -/
def post (A : Set X) (w : List L) : Set X := {z | ∃ x ∈ A, Run S x w z}

theorem post_nil (A : Set X) : post S A [] = A := by
  ext z; simp [post, Run.nil_iff]

theorem post_append (A : Set X) (u v : List L) : post S A (u ++ v) = post S (post S A u) v := by
  ext z; simp only [post, Set.mem_ofPred_eq, run_append_iff]
  constructor
  · rintro ⟨x, hx, y, h₁, h₂⟩; exact ⟨y, ⟨x, hx, h₁⟩, h₂⟩
  · rintro ⟨y, ⟨x, hx, h₁⟩, h₂⟩; exact ⟨x, hx, y, h₁, h₂⟩

/-- The cases of an inquiry that entered in the middle: an unknown beginning in `A`, a run along the
observed word, and its present end. -/
def entered (A : Set X) (w : List L) : Set (X × X) := {p | p.1 ∈ A ∧ Run S p.1 w p.2}

/-- **What the present can be is a Book I answer field.** -/
theorem present_field_eq_post (A : Set X) (w : List L) : Field (entered S A w) Prod.snd = post S A w := by
  ext z; simp [Cascade.Answer.Field, entered, post]

/-- What the beginning can be. -/
theorem beginning_field (A : Set X) (w : List L) :
    Field (entered S A w) Prod.fst = {x | x ∈ A ∧ ∃ z, Run S x w z} := by
  ext x; simp [Cascade.Answer.Field, entered]

/-- **Deterministic total dynamics never increase the number of possible presents.** -/
theorem post_ncard_le (f : L → X → X) (hS : ∀ x a y, S.step x a y ↔ y = f a x) (A : Set X)
    (hA : A.Finite) (u v : List L) : (post S A (u ++ v)).ncard ≤ (post S A u).ncard := by
  rw [post_append]
  have hfin : (post S A u).Finite := by
    induction u generalizing A with
    | nil => simpa [post_nil] using hA
    | cons a u ih =>
      have : post S A (a :: u) = post S (f a '' A) u := by
        ext z; simp only [post, Set.mem_ofPred_eq, Run.cons_iff, hS, Set.mem_image]
        constructor
        · rintro ⟨x, hx, y, rfl, hr⟩; exact ⟨f a x, ⟨x, hx, rfl⟩, hr⟩
        · rintro ⟨y, ⟨x, hx, rfl⟩, hr⟩; exact ⟨x, hx, _, rfl, hr⟩
      rw [this]; exact ih _ (hA.image _)
  generalize post S A u = B at hfin ⊢
  induction v generalizing B with
  | nil => simp [post_nil]
  | cons a v ih =>
    have : post S B (a :: v) = post S (f a '' B) v := by
      ext z; simp only [post, Set.mem_ofPred_eq, Run.cons_iff, hS, Set.mem_image]
      constructor
      · rintro ⟨x, hx, y, rfl, hr⟩; exact ⟨f a x, ⟨x, hx, rfl⟩, hr⟩
      · rintro ⟨y, ⟨x, hx, rfl⟩, hr⟩; exact ⟨x, hx, _, rfl, hr⟩
    rw [this]
    exact (ih _ (hfin.image _)).trans (Set.ncard_image_le hfin)

end Beginnings

namespace Merge

/-- A reset: one operation sends every present to `0`. -/
def S : LTS (Fin 3) Unit := ⟨fun _ _ y => y = 0⟩

/-- **The present is settled while the beginning stays open.**  Entering anywhere, one observed reset
determines the present and leaves all three beginnings possible. -/
theorem present_settled_beginning_open :
    Field (entered S Set.univ [()]) Prod.snd = {0} ∧
      Field (entered S Set.univ [()]) Prod.fst = Set.univ := by
  constructor
  · rw [present_field_eq_post]; ext z
    simp only [post, Set.mem_univ, true_and, Run.cons_iff, Run.nil_iff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hy, rfl⟩; exact hy
    · rintro rfl; exact ⟨0, 0, rfl, rfl⟩
  · rw [beginning_field]; ext x
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, iff_true]
    exact ⟨0, Run.single (rfl : (0 : Fin 3) = 0)⟩

end Merge

namespace Fork

/-- A fork: from `0` the operation may lead to `1` or to `2`. -/
def S : LTS (Fin 3) Unit := ⟨fun x _ y => x = 0 ∧ y ≠ 0⟩

/-- **Under a relation the possibilities can grow**: one known beginning, two presents. -/
theorem post_grows : post S {0} [] = {0} ∧ post S {0} [()] = {1, 2} := by
  refine ⟨post_nil _ _, ?_⟩
  ext z
  simp only [post, Set.mem_singleton_iff, exists_eq_left, Run.cons_iff, Run.nil_iff,
    Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩; fin_cases y <;> simp_all
  · rintro (rfl | rfl) <;> exact ⟨_, ⟨rfl, by decide⟩, rfl⟩

end Fork

end CascadeResearch.Histories
