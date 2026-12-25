import CascadeMemory.Dynamics.Bisimulation.PositiveModalFormulas
import Mathlib.Computability.Halting
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
# Infinitely many literals, and transfer that no algorithm decides

In a star one state steps to all others, which have no steps.  With infinitely many literals two stars can carry all
positive modal formulas to each other, negations included, although one directed round is impossible
(`carried_without_round`): the points of one star satisfy, for each `n`, exactly the first `n` of a list of properties,
and the other star has one more point, which satisfies them all.

In the system `Examples.Counter.CT` the state `s` steps, for each `n`, to a state from which exactly `n` further steps
can be made.  No state of a system with finitely many steps from each state satisfies all the formulas true at `s`,
whatever the literals (`not_carried_to_imageFinite`).

With one label and two complementary literals, given by a computable family of valuations on a fixed star, no algorithm
decides from the index whether all formulas are carried from one star to another (`not_computable_carries`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Bisimulation.PositiveModal.Limits

variable {X Y Λ : Type} {F : Set Λ} {B : Set Unit}

/-- The state `none` steps to every `some x`. -/
def star (X : Type) : LTS (Option X) Unit := ⟨fun _ s t => s = none ∧ t ≠ none⟩

/-- The points with each literal; `none` has no literal. -/
def val (P : Λ → Set X) (l : Λ) : Set (Option X) := some '' P l

theorem rounds_some {P : Λ → Set X} {Q : Λ → Set Y} {x : X} {y : Y} (h : ∀ l ∈ F, x ∈ P l → y ∈ Q l) (k : ℕ) :
    Rounds F B (star X) (val P) (star Y) (val Q) k (some x) (some y) := by
  have h' : ∀ l ∈ F, some x ∈ val P l → some y ∈ val Q l := by simpa [val] using h
  cases k with
  | zero => exact h'
  | succ k => exact ⟨h', fun _ _ => ⟨fun t ht => by simp [star] at ht, fun t ht => by simp [star] at ht⟩⟩

theorem rounds_none {P : Λ → Set X} {Q : Λ → Set Y} (h : ∀ x, ∃ y, ∀ l ∈ F, x ∈ P l → y ∈ Q l)
    (h' : ∀ y, ∃ x, ∀ l ∈ F, x ∈ P l → y ∈ Q l) (k : ℕ) :
    Rounds F B (star X) (val P) (star Y) (val Q) k none none := by
  have lits : ∀ l ∈ F, (none : Option X) ∈ val P l → (none : Option Y) ∈ val Q l := by simp [val]
  cases k with
  | zero => exact lits
  | succ k =>
    refine ⟨lits, fun _ _ => ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
    · obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 ht.2
      exact (h x).elim fun y hy => ⟨some y, ⟨rfl, by simp⟩, rounds_some hy k⟩
    · obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 ht.2
      exact (h' y).elim fun x hx => ⟨some x, ⟨rfl, by simp⟩, rounds_some hx k⟩

/-- `(i, true)` holds of the points above `i`, and `(i, false)` of the others. -/
def above {X : Type} [LT X] (f : ℕ → X) (l : ℕ × Bool) : Set X := {x | f l.1 < x ↔ l.2 = true}

theorem carried_without_round :
    let v := val (above (WithTop.some : ℕ → WithTop ℕ))
    let w := val (above (id : ℕ → ℕ))
    (∀ φ : Formula (ℕ × Bool) Unit, φ.Holds (star (WithTop ℕ)) v none ↔ φ.Holds (star ℕ) w none) ∧
      ¬ Rounds Set.univ Set.univ (star (WithTop ℕ)) v (star ℕ) w 1 none none := by
  intro v w
  have key (F : Set (ℕ × Bool)) (hF : F.Finite) (x : WithTop ℕ) :
      ∃ y : ℕ, ∀ l ∈ F, x ∈ above (WithTop.some : ℕ → WithTop ℕ) l ↔ y ∈ above (id : ℕ → ℕ) l := by
    cases x with
    | top =>
      obtain ⟨N, hN⟩ := (hF.image Prod.fst).bddAbove
      refine ⟨N + 1, fun l hl => ?_⟩
      have : l.1 < N + 1 := Nat.lt_succ_of_le (hN ⟨l, hl, rfl⟩)
      simp [above, this]
    | coe y => exact ⟨y, fun l _ => by simp [above]⟩
  have back (y : ℕ) (l : ℕ × Bool) : WithTop.some y ∈ above (WithTop.some : ℕ → WithTop ℕ) l ↔
      y ∈ above (id : ℕ → ℕ) l := by
    simp [above]
  refine ⟨fun φ => ?_, fun h => ?_⟩
  · obtain ⟨F, -, B, -, hF, hB, hφ⟩ := Formula.exists_finite_over φ.over_univ
    refine ⟨(rounds_none (fun x => ?_) (fun y => ⟨WithTop.some y, fun l _ => (back y l).1⟩) _).holds hφ le_rfl,
      (rounds_none (fun y => ⟨WithTop.some y, fun l _ => (back y l).2⟩) (fun x => ?_) _).holds hφ le_rfl⟩
    · exact (key F hF x).imp fun y hy l hl => (hy l hl).1
    · exact (key F hF x).imp fun y hy l hl => (hy l hl).2
  · obtain ⟨t, ht, h⟩ := (h.2 () trivial).1 (some ⊤) ⟨rfl, by simp⟩
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 ht.2
    have := h (y, true) trivial ⟨⊤, by simp [above], rfl⟩
    simp [w, val, above] at this

/-- Exactly `n` steps can be made: some `n` steps, and no `n + 1`. -/
def exactly (Λ : Type*) (n : ℕ) : Formula Λ Unit :=
  .and ((Formula.dia ())^[n] .tt) ((Formula.box ())^[n + 1] .ff)

private theorem not_boxes_of_dias {S Λ : Type*} {T : LTS S Unit} {v : Λ → Set S} {j k : ℕ} (h : j ≤ k) {s : S}
    (hk : ((Formula.dia ())^[k] .tt).Holds T v s) : ¬ ((Formula.box ())^[j] .ff).Holds T v s := by
  induction j generalizing k s with
  | zero => exact id
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply'] at hk ⊢
    obtain ⟨t, ht, hk⟩ := hk
    exact fun hb => ih (Nat.le_of_succ_le_succ h) hk (hb t ht)

open Examples.Counter in
private theorem holds_exactly_node {Λ : Type*} (v : Λ → Set St) (n : ℕ) : (exactly Λ n).Holds CT v (.node n) := by
  constructor
  · induction n with
    | zero => trivial
    | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨_, Step.node_succ n, ih⟩
  · induction n with
    | zero => intro t ht; cases ht
    | succ n ih => rw [Function.iterate_succ_apply']; intro t ht; cases ht; exact ih

open Examples.Counter in
theorem not_carried_to_imageFinite {S Λ : Type*} {T : LTS S Unit} (hT : ImageFinite T) (v : Λ → Set St)
    (w : Λ → Set S) (x : S) : ¬ ∀ φ : Formula Λ Unit, φ.Holds CT v St.s → φ.Holds T w x := by
  intro h
  have step (n : ℕ) : ∃ t, T.step () x t ∧ (exactly Λ n).Holds T w t :=
    h (.dia () (exactly Λ n)) ⟨_, Step.s_node n, holds_exactly_node v n⟩
  choose t ht hs using step
  have key {m n} (hmn : m < n) : t m ≠ t n := fun e => not_boxes_of_dias hmn (hs n).1 (e ▸ (hs m).2)
  have inj : Function.Injective t := fun m n e =>
    not_lt_iff_eq_or_lt.1 (fun h => key h e) |>.elim id fun h => (key h e.symm).elim
  exact Set.infinite_range_of_injective inj ((hT () x).subset (by rintro _ ⟨n, rfl⟩; exact ht n))

open Nat.Partrec in
theorem not_computable_carries :
    ¬ ComputablePred fun c : Code => ∀ φ : Formula Bool Unit,
      φ.Holds (star ℕ) (val fun b => {n | (Code.evaln n c 0).isSome = b}) none →
        φ.Holds (star ℕ) (val fun b => {_n | false = b}) none := by
  have key (c : Code) : (∀ φ : Formula Bool Unit,
      φ.Holds (star ℕ) (val fun b => {n | (Code.evaln n c 0).isSome = b}) none →
        φ.Holds (star ℕ) (val fun b => {_n | false = b}) none) ↔ ¬ (Code.eval c 0).Dom := by
    have halts : (Code.eval c 0).Dom ↔ ∃ n, (Code.evaln n c 0).isSome = true := by
      simp only [Part.dom_iff_mem, Code.evaln_complete, Option.isSome_iff_exists]
      exact exists_comm
    rw [halts]
    refine ⟨fun h ⟨n, hn⟩ => ?_, fun h φ => ?_⟩
    · obtain ⟨t, -, x, hx, -⟩ := h (.dia () (.lit true)) ⟨some n, ⟨rfl, by simp⟩, n, hn, rfl⟩
      exact Bool.noConfusion hx
    · have : (fun b => {n | (Code.evaln n c 0).isSome = b}) = fun b => {_n : ℕ | false = b} := by
        funext b; ext n; simp [Bool.eq_false_iff.2 fun hn => h ⟨n, hn⟩]
      rw [this]; exact id
  intro h
  exact ComputablePred.halting_problem 0 ((h.of_eq key).not.of_eq fun c => not_not)

end Cascade.Dynamics.Bisimulation.PositiveModal.Limits
