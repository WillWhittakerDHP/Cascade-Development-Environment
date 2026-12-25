import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import Mathlib.Data.List.Basic

/-!
# The tests a strategy performs

`asks t x` is the sequence of tests that `t` performs on `x`. The strategy's choices are a function `next` of
the readings so far, so two strategies perform the same tests on `x` up to the first place where, following
the readings, one asks something else, and up to there they get the same readings. A strategy that no fixed
list refines on a family performs different sequences on two of its members.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y : Type}

/-- What the strategy does after the readings `ys`: the next test, or `none` if it has stopped. -/
def Tree.next : Tree E Y → List Y → Option E
  | .done _, _ => none
  | .ask e _, [] => some e
  | .ask _ k, y :: ys => Tree.next (k y) ys

namespace Model
variable (M : Model X E Y)

/-- The tests performed by the strategy on `x`, in order. -/
def asks : Tree E Y → X → List E
  | .done _, _ => []
  | .ask e k, x => e :: asks (k (M.read e x)) (M.effect e x)

theorem run_preset_asks (t : Tree E Y) (x : X) : M.run (preset (M.asks t x)) x = M.run t x := by
  induction t generalizing x with
  | done => rfl
  | ask e k ih => simp [asks, run, preset, ih]

theorem exists_asks_ne {F : X → Prop} {t : Tree E Y}
    (h : ¬ ∃ w : List E, ∀ x y, F x → F y → M.run (preset w) x = M.run (preset w) y → M.run t x = M.run t y) :
    ∃ x y, F x ∧ F y ∧ M.asks t x ≠ M.asks t y := by
  by_contra hn
  push Not at hn
  by_cases hF : ∃ z, F z
  · obtain ⟨z, hz⟩ := hF
    refine h ⟨M.asks t z, fun x y hx hy hxy => ?_⟩
    rw [← M.run_preset_asks t x, ← M.run_preset_asks t y, hn x z hx hz, hn y z hy hz, hxy]
  · exact h ⟨[], fun x _ hx => (hF ⟨x, hx⟩).elim⟩

theorem asks_getElem? (t : Tree E Y) (x : X) (i : ℕ) : (M.asks t x)[i]? = t.next ((M.run t x).take i) := by
  induction t generalizing x i with
  | done => simp [asks, Tree.next]
  | ask e k ih => cases i <;> simp [asks, run, Tree.next, ih]

theorem take_asks_eq_iff (s s' : Tree E Y) (x : X) (n : ℕ) :
    (M.asks s' x).take n = (M.asks s x).take n ↔
      ∀ i < n, s'.next ((M.run s x).take i) = s.next ((M.run s x).take i) := by
  induction n generalizing s s' x with
  | zero => simp
  | succ n ih =>
    cases s with
    | done =>
      cases s' <;> simp [asks, run, Tree.next]
      exact ⟨0, n.zero_le⟩
    | ask e k =>
      cases s' with
      | done => simpa [asks, run, Tree.next] using ⟨0, n.zero_le, by simp [Tree.next]⟩
      | ask e' k' =>
        rw [Nat.forall_lt_succ_left]
        by_cases he : e' = e
        · subst he; simp [asks, run, Tree.next, ih]
        · simp [asks, run, Tree.next, he]

theorem take_run_eq_of_take_asks {s s' : Tree E Y} {x : X} {n : ℕ}
    (h : (M.asks s' x).take n = (M.asks s x).take n) : (M.run s' x).take n = (M.run s x).take n := by
  have key : ∀ (w : List E) (x : X) (n : ℕ), (M.run (preset w) x).take n = M.run (preset (w.take n)) x := by
    intro w
    induction w with
    | nil => simp [preset, run]
    | cons e w ih => intro x n; cases n <;> simp [preset, run, ih]
  rw [← M.run_preset_asks s', ← M.run_preset_asks s, key, key, h]

theorem next_set_eq_asks (s : Tree E Y) (x : X) {i j : ℕ} (hij : j ≤ i) (y' : Y) :
    s.next (((M.run s x).set i y').take j) = (M.asks s x)[j]? := by
  rw [M.asks_getElem?, List.take_set_of_le hij]

end Model
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
