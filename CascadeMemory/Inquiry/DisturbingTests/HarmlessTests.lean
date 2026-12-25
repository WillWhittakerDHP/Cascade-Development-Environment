import CascadeMemory.Inquiry.DisturbingTests.ForkExclusion
import CascadeMemory.Inquiry.DisturbingTests.PerformedTests

/-!
# Tests whose effect alters no reading, or is undone

If no test alters a reading, a list tells two states apart iff one of its tests does, in whatever order
(`run_preset_eq_iff_of_read_effect`), and a list that contains every test a strategy performs on the family tells
apart all that the strategy does (`run_eq_of_asks_subset`). A strategy that performs infinitely many different tests
on the family need not have such a list (`IndexThenTest.adaptive_not_fixed`).

If every test performed is followed at once by an operation that shows nothing and undoes its effect, what is told
apart is the same as if the tests had no effect (`run_restoring_eq_iff`). That each effect can be undone is not enough:
with two tests whose effects undo themselves, one order tells all states apart and the other does not
(`Swap.order_matters`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y : Type}

/-- Follow each test `e` of the strategy by `u e`, whose reading is ignored. -/
def Tree.restoring (u : E → E) : Tree E Y → Tree E Y
  | .done _ => .done ()
  | .ask e k => .ask e fun y => .ask (u e) fun _ => Tree.restoring u (k y)

namespace Model
variable {M : Model X E Y}

theorem run_preset_eq_iff_of_read_effect (h : ∀ e e' x, M.read e' (M.effect e x) = M.read e' x) {w : List E}
    {x x' : X} : M.run (preset w) x = M.run (preset w) x' ↔ ∀ e ∈ w, M.read e x = M.read e x' := by
  have key (w : List E) (x : X) : M.run (preset w) x = w.map (M.read · x) := by
    induction w generalizing x with
    | nil => rfl
    | cons e w ih => simp [run_preset_cons, ih, h]
  simp [key]

theorem run_eq_of_asks_subset (h : ∀ e e' x, M.read e' (M.effect e x) = M.read e' x) {t : Tree E Y} {w : List E}
    {x x' : X} (ht : M.asks t x ⊆ w) (hw : M.run (preset w) x = M.run (preset w) x') : M.run t x = M.run t x' := by
  rw [run_preset_eq_iff_of_read_effect h] at hw
  have hw' : ∀ e ∈ w, M.read e x = M.read e x' := hw
  induction t generalizing x x' with
  | done => rfl
  | ask e k ih =>
    rw [asks, List.cons_subset] at ht
    have he := hw e ht.1
    have hw₁ : ∀ e' ∈ w, M.read e' (M.effect e x) = M.read e' (M.effect e x') := by simpa only [h] using hw
    simp only [run, ← he, ih _ ht.2 hw₁ hw₁]

theorem run_restoring_eq_iff {u : E → E} {t : Tree E Y} {x : X}
    (hu : ∀ e ∈ (Model.mk M.read fun _ x => x).asks t x, ∀ z, M.effect (u e) (M.effect e z) = z)
    (hr : ∀ e ∈ (Model.mk M.read fun _ x => x).asks t x, ∀ z z', M.read (u e) z = M.read (u e) z') (x' : X) :
    M.run (t.restoring u) x = M.run (t.restoring u) x' ↔
      (Model.mk M.read fun _ x => x).run t x = (Model.mk M.read fun _ x => x).run t x' := by
  induction t with
  | done => rfl
  | ask e k ih =>
    simp only [asks, List.forall_mem_cons] at hu hr
    simp only [Tree.restoring, run, hu.1, List.cons.injEq, hr.1 (M.effect e x) (M.effect e x'), true_and]
    refine and_congr_right fun he => ?_
    rw [← he]
    exact ih _ hu.2 hr.2

end Model

namespace IndexThenTest

/-- States are a number and a bit. `none` reads the number, and `some k` reads `1` iff the number is `k` and the bit is
`true`. Nothing is changed. -/
def model : Model (ℕ × Bool) (Option ℕ) ℕ where
  read
    | none, x => x.1
    | some k, x => if x.1 = k ∧ x.2 = true then 1 else 0
  effect _ x := x

theorem adaptive_not_fixed :
    separates (disagreements (fun _ => True) Prod.snd) (model.run (.ask none fun n => preset [some n])) ∧
      ¬ model.fixed (disagreements (fun _ => True) Prod.snd) := by
  constructor
  · refine (separates_iff_resolves _ _ _).2 ?_
    rintro ⟨n, b⟩ ⟨n', b'⟩ - - h
    obtain ⟨rfl, h⟩ : n = n' ∧ _ := by simpa only [Model.run, model, List.cons.injEq] using h
    cases b <;> cases b' <;> simp_all [Model.run, preset]
  · rintro ⟨w, hw⟩
    obtain ⟨n, hn⟩ := w.reduceOption.toFinset.exists_notMem
    refine hw (n, true) (n, false) ⟨trivial, trivial, by simp⟩
      ((Model.run_preset_eq_iff_of_read_effect fun _ _ _ => rfl).2 ?_)
    rintro (_ | k) hk
    · rfl
    · have : n ≠ k := by rintro rfl; exact hn (by simpa [List.reduceOption_mem_iff] using hk)
      simp [model, this]

end IndexThenTest

namespace Swap

/-- Both tests read the first bit; `true` then exchanges the bits, and `false` changes nothing. -/
def model : Model (Bool × Bool) Bool Bool where
  read _ x := x.1
  effect e x := if e then x.swap else x

theorem order_matters : (∀ e, Function.Involutive (model.effect e)) ∧
    Function.Injective (model.run (preset [true, false])) ∧
    ¬ Function.Injective (model.run (preset [false, true])) := by
  unfold Function.Involutive Function.Injective
  decide

end Swap
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
