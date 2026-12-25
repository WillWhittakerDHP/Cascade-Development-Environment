import CascadeMemory.Inquiry.DisturbingTests.DisturbingSteps
import CascadeMemory.Inquiry.DisturbingTests.ForkExclusion
import CascadeMemory.Inquiry.DisturbingTests.ListReplacement

/-!
# Recording each reading before it is altered

Suppose the effects keep together any two states on which all tests read the same. Effects that keep each reading, or
replace it by a constant, do so. Then a list that performs each test while its reading is still the original one
refines every strategy (`run_eq_of_recorded_first`). Without that condition on effects it need not: a test may expose
hidden states to a test already performed (`Expose`).

For two valves "passive, then force" refines every strategy, and "force, then passive" does not refine the passive
reading. Whether the valves are in series with flow is settled by a strategy that performs one test if there is no flow
and two otherwise, and by no list of fewer than two (`Valves.precedence`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y : Type}

namespace Model
variable {M : Model X E Y}

theorem run_eq_of_read (h : ∀ a x x', (∀ e, M.read e x = M.read e x') → ∀ e, M.read e (M.effect a x) =
    M.read e (M.effect a x')) {x x' : X} (hx : ∀ e, M.read e x = M.read e x') (t : Tree E Y) :
    M.run t x = M.run t x' := by
  refine M.run_eq_of_read_final t fun p => ?_
  induction p generalizing x x' with
  | nil => exact hx
  | cons a p ih => exact ih (h a x x' hx)

theorem run_eq_of_recorded_first (h : ∀ a x x', (∀ e, M.read e x = M.read e x') → ∀ e, M.read e (M.effect a x) =
    M.read e (M.effect a x')) {w : List E} (hw : ∀ e, ∃ p, p ++ [e] <+: w ∧ ∀ x, M.read e (M.final p x) = M.read e x)
    {x x' : X} (hx : M.run (preset w) x = M.run (preset w) x') (t : Tree E Y) : M.run t x = M.run t x' :=
  run_eq_of_read h (fun e => by
    obtain ⟨p, hp, hr⟩ := hw e
    rw [← hr x, ← hr x', (M.run_preset_eq_iff w x x').1 hx p e hp]) t

end Model

namespace Expose

/-- States are a mode and a hidden bit. `none` reads the mode and changes nothing. `some b` reads nothing, moves the
hidden bit into the mode if the mode was `b`, and otherwise erases both. -/
def model : Model (Bool × Bool) (Option Bool) Bool where
  read
    | none, x => x.1
    | some _, _ => false
  effect
    | none, x => x
    | some b, x => (x.1 == b && x.2, false)

theorem adaptive_not_fixed : model.adaptive (disagreements (fun _ => True) Prod.snd) ∧
    ¬ model.fixed (disagreements (fun _ => True) Prod.snd) := by
  constructor
  · refine ⟨.ask none fun u => preset [some u, none], (separates_iff_resolves _ _ _).2 ?_⟩
    rintro ⟨a, b⟩ ⟨a', b'⟩ - -
    revert a b a' b'
    decide
  · rintro ⟨w, hw⟩
    have : ∃ u, model.run (preset w) (u, false) = model.run (preset w) (u, true) := by
      clear hw
      induction w with
      | nil => exact ⟨true, rfl⟩
      | cons e w ih =>
        cases e with
        | none => exact ih.imp fun u h => congrArg (u :: ·) h
        | some b => exact ⟨!b, by cases b <;> rfl⟩
    obtain ⟨u, h⟩ := this
    exact hw _ _ ⟨trivial, trivial, Bool.false_ne_true⟩ h

end Expose

namespace Valves
open DisturbingSteps.Examples.Valves

/-- Two valves in series or in parallel, read passively or forced. -/
def model : Model VX VExp Bool := ⟨vObs, vEff⟩

theorem precedence :
    (∀ t, model.Refines (fun _ => True) (preset [.passive, .force true false]) t) ∧
    ¬ model.Refines (fun _ => True) (preset [.force true false, .passive]) (preset [.passive]) ∧
    (∃ t, separates (disagreements (fun _ => True) fun x => x.1 && pflow x) (model.run t) ∧
      ∀ x, (model.asks t x).length = if pflow x then 2 else 1) ∧
    ∀ w, separates (disagreements (fun _ => True) fun x => x.1 && pflow x) (model.run (preset w)) → 2 ≤ w.length := by
  refine ⟨fun t x x' _ _ he => Model.run_eq_of_read ?_ ?_ t, fun h => ?_, ?_, fun w hw => ?_⟩
  · rintro (_ | ⟨a, b⟩) x x' hx (_ | ⟨c, d⟩)
    · exact hx .passive
    · exact hx (.force c d)
    · exact hx (.force a b)
    · exact hx (.force c d)
  · have key : ∀ x x', model.run (preset [.passive, .force true false]) x =
        model.run (preset [.passive, .force true false]) x' → x.1 = x'.1 ∧ pflow x = pflow x' := by decide
    obtain ⟨h₁, h₂⟩ := key _ _ he
    rintro (_ | ⟨a, b⟩)
    · exact h₂
    · exact congrArg (flow · a b) h₁
  · exact absurd (h (true, true, true) (true, false, false) trivial trivial rfl) (by decide)
  · refine ⟨.ask .passive fun y => if y then preset [.force true false] else .done (),
      (separates_iff_resolves _ _ _).2 fun x x' _ _ => ?_, by decide⟩
    revert x x'
    decide
  · match w with
    | [] => exact absurd rfl (hw (true, true, true) (true, false, false) ⟨trivial, trivial, by decide⟩)
    | [.passive] => exact absurd rfl (hw (true, true, true) (false, true, true) ⟨trivial, trivial, by decide⟩)
    | [.force a b] => exact absurd rfl (hw (true, true, true) (true, false, false) ⟨trivial, trivial, by decide⟩)
    | _ :: _ :: _ => simp

end Valves
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
