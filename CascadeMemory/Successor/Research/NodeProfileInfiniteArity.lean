import Mathlib

/-!
# The n-ary node substitution needs finitely many children (B035, critic-1)

`ResponseProfileTree.node_profile_congr` assumes `[Fintype J]`. This file shows the
assumption is necessary: with children indexed by `ℕ`, each `Bool`, the criterion
"the node state is eventually `false`" has every child profile constant in the child's
state (changing one coordinate never changes eventual behaviour), yet the all-`true`
and all-`false` node states have different node profiles.
-/

namespace NodeProfileInfiniteArity

/-- Eventually-false criterion on `ℕ → Bool`, with trivial exterior `Unit`. -/
def evQ (y : ℕ → Bool) (_ : Unit) : Prop := ∃ n, ∀ m ≥ n, y m = false

theorem evQ_update (z : ℕ → Bool) (j : ℕ) (b b' : Bool) (e : Unit) :
    evQ (Function.update z j b) e ↔ evQ (Function.update z j b') e := by
  have key : ∀ c c' : Bool, evQ (Function.update z j c) e → evQ (Function.update z j c') e := by
    rintro c c' ⟨n, hn⟩
    refine ⟨max n (j + 1), fun m hm => ?_⟩
    have hmj : m ≠ j := by omega
    have h1 := hn m (le_trans (le_max_left _ _) hm)
    rw [Function.update_of_ne hmj] at h1 ⊢
    exact h1
  exact ⟨key b b', key b' b⟩

/-- Child profiles (coordinate `j` overwritten, as in `ResponseProfileTree.childProf`)
agree for the all-`true` and all-`false` node states, but the node profiles differ. -/
theorem infinite_arity_counterexample :
    (∀ j : ℕ, (fun (z : ℕ → Bool) e => evQ (Function.update z j ((fun _ => true) j)) e) =
      (fun z e => evQ (Function.update z j ((fun _ => false) j)) e)) ∧
    evQ (fun _ => true) ≠ evQ (fun _ => false) := by
  refine ⟨fun j => ?_, fun h => ?_⟩
  · funext z e
    exact propext (evQ_update z j _ _ e)
  · have h2 : evQ (fun _ => false) () := ⟨0, fun _ _ => rfl⟩
    rw [← h] at h2
    obtain ⟨n, hn⟩ := h2
    exact Bool.noConfusion (hn n le_rfl)

/-- Hence the conclusion of `node_profile_congr` fails without `Fintype J`. -/
theorem not_node_profile_congr_nat :
    ¬ ∀ y y' : ℕ → Bool,
      (∀ j, (fun (z : ℕ → Bool) e => evQ (Function.update z j (y j)) e) =
        (fun z e => evQ (Function.update z j (y' j)) e)) → evQ y = evQ y' := by
  intro H
  exact infinite_arity_counterexample.2
    (H _ _ infinite_arity_counterexample.1)

end NodeProfileInfiniteArity
