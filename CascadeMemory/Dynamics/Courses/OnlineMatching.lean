import CascadeMemory.Dynamics.Courses.Excursions
import CascadeMemory.Histories.Equivalence.SamePresent

/-!
# Matching a run step by step, and matching it afterwards

A causal strategy answers each step of a run from `x` by a step of its own from `x'`, knowing only the steps so far.
One exists exactly when some simulation relates `x` to `x'` (`exists_strategy_iff`).  Inclusion of continuation words
gives a matching run only once the whole word is known.  The two agree when the matching side is
deterministic on what it can reach (`traces_subset_iff_sim`).  Determinism of the matched side is not enough: in
`Examples.BranchingLaw` every present reachable from `0` is deterministic, `0` and `1` have the same traces, and no
simulation relates `0` to `1` (`condTrace_eq` and `no_plain_sim` in `Examples/TraceLimits.lean`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses
open Runs Histories.Equivalence
open Bisimulation (LTS)

variable {X L : Type} {S : LTS X L}

/-- `h`, latest step first, is the record of a run from `x` that has reached the second argument. -/
inductive RunRecord (S : LTS X L) (x : X) : List (L × X) → X → Prop
  | nil : RunRecord S x [] x
  | cons {h : List (L × X)} {y y' : X} {a : L} : RunRecord S x h y → S.step a y y' → RunRecord S x ((a, y') :: h) y'

theorem exists_strategy_iff (C : X → Prop) (x x' : X) :
    (∃ σ : List (L × X) → X, σ [] = x' ∧ ∀ h y, RunRecord S x h y → (C y ↔ C (σ h)) ∧
        ∀ a y', S.step a y y' → S.step a (σ h) (σ ((a, y') :: h))) ↔
      ∃ r, IsSim S C r ∧ r x x' := by
  classical
  constructor
  · rintro ⟨σ, h0, hσ⟩
    refine ⟨fun y z => ∃ h, RunRecord S x h y ∧ σ h = z, ⟨?_, ?_⟩, [], .nil, h0⟩
    · rintro y _ ⟨h, hh, rfl⟩; exact (hσ h y hh).1
    · rintro y _ a y' ⟨h, hh, rfl⟩ hs; exact ⟨_, (hσ h y hh).2 a y' hs, _, .cons hh hs, rfl⟩
  · rintro ⟨r, hr, hx⟩
    let next (z : X) (e : L × X) : X := if h : ∃ z', S.step e.1 z z' ∧ r e.2 z' then h.choose else z
    let σ : List (L × X) → X := List.foldr (fun e z => next z e) x'
    have key {y z y' a} (h : r y z) (hs : S.step a y y') : S.step a z (next z (a, y')) ∧ r y' (next z (a, y')) := by
      have he := hr.2 y z a y' h hs
      simpa only [next, dif_pos he] using he.choose_spec
    have inv {h y} (hh : RunRecord S x h y) : r y (σ h) := by
      induction hh with
      | nil => exact hx
      | cons _ hs ih => exact (key ih hs).2
    exact ⟨σ, rfl, fun h y hh => ⟨hr.1 _ _ (inv hh), fun a y' hs => (key (inv hh) hs).1⟩⟩

theorem traces_subset_iff_sim {x x' : X}
    (hD : ∀ y, Reach S x' y → ∀ a z z', S.step a y z → S.step a y z' → z = z') :
    Traces S x ⊆ Traces S x' ↔ ∃ r, IsSim S (fun _ => True) r ∧ r x x' := by
  refine ⟨fun h => ⟨fun y y' => Reach S x' y' ∧ Traces S y ⊆ Traces S y', ⟨fun _ _ _ => Iff.rfl, ?_⟩, .refl S x', h⟩,
    fun ⟨r, hr, h⟩ w ⟨z, hz⟩ => (sim_run hr h hz).imp fun _ h => h.1⟩
  rintro y y' a z ⟨hy, h⟩ hs
  obtain ⟨_, h₁⟩ := h ⟨z, .single hs⟩
  obtain ⟨z', hz', -⟩ := Run.cons_iff.1 h₁
  refine ⟨z', hz', hy.trans ⟨[a], .single hz'⟩, fun w ⟨u, hu⟩ => ?_⟩
  obtain ⟨u', h₂⟩ := h ⟨u, .cons hs hu⟩
  obtain ⟨z'', hz'', h₃⟩ := Run.cons_iff.1 h₂
  exact ⟨u', hD y' hy a _ _ hz'' hz' ▸ h₃⟩

end Cascade.Dynamics.Courses
