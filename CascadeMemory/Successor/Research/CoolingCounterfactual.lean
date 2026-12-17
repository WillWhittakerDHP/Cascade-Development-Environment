import Mathlib
import Research.DisturbingSteps

open DisturbingSteps (Determined before diag run step undisturbed)
open DisturbingSteps.Panel (PTest PX cool cool_iterate_fst pT pr)

/-!
# A non-degenerate witness for "the counterfactual settled without its original" (B044 critic-1)

Review of card sn5ea4cs item 1. `step`, `run`, `diag`, `Determined`, `before`, `undisturbed`,
the panel `PX`, `PTest`, `pr`, `pT` and the cooling dynamics `cool` are those of
`Research/DisturbingSteps.lean` (`DisturbingSteps.*`, `DisturbingSteps.Panel.*`).

The card's `Panel.feel_cooling` uses `cool (t, d) = (false, d)`: the undisturbed temperature
at `n ≥ 1` is `false` for every original, so it is settled before any test
(`cool_settled_from_diag`). Here `equil (t, d) = (d, d)` (a closed panel equilibrates with its
draft): the undisturbed temperature at `n ≥ 1` is open at the start (`equil_open_from_diag`),
settled after `feel`, while the earlier temperature stays open (`feel_equil`).
-/

namespace CoolingCounterfactual

/-- Equilibration with the draft. -/
def equil : PX → PX
  | (_, d) => (d, d)

theorem equil_iterate (n : ℕ) (x : PX) : equil^[n + 1] x = (x.2, x.2) := by
  induction n with
  | zero => obtain ⟨t, d⟩ := x; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; rfl

theorem mem_feel (x₀ x : PX) :
    (x₀, x) ∈ run pr pT [(.feel, true)] diag ↔ x₀.2 = true ∧ x = (true, true) := by
  obtain ⟨t, d⟩ := x₀
  simp only [run, step, diag, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨q1, q2⟩, hq, hy, rfl, rfl⟩
    obtain ⟨a, b⟩ := q2
    simp only at hq hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    simp only [pr] at hy
    subst hy
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨((t, true), (t, true)), rfl, rfl, rfl, rfl⟩

/-- The card's cooling target is settled with no test at all: it is constant. -/
theorem cool_settled_from_diag (n : ℕ) :
    Determined (diag : Set (PX × PX)) (undisturbed Prod.fst cool (n + 1)) := by
  intro p _ q _
  simp only [undisturbed, cool_iterate_fst]

/-- With equilibration, the undisturbed temperature is open before any test. -/
theorem equil_open_from_diag (n : ℕ) :
    ¬ Determined (diag : Set (PX × PX)) (undisturbed Prod.fst equil (n + 1)) := by
  intro h
  have := h ((true, true), (true, true)) rfl ((true, false), (true, false)) rfl
  simp [undisturbed, equil_iterate] at this

/-- After `feel`, the earlier temperature is open while the undisturbed temperature at every
horizon `n ≥ 1` is settled — and that target was open beforehand. -/
theorem feel_equil :
    ¬ Determined (run pr pT [(.feel, true)] diag) (before Prod.fst) ∧
      ∀ n, Determined (run pr pT [(.feel, true)] diag) (undisturbed Prod.fst equil (n + 1)) := by
  refine ⟨fun h => ?_, fun n => ?_⟩
  · have := h ((true, true), (true, true)) ((mem_feel _ _).2 ⟨rfl, rfl⟩)
      ((false, true), (true, true)) ((mem_feel _ _).2 ⟨rfl, rfl⟩)
    simp [before] at this
  · rintro ⟨a, x⟩ ha ⟨b, x'⟩ hb
    rw [mem_feel] at ha hb
    simp [undisturbed, equil_iterate, ha.1, hb.1]

end CoolingCounterfactual
