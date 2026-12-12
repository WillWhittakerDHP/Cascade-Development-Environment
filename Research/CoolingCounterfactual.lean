import Mathlib

/-!
# A non-degenerate witness for "the counterfactual settled without its original" (B044 critic-1)

Review of card sn5ea4cs item 1. `step`, `run`, `diag`, `Determined`, `before`, `undisturbed`,
the panel `PX`, `PTest`, `pr`, `pT` are verbatim copies of `DisturbingSteps.*` at
exp:e30ec5614afa467dcfbd72f78b8f07e1cfd99064 (Research/DisturbingSteps.lean).

The card's `Panel.feel_cooling` uses `cool (t, d) = (false, d)`: the undisturbed temperature
at `n ≥ 1` is `false` for every original, so it is settled before any test
(`cool_settled_from_diag`). Here `equil (t, d) = (d, d)` (a closed panel equilibrates with its
draft): the undisturbed temperature at `n ≥ 1` is open at the start (`equil_open_from_diag`),
settled after `feel`, while the earlier temperature stays open (`feel_equil`).
-/

namespace CoolingCounterfactual

section Frame
variable {E X Y Z : Type*} (r : E → X → Y) (T : E → X → X)

def step (e : E) (y : Y) (H : Set (X × X)) : Set (X × X) :=
  {p | ∃ q ∈ H, r e q.2 = y ∧ p = (q.1, T e q.2)}

def run : List (E × Y) → Set (X × X) → Set (X × X)
  | [], H => H
  | (e, y) :: es, H => run es (step r T e y H)

def diag : Set (X × X) := {p | p.2 = p.1}

def Determined (H : Set (X × X)) (f : X × X → Z) : Prop := ∀ p ∈ H, ∀ q ∈ H, f p = f q

variable (g : X → Z)
def before : X × X → Z := fun p => g p.1
def undisturbed (U : X → X) (n : ℕ) : X × X → Z := fun p => g (U^[n] p.1)
end Frame

abbrev PX := Bool × Bool

inductive PTest | feel | thermo
  deriving DecidableEq

def pr : PTest → PX → Bool
  | .feel, (_, d) => d
  | .thermo, (t, _) => t

def pT : PTest → PX → PX
  | _, (_, d) => (d, d)

def cool : PX → PX
  | (_, d) => (false, d)

/-- Equilibration with the draft. -/
def equil : PX → PX
  | (_, d) => (d, d)

theorem equil_iterate (n : ℕ) (x : PX) : equil^[n + 1] x = (x.2, x.2) := by
  induction n with
  | zero => obtain ⟨t, d⟩ := x; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; rfl

theorem cool_iterate_fst (n : ℕ) (x : PX) : (cool^[n + 1] x).1 = false := by
  rw [Function.iterate_succ_apply']
  obtain ⟨t, d⟩ := cool^[n] x
  rfl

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
