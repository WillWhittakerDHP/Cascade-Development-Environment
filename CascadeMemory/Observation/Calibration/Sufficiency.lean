import Mathlib

/-!
# What a calibration must reveal

`wins π m`: strategy `π` settles the target in mode `m`.
A *calibration* is a relation `R : M → O → Prop`: in mode `m`, outcome `o` may occur.
It is *sufficient* when some strategy chosen from the outcome wins whatever mode produced it.
`Refines R R'`: `R` is at least as informative as `R'` (deterministic post-processing of its outcome
yields a possible `R'` outcome).

The relation "the outcome names a strategy that wins here" (the *canonical* calibration, which is `flip wins`) is the
weakest sufficient calibration: a calibration is sufficient iff it refines it (`sufficient_iff_refines_canonical`).
`R` refines `R'` iff `R` is sufficient for every decision problem for which `R'` is (`refines_iff_forall_sufficient`);
the problems whose strategies lie in the universe of the modes suffice (`refines_iff_forall_sufficient_modeUniv`).
The calibration without outcomes refines every calibration (`empty_refines`), so it is sufficient for every problem.  A
sufficient calibration with an outcome in every mode exists iff some strategy wins in each mode
(`exists_total_sufficient_iff`).
Among *deterministic* calibrations (partitions of the modes) there need be no weakest sufficient one: in the three-mode
example no sufficient one is coarser than both `P1` and `P2` (`no_common_coarsening`).
-/

namespace Cascade.Observation.Calibration

section General
variable {M S : Type*} (wins : S → M → Prop)

/-- Some strategy chosen from the outcome wins in every mode that can produce it.  A mode in which `R` has no outcome
imposes no condition, here and in `Refines` (`empty_refines`). -/
def Sufficient {O : Type*} (R : M → O → Prop) : Prop :=
  ∃ σ : O → S, ∀ m o, R m o → wins (σ o) m

def Refines {O O' : Type*} (R : M → O → Prop) (R' : M → O' → Prop) : Prop :=
  ∃ g : O → O', ∀ m o, R m o → R' m (g o)

theorem canonical_sufficient : Sufficient wins (flip wins) :=
  ⟨id, fun _ _ h => h⟩

theorem sufficient_iff_refines_canonical {O : Type*} (R : M → O → Prop) :
    Sufficient wins R ↔ Refines R (flip wins) :=
  Iff.rfl

theorem sufficient_of_refines {O O' : Type*} {R : M → O → Prop} {R' : M → O' → Prop}
    (h : Refines R R') (h' : Sufficient wins R') : Sufficient wins R := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨σ, hσ⟩ := h'
  exact ⟨σ ∘ g, fun m o hmo => hσ m (g o) (hg m o hmo)⟩

theorem trivial_sufficient_iff :
    Sufficient wins (fun (_ : M) (_ : Unit) => True) ↔ ∃ π, ∀ m, wins π m := by
  constructor
  · rintro ⟨σ, h⟩; exact ⟨σ (), fun m => h m () trivial⟩
  · rintro ⟨π, h⟩; exact ⟨fun _ => π, fun m _ _ => h m⟩

theorem refines_iff_forall_sufficient.{u} {O : Type*} {O' : Type u} (R : M → O → Prop)
    (R' : M → O' → Prop) :
    Refines R R' ↔ ∀ (S' : Type u) (w : S' → M → Prop), Sufficient w R' → Sufficient w R := by
  constructor
  · intro h S' w h'; exact sufficient_of_refines w h h'
  · intro h
    exact h O' (fun o' m => R' m o') ⟨id, fun _ _ hmo => hmo⟩

theorem empty_refines {M O' : Type*} (R' : M → O' → Prop) :
    Refines (fun (_ : M) (_ : Empty) => False) R' :=
  ⟨fun e => e.elim, fun _ _ h => h.elim⟩

theorem exists_total_sufficient_iff.{u, v} {M : Type u} {S : Type v} (wins : S → M → Prop) :
    (∃ (O : Type v) (R : M → O → Prop), (∀ m, ∃ o, R m o) ∧ Sufficient wins R) ↔
      ∀ m, ∃ π, wins π m := by
  constructor
  · rintro ⟨O, R, ht, σ, hσ⟩ m
    obtain ⟨o, ho⟩ := ht m
    exact ⟨σ o, hσ m o ho⟩
  · intro h
    exact ⟨S, flip wins, h, canonical_sufficient wins⟩

theorem refines_iff_forall_sufficient_modeUniv.{u, v, w} {M : Type u} {O : Type v} {O' : Type w}
    (R : M → O → Prop) (R' : M → O' → Prop) :
    Refines R R' ↔ ∀ (S' : Type u) (wn : S' → M → Prop), Sufficient wn R' → Sufficient wn R := by
  constructor
  · intro h S' wn h'; exact sufficient_of_refines wn h h'
  · intro h
    -- strategies: the sections of `R'`, as subsets of `M`
    let S' : Type u := {A : Set M // ∃ o', A = {m | R' m o'}}
    obtain ⟨σ, hσ⟩ := h S' (fun A m => m ∈ A.1)
      ⟨fun o' => ⟨{m | R' m o'}, o', rfl⟩, fun _ _ hmo => hmo⟩
    classical
    refine ⟨fun o => Classical.choose (σ o).2, fun m o hmo => ?_⟩
    have hm : m ∈ (σ o).1 := hσ m o hmo
    have e := Classical.choose_spec (σ o).2
    rw [e] at hm
    exact hm

end General

/-! ## Three modes, one reading -/
section ThreeModes

/-- Instruments: `false` = A, `true` = B. Mode 0: only A usable; 1: both; 2: only B. -/
def usable : Fin 3 → Bool → Bool
  | 0, i => !i
  | 1, _ => true
  | 2, i => i

def reading (m : Fin 3) (i x : Bool) : Bool := if usable m i then x else false

abbrev Strat := Bool × (Bool → Bool)

def wins3 (π : Strat) (m : Fin 3) : Prop := ∀ x, π.2 (reading m π.1 x) = x

instance (π : Strat) (m : Fin 3) : Decidable (wins3 π m) := by
  unfold wins3; infer_instance

theorem readA_wins_0 : wins3 (false, id) 0 := by decide
theorem readA_wins_1 : wins3 (false, id) 1 := by decide
theorem readB_wins_1 : wins3 (true, id) 1 := by decide
theorem readB_wins_2 : wins3 (true, id) 2 := by decide

theorem no_joint_0_2 (π : Strat) : ¬ (wins3 π 0 ∧ wins3 π 2) := by
  rintro ⟨h0, h2⟩
  obtain ⟨i, d⟩ := π
  cases i
  · have a := h2 true; have b := h2 false
    simp [reading, usable] at a b; rw [a] at b; exact absurd b (by decide)
  · have a := h0 true; have b := h0 false
    simp [reading, usable] at a b; rw [a] at b; exact absurd b (by decide)

/-- A deterministic calibration is a function of the mode. -/
def graph {O : Type*} (f : Fin 3 → O) : Fin 3 → O → Prop := fun m o => o = f m

theorem det_sufficient_separates {O : Type*} (f : Fin 3 → O)
    (h : Sufficient wins3 (graph f)) : f 0 ≠ f 2 := by
  obtain ⟨σ, hσ⟩ := h
  intro e
  exact no_joint_0_2 (σ (f 0)) ⟨hσ 0 _ rfl, hσ 2 _ (by simp [graph, e])⟩

/-- Partition {0}|{1,2}. -/
def P2 : Fin 3 → Bool := fun m => decide (m = 0)

/-- Partition {0,1}|{2}. -/
def P1 : Fin 3 → Bool := fun m => decide (m = 2)

theorem P1_sufficient : Sufficient wins3 (graph P1) :=
  ⟨fun b => (b, id), by
    intro m o h; subst h; fin_cases m <;> decide⟩

theorem P2_sufficient : Sufficient wins3 (graph P2) :=
  ⟨fun b => (!b, id), by
    intro m o h; subst h; fin_cases m <;> decide⟩

theorem no_common_coarsening {O : Type*} (f : Fin 3 → O)
    (h1 : Refines (graph P1) (graph f)) (h2 : Refines (graph P2) (graph f)) :
    ¬ Sufficient wins3 (graph f) := by
  intro hs
  obtain ⟨g1, hg1⟩ := h1
  obtain ⟨g2, hg2⟩ := h2
  have e01 : f 0 = f 1 := by
    have a := hg1 0 _ rfl; have b := hg1 1 _ rfl
    simp only [graph] at a b
    rw [← a, ← b]; rfl
  have e12 : f 1 = f 2 := by
    have a := hg2 1 _ rfl; have b := hg2 2 _ rfl
    simp only [graph] at a b
    rw [← a, ← b]; rfl
  exact det_sufficient_separates f hs (e01.trans e12)

theorem P1_P2_incomparable :
    ¬ Refines (graph P1) (graph P2) ∧ ¬ Refines (graph P2) (graph P1) := by
  constructor
  · rintro ⟨g, hg⟩
    have a := hg 0 _ rfl; have b := hg 1 _ rfl
    simp only [graph] at a b
    have : P2 0 = P2 1 := by rw [← a, ← b]; rfl
    exact absurd this (by decide)
  · rintro ⟨g, hg⟩
    have a := hg 1 _ rfl; have b := hg 2 _ rfl
    simp only [graph] at a b
    have : P1 1 = P1 2 := by rw [← a, ← b]; rfl
    exact absurd this (by decide)

theorem P1_refines_canonical : Refines (graph P1) (flip wins3) :=
  (sufficient_iff_refines_canonical wins3 _).1 P1_sufficient
theorem P2_refines_canonical : Refines (graph P2) (flip wins3) :=
  (sufficient_iff_refines_canonical wins3 _).1 P2_sufficient

end ThreeModes

end Cascade.Observation.Calibration
