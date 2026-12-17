import Mathlib
import Cascade.Support

/-!
# What a calibration must reveal

`wins π m`: strategy `π` settles the target in mode `m`.
A *calibration* is a relation `R : M → O → Prop`: in mode `m`, outcome `o` may occur.
It is *sufficient* when some strategy chosen from the outcome wins whatever mode produced it.
`Refines R R'`: `R` is at least as informative as `R'` (deterministic post-processing of its outcome
yields a possible `R'` outcome).

Result: the relation "the outcome names a strategy that wins here" is the weakest sufficient
calibration: a calibration is sufficient iff it refines it. Among *deterministic* calibrations
(partitions of the modes) there need be no weakest one (three-mode example below).
-/

namespace B042.Calibration

section General
variable {M S : Type*} (wins : S → M → Prop)

def Sufficient {O : Type*} (R : M → O → Prop) : Prop :=
  ∃ σ : O → S, ∀ m o, R m o → wins (σ o) m

def Refines {O O' : Type*} (R : M → O → Prop) (R' : M → O' → Prop) : Prop :=
  ∃ g : O → O', ∀ m o, R m o → R' m (g o)

/-- The canonical calibration: it reports some strategy that wins in the actual mode. -/
def canonical : M → S → Prop := fun m π => wins π m

theorem canonical_sufficient : Sufficient wins (canonical wins) :=
  ⟨id, fun _ _ h => h⟩

/-- The canonical calibration can always produce an outcome exactly when `∀ m, ∃ π, wins π m`. -/
theorem canonical_total_iff : (∀ m, ∃ π, canonical wins m π) ↔ ∀ m, ∃ π, wins π m :=
  Iff.rfl

/-- Sufficiency is exactly refining the canonical calibration: it is the weakest sufficient one. -/
theorem sufficient_iff_refines_canonical {O : Type*} (R : M → O → Prop) :
    Sufficient wins R ↔ Refines R (canonical wins) :=
  Iff.rfl

theorem sufficient_of_refines {O O' : Type*} {R : M → O → Prop} {R' : M → O' → Prop}
    (h : Refines R R') (h' : Sufficient wins R') : Sufficient wins R := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨σ, hσ⟩ := h'
  exact ⟨σ ∘ g, fun m o hmo => hσ m (g o) (hg m o hmo)⟩

/-- The uninformative calibration is sufficient iff one strategy wins in every mode (`∃π∀e`). -/
theorem trivial_sufficient_iff :
    Sufficient wins (fun (_ : M) (_ : Unit) => True) ↔ ∃ π, ∀ m, wins π m := by
  constructor
  · rintro ⟨σ, h⟩; exact ⟨σ (), fun m => h m () trivial⟩
  · rintro ⟨π, h⟩; exact ⟨fun _ => π, fun m _ _ => h m⟩

/-- Converse (possibilistic Blackwell): `R` refines `R'` iff `R` is sufficient for every decision
problem for which `R'` is. So refinement is not a convenience: it is exactly "never worse for
worst-case use". -/
theorem refines_iff_forall_sufficient.{u} {O : Type*} {O' : Type u} (R : M → O → Prop)
    (R' : M → O' → Prop) :
    Refines R R' ↔ ∀ (S' : Type u) (w : S' → M → Prop), Sufficient w R' → Sufficient w R := by
  constructor
  · intro h S' w h'; exact sufficient_of_refines w h h'
  · intro h
    exact h O' (fun o' m => R' m o') ⟨id, fun _ _ hmo => hmo⟩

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

/-- No strategy settles modes 0 and 2 together. -/
theorem no_joint_0_2 (π : Strat) : ¬ (wins3 π 0 ∧ wins3 π 2) := by
  rintro ⟨h0, h2⟩
  obtain ⟨i, d⟩ := π
  cases i
  · have a := h2 true; have b := h2 false
    simp [reading, usable] at a b; rw [a] at b; exact absurd b (by decide)
  · have a := h0 true; have b := h0 false
    simp [reading, usable] at a b; rw [a] at b; exact absurd b (by decide)

theorem no_uniform_strategy : ¬ ∃ π, ∀ m, wins3 π m :=
  fun ⟨π, h⟩ => no_joint_0_2 π ⟨h 0, h 2⟩

/-- A deterministic calibration is a function of the mode. -/
def graph {O : Type*} (f : Fin 3 → O) : Fin 3 → O → Prop := fun m o => o = f m

theorem det_sufficient_separates {O : Type*} (f : Fin 3 → O)
    (h : Sufficient wins3 (graph f)) : f 0 ≠ f 2 := by
  obtain ⟨σ, hσ⟩ := h
  intro e
  exact no_joint_0_2 (σ (f 0)) ⟨hσ 0 _ rfl, hσ 2 _ (by simp [graph, e])⟩

/-- Partition {0}|{1,2}. -/
def P2 : Fin 3 → Bool := fun m => decide (m = 0)

theorem P1_sufficient : Sufficient wins3 (graph Cascade.Support.Alternatives.q) :=
  ⟨fun b => (b, id), by
    intro m o h; subst h; fin_cases m <;> decide⟩

theorem P2_sufficient : Sufficient wins3 (graph P2) :=
  ⟨fun b => (!b, id), by
    intro m o h; subst h; fin_cases m <;> decide⟩

/-- No sufficient deterministic calibration is coarser than both `Cascade.Support.Alternatives.q` and `P2`:
there is no weakest deterministic sufficient calibration. -/
theorem no_common_coarsening {O : Type*} (f : Fin 3 → O)
    (h1 : Refines (graph Cascade.Support.Alternatives.q) (graph f)) (h2 : Refines (graph P2) (graph f)) :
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

/-- `Cascade.Support.Alternatives.q` and `P2` are incomparable. -/
theorem P1_P2_incomparable :
    ¬ Refines (graph Cascade.Support.Alternatives.q) (graph P2) ∧ ¬ Refines (graph P2) (graph Cascade.Support.Alternatives.q) := by
  constructor
  · rintro ⟨g, hg⟩
    have a := hg 0 _ rfl; have b := hg 1 _ rfl
    simp only [graph] at a b
    have : P2 0 = P2 1 := by rw [← a, ← b]; rfl
    exact absurd this (by decide)
  · rintro ⟨g, hg⟩
    have a := hg 1 _ rfl; have b := hg 2 _ rfl
    simp only [graph] at a b
    have : Cascade.Support.Alternatives.q 1 = Cascade.Support.Alternatives.q 2 := by rw [← a, ← b]; rfl
    exact absurd this (by decide)

/-- Both partitions refine the canonical (nondeterministic) calibration, which in mode 1
may answer either "read A" or "read B". -/
theorem P1_refines_canonical : Refines (graph Cascade.Support.Alternatives.q) (canonical wins3) :=
  (sufficient_iff_refines_canonical wins3 _).1 P1_sufficient
theorem P2_refines_canonical : Refines (graph P2) (canonical wins3) :=
  (sufficient_iff_refines_canonical wins3 _).1 P2_sufficient

end ThreeModes

end B042.Calibration
