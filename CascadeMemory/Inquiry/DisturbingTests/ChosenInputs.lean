import CascadeMemory.Inquiry.DisturbingTests.ExperimentPlans
import CascadeMemory.Inquiry.Resolution.LinearTargets

/-!
# Inputs chosen from the readings, and positions that are forced

For one known linear law, inputs chosen from the readings so far resolve the same targets of the initial condition as
inputs fixed in advance (`feedback_resolves_iff`), and the full record resolves a linear target of the state at date `t`
iff the target vanishes on what the law makes of the unseen states by then (`feedback_dated_iff`).

Forcing two valves tells series from parallel iff they are forced to different positions
(`valves_force_identifies_org_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests

open Cascade.Observation Resolution.LinearTargets

section Linear

variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W)

/-- `u x` is the input sequence applied when the initial condition is `x`. Each input depends on `x` only through the
readings up to its date; a preset input is a constant `u`. -/
def ChosenFromReadings (u : V → ℕ → U) : Prop :=
  ∀ x x' k, (∀ j ≤ k, C (traj A B (u x) x j) = C (traj A B (u x') x' j)) → u x k = u x' k

variable {A B C} {u : V → ℕ → U}

theorem traj_congr {v w : ℕ → U} (x : V) {n : ℕ} (h : ∀ k < n, v k = w k) : traj A B v x n = traj A B w x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [traj, traj, ih fun k hk => h k (hk.trans n.lt_succ_self), h n n.lt_succ_self]

theorem feedback_readings_eq_iff (hu : ChosenFromReadings A B C u) (x x' : V) (N : ℕ) :
    (∀ k < N, C (traj A B (u x) x k) = C (traj A B (u x') x' k)) ↔ ∀ k < N, C ((A ^ k) x) = C ((A ^ k) x') := by
  have key (k) (h : ∀ j < k, C (traj A B (u x) x j) = C (traj A B (u x') x' j)) :
      C (traj A B (u x) x k) = C (traj A B (u x') x' k) ↔ C ((A ^ k) x) = C ((A ^ k) x') := by
    rw [linear_output_split, linear_output_split A B C (u x'),
      traj_congr 0 fun j hj => hu x x' j fun i hi => h i (hi.trans_lt hj), add_left_inj]
  refine ⟨fun h k hk => (key k fun j hj => h j (hj.trans hk)).1 (h k hk), fun h k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih => exact fun hk => (key k fun j hj => ih j hj (hj.trans hk)).2 (h k hk)

theorem feedback_resolves_iff {Z : Type} (hu : ChosenFromReadings A B C u) (v : ℕ → U) (N : ℕ) (Γ : Set V) (F : V → Z) :
    Resolves Γ (fun x (k : Fin N) => C (traj A B (u x) x k)) F ↔
      Resolves Γ (fun x (k : Fin N) => C (traj A B v x k)) F := by
  have hv : ChosenFromReadings A B C fun _ => v := fun _ _ _ _ => rfl
  simp only [Resolves, funext_iff, Fin.forall_iff, feedback_readings_eq_iff hu, feedback_readings_eq_iff hv]

theorem feedback_dated_iff {Y : Type} [AddCommGroup Y] [Module K Y] (hu : ChosenFromReadings A B C u) (F : V →ₗ[K] Y)
    (t : ℕ) : Resolves Set.univ (fun x k => C (traj A B (u x) x k)) (fun x => F (traj A B (u x) x t)) ↔
      ∀ d ∈ Recovery.neverSeen A C, F ((A ^ t) d) = 0 := by
  rw [← datedResolved_iff]
  simp only [Resolves, DatedResolved, Set.mem_univ, true_imp_iff, funext_iff]
  refine forall₂_congr fun x x' => ?_
  have h : (∀ k, C (traj A B (u x) x k) = C (traj A B (u x') x' k)) ↔ ∀ k, C ((A ^ k) x) = C ((A ^ k) x') :=
    ⟨fun h k => (feedback_readings_eq_iff hu x x' (k + 1)).1 (fun j _ => h j) k k.lt_succ_self,
      fun h k => (feedback_readings_eq_iff hu x x' (k + 1)).2 (fun j _ => h j) k k.lt_succ_self⟩
  rw [← h]
  refine forall_congr' fun hr => ?_
  rw [traj_split, traj_split A B (u x'), traj_congr 0 fun k _ => hu x x' k fun j _ => hr j, map_add, map_add,
    add_left_inj]

end Linear

theorem valves_force_identifies_org_iff (a b : Bool) :
    Resolves Set.univ (vObs (.force a b)) Prod.fst ↔ a ≠ b := by
  constructor
  · rintro h rfl
    exact absurd (h (true, a, a) trivial (false, a, a) trivial (by simp [vObs, flow])) (by simp)
  · rintro h ⟨o, _⟩ - ⟨o', _⟩ - e
    revert h e
    cases a <;> cases b <;> cases o <;> cases o' <;> simp [vObs, flow]

end Cascade.Inquiry.DisturbingTests
