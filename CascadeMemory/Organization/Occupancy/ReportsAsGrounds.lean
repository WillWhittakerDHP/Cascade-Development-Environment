import CascadeMemory.DutyAssignment.Rules.WeakestRule

/-!
# When a reading of a report is a ground on the recorded histories

A set of situations is a ground on what is recorded of them exactly when it does not separate situations with one record
(`DutyAssignment.isRule_iff`).  Here a situation gives the occupant of a place at each time and the condition of each
bearer at each time, and its record is `ρ` of the occupancy with what the place reads at each time.

For a criterion `γ` on occupancies, such as `occ s = occ t`, consider the report that `γ` holds and the occupant at `t`
has condition `v`.  If there is a condition, this is a ground for every `v` exactly when `ρ` determines `γ`
(`criterion_ground_iff`).  From the readings of the place alone, the report that the occupants at `s` and `t` are the
same and have condition `v` at `t` is not a ground, if `s ≠ t` and there are two bearers (`same_occupant_not_ground`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy

variable {T K V R : Type*}

theorem criterion_ground_iff [Nonempty V] (ρ : (T → K) → R) (γ : (T → K) → Prop) (t : T) :
    (∀ v : V, ∃ ψ : Set (R × (T → V)), {w : (T → K) × (K → T → V) | γ w.1 ∧ w.2 (w.1 t) t = v} =
        (fun w => (ρ w.1, fun r => w.2 (w.1 r) r)) ⁻¹' ψ) ↔
      ∀ o o', ρ o = ρ o' → (γ o ↔ γ o') := by
  simp only [DutyAssignment.isRule_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
  constructor
  · intro h o o' e
    obtain ⟨v⟩ := ‹Nonempty V›
    simpa using h v (o, fun _ _ => v) (o', fun _ _ => v) ⟨e, rfl⟩
  · rintro h v w w' ⟨e, e'⟩
    rw [h _ _ e, show w.2 (w.1 t) t = _ from congrFun e' t]

theorem same_occupant_not_ground [Nontrivial K] {s t : T} (hst : s ≠ t) (v : V) :
    ¬ ∃ ψ : Set (T → V), {w : (T → K) × (K → T → V) | w.1 s = w.1 t ∧ w.2 (w.1 t) t = v} =
      (fun w r => w.2 (w.1 r) r) ⁻¹' ψ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne K
  rw [DutyAssignment.isRule_iff]
  intro h
  simpa [hst.symm, hab.symm] using h (fun _ => a, fun _ _ => v) (Function.update (fun _ => a) s b, fun _ _ => v) rfl

end Cascade.Organization.Occupancy
