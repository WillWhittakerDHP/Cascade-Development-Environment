import CascadeMemory.Organization.ElementField.FieldFormula
import Mathlib.Logic.Function.DependsOn
import Mathlib.Data.Set.Piecewise

/-!
# A region of bearers that suffices for a located question

Split everything required of the values, laws and per-bearer sets together, into requirements `M` that read only the
bearers in `U` and requirements `N` that read only those in `W`.  For an answer in `U`, all that matters about `N` is
which values on the shared bearers `U ∩ W` it lets be completed (`field_region`).  If nothing is shared, it is only
whether `N` can be met.  No bound on the number of steps between linked bearers gives such a region: along a chain of
equalities the set at any distance can decide the answer (`no_step_bound`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField
open Cascade.Answer

variable {X V : Type}

theorem field_region {U W : Set X} {M N : (X → V) → Prop} (hM : DependsOn M U) (hN : DependsOn N W)
    (Lic : X → Prop) (R : V → Prop) {x : X} (hx : x ∈ U) :
    x ∈ Field {p : X × (X → V) | Lic p.1 ∧ R (p.2 p.1) ∧ M p.2 ∧ N p.2} Prod.fst ↔
      Lic x ∧ ∃ u, R (u x) ∧ M u ∧ ∃ w, N w ∧ Set.EqOn u w (U ∩ W) := by
  classical
  constructor
  · rintro ⟨⟨x, v⟩, ⟨hl, hr, hm, hn⟩, rfl⟩
    exact ⟨hl, v, hr, hm, v, hn, fun _ _ => rfl⟩
  · rintro ⟨hl, u, hr, hm, w, hn, h⟩
    have hU : ∀ y ∈ U, U.piecewise u w y = u y := fun y hy => Set.piecewise_eq_of_mem U u w hy
    refine ⟨(x, U.piecewise u w), ⟨hl, by simpa only [hU x hx] using hr, (hM hU).mpr hm,
      (hN fun y hy => ?_).mpr hn⟩, rfl⟩
    by_cases e : y ∈ U
    · exact (hU y e).trans (h ⟨e, hy⟩)
    · exact Set.piecewise_eq_of_notMem U u w e

theorem no_step_bound (n : ℕ) : ∃ A A' : ℕ → Set Bool, (∀ y, (A y).Nonempty ∧ (A' y).Nonempty) ∧ (∀ y ≠ n, A y = A' y) ∧
    0 ∈ Field {p ∈ elementFamily A (fun _ => True) (· = true) | ∀ i < n, p.2 i = p.2 (i + 1)} Prod.fst ∧
    0 ∉ Field {p ∈ elementFamily A' (fun _ => True) (· = true) | ∀ i < n, p.2 i = p.2 (i + 1)} Prod.fst := by
  refine ⟨fun _ => Set.univ, fun y => {b | y = n → b = false}, fun _ => ⟨⟨true, trivial⟩, false, fun _ => rfl⟩,
    fun y hy => by simp [hy], ⟨(0, fun _ => true), by simp [elementFamily], rfl⟩, ?_⟩
  rintro ⟨⟨_, v⟩, ⟨⟨-, hr, hv⟩, h⟩, rfl⟩
  have : ∀ i ≤ n, v i = true := fun i => by
    induction i with
    | zero => exact fun _ => hr
    | succ i ih => exact fun hi => (h i hi).symm.trans (ih (by omega))
  simpa [this n le_rfl] using hv n rfl

end Cascade.Organization.ElementField
