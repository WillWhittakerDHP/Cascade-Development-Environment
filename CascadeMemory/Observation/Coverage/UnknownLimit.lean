import CascadeMemory.Observation.Coverage.DetectionLimit

/-!
# A null reading whose detection limit is not known

A situation is a history together with the limit of the test.  On a scale without a greatest value, a null reading on
`C` of unknown limit settles that the quantity is below the test's own limit on `C`, and leaves open, at every point,
covered or not, whether it is below any positive amount fixed in advance (`unknown_limit`).  For a given limit,
every bound no finer than it is settled on `C` (`below_limit_determined_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Coverage
open Cascade.Answer

theorem unknown_limit {X V : Type} [LinearOrder V] [Zero V] [NoMaxOrder V] (C : Set X) :
    Field.Determined {p : (X → V) × V | p.1 ∈ NotDetected C p.2} (fun p => ∀ x ∈ C, p.1 x < p.2) True ∧
      ∀ (x : X) (v : V), 0 < v →
        Field.Underdetermined {p : (X → V) × V | p.1 ∈ NotDetected C p.2} (fun p => p.1 x < v) := by
  obtain ⟨θ, hθ⟩ := exists_gt (0 : V)
  refine ⟨⟨⟨(fun _ => 0, θ), fun _ _ => hθ⟩, fun _ hp => eq_true hp⟩, fun x v hv => ?_⟩
  obtain ⟨w, hw⟩ := exists_gt v
  exact ⟨(fun _ => 0, θ), fun _ _ => hθ, (fun _ => v, w), fun _ _ => hw, by simp [hv]⟩

end Cascade.Observation.Coverage
